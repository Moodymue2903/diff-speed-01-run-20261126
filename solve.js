// Faster drop-in for makefun-diff 1.0.0 (diff-speed-01-run-20261126), v3.
//
// v1 plus the cone restriction, from the design in diff-speed-design.md:
//  - lines are interned to integer ids once per case (shared id space for old/new),
//    so every line comparison in the search is one integer compare; interning is
//    no-concat (raw split('\n') parts are the map keys; the one possible bare last
//    line per text lives in a second map, so a bare "foo" and a "foo\n" line can
//    never share an id, and no `${part}\n` string is ever built);
//  - an LIS unique-line anchor bound Dub >= D is estimated first (anchors are
//    lines occurring exactly once in each text, aligned by longest increasing
//    subsequence of new positions; per-segment Myers D summed — the concatenation
//    is a valid edit script, so Dub >= D by construction);
//  - Myers's greedy search runs on Int32Array V-vectors inside the cone
//    d + |k - k*| <= Dub only (k* = n - m), with correct parity rounding, which
//    visits ~half the cells of the full triangle; V values inside the cone are
//    identical to the unpruned ones, so the forward-greedy path is preserved
//    exactly (same furthest-into-old choice, deletion on a tie, no move past
//    either end, no edge pruning);
//  - the edit script is rebuilt by walking the stored V history back from (n, m),
//    re-applying the reference's own choice at each step (V-derived snake
//    endpoints, never a line-equality walk-back);
//  - if the cone search ever fails to reach the end (possible only if Dub < D,
//    i.e. an estimator bug), the full triangle is re-run automatically — exact,
//    still faster than the reference;
//  - the patch is then built by the reference's own hunk rules.
//
// Nothing is cached from one case to the next: every run() call interns afresh.

const FORMAT = 'makefun-diff/1';
const CONTEXT = 3;

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

// History layout used by run(): 'flat' (one pre-sized Int32Array + per-row
// offsets) or 'rows' (one Int32Array per depth, sized to the cone width).
// Benchmarked both on this VM: 'rows' won 6 of 8 in-process comparisons
// (warm totals 236.6/250.0/265.8/262.2 ms vs flat 238.2/263.3/275.3/255.2)
// and the driver means over 6 runs each (597 ms vs 615 ms) — so 'rows' is
// the default. The margin is small (~3%) and any single run is noise, but
// rows never loses badly; the flat layout pays a ~14 MB zero-fill plus the
// pre-size pass, while the per-depth arrays are short-lived and cheaper.
const DEFAULT_LAYOUT = 'rows';

// Estimator safety valves. Neither can change the answer: every value they
// produce is a valid upper bound on D, and the cone search falls back to the
// full triangle whenever it fails to reach the end.
const SEG_VALVE = 4096; // a segment with n + m above this contributes n + m
const FLAT_MAX_ENTRIES = 64 * 1024 * 1024; // flat history above this: use rows

/**
 * A text's lines as integer ids, interned in `map` (shared by the case's two
 * texts) with the line's own string kept in `strs[id]` and whether it ended
 * with "\n" in `hasNL[id]`.
 *
 * Lines that end "\n" are keyed by their text before the newline; the one last
 * line that ends with no newline is keyed by its text in `bareMap`, so the two
 * can never share an id. No string is ever built by concatenation. At most one
 * line per text has no newline.
 */
function tokenize(text, map, bareMap, strs, hasNL) {
  const parts = text.split('\n');
  const last = parts.length - 1;
  const bare = parts[last] !== '';
  const ids = new Int32Array(last + (bare ? 1 : 0));
  let j = 0;
  for (let i = 0; i < last; i++) {
    const p = parts[i];
    let id = map.get(p);
    if (id === undefined) {
      id = strs.length;
      map.set(p, id);
      strs.push(p);
      hasNL.push(1);
    }
    ids[j++] = id;
  }
  if (bare) {
    const p = parts[last];
    let id = bareMap.get(p);
    if (id === undefined) {
      id = strs.length;
      bareMap.set(p, id);
      strs.push(p);
      hasNL.push(0);
    }
    ids[j++] = id;
  }
  return ids;
}

/** Scratch buffers reused across the segments of one run() call. */
function makeScratch(n, m, numIds) {
  return {
    cntA: new Int32Array(numIds),
    cntB: new Int32Array(numIds),
    posB: new Int32Array(numIds),
    candI: new Int32Array(Math.max(1, n)),
    candJ: new Int32Array(Math.max(1, n)),
    piles: new Int32Array(Math.max(1, n)),
    prev: new Int32Array(Math.max(1, n)),
    anchI: new Int32Array(Math.max(1, n)),
    anchJ: new Int32Array(Math.max(1, n)),
    V: new Int32Array(2 * (n + m) + 3),
    Vf: new Int32Array(2 * (n + m) + 3),
  };
}

/**
 * The edit distance of a[a0..a1) into b[b0..b1), by two-row typed-array Myers.
 * Only the distance, not the path. Reuses scr.V / scr.Vf.
 */
function segD(a, b, a0, a1, b0, b1, scr) {
  const n = a1 - a0;
  const m = b1 - b0;
  if (n === 0) return m;
  if (m === 0) return n;
  if (n + m > SEG_VALVE) return n + m; // delete-all + insert-all is a valid script
  const max = n + m;
  const off = max + 1;
  const V = scr.V;
  const Vf = scr.Vf;
  V.fill(-1, 0, 2 * max + 3);
  Vf.fill(-1, 0, 2 * max + 3);
  let x = 0;
  while (x < n && x < m && a[a0 + x] === b[b0 + x]) x++;
  if (x >= n && x >= m) return 0;
  let cur = V;
  let nxt = Vf;
  cur[off] = x;
  for (let d = 1; d <= max; d++) {
    for (let k = -d; k <= d; k += 2) {
      const vDel = k > -d ? cur[off + k - 1] : -1;
      const vIns = k < d ? cur[off + k + 1] : -1;
      const canDel = vDel >= 0 && vDel < n;
      const canIns = vIns >= 0 && vIns - k <= m;
      if (!canDel && !canIns) {
        nxt[off + k] = -1;
        continue;
      }
      let xx = canDel && (!canIns || vDel + 1 >= vIns) ? vDel + 1 : vIns;
      let yy = xx - k;
      while (xx < n && yy < m && a[a0 + xx] === b[b0 + yy]) {
        xx++;
        yy++;
      }
      nxt[off + k] = xx;
      if (xx >= n && yy >= m) return d;
    }
    const tmp = cur;
    cur = nxt;
    nxt = tmp;
  }
  return -1; // unreachable for valid inputs
}

/**
 * Upper bound Dub >= D for a into b, from unique-line anchors: lines occurring
 * exactly once in each text, aligned by longest increasing subsequence of new
 * positions, with per-segment Myers D summed. The anchored concatenation is a
 * valid edit script, so Dub >= D by construction.
 */
function anchorBound(a, b, scr) {
  const cntA = scr.cntA;
  const cntB = scr.cntB;
  const posB = scr.posB;
  cntA.fill(0);
  cntB.fill(0);
  posB.fill(-1);
  const n = a.length;
  const m = b.length;
  for (let i = 0; i < n; i++) cntA[a[i]]++;
  for (let j = 0; j < m; j++) cntB[b[j]]++;
  for (let j = 0; j < m; j++) {
    const id = b[j];
    if (cntB[id] === 1 && cntA[id] === 1) posB[id] = j;
  }
  // Candidate anchors in old order: (oldPos, newPos).
  const candI = scr.candI;
  const candJ = scr.candJ;
  let nc = 0;
  for (let i = 0; i < n; i++) {
    const id = a[i];
    if (cntA[id] !== 1) continue;
    const j = posB[id];
    if (j >= 0) {
      candI[nc] = i;
      candJ[nc] = j;
      nc++;
    }
  }
  // LIS (strictly increasing) on the new positions, patience piles with
  // back-pointers. Greedy-by-old-order is NOT used: it collapses after the
  // first moved block and drops every later anchor.
  const piles = scr.piles;
  const prev = scr.prev;
  let np = 0;
  for (let idx = 0; idx < nc; idx++) {
    const j = candJ[idx];
    let lo = 0;
    let hi = np;
    while (lo < hi) {
      const mid = (lo + hi) >> 1;
      if (candJ[piles[mid]] < j) lo = mid + 1;
      else hi = mid;
    }
    prev[idx] = lo > 0 ? piles[lo - 1] : -1;
    if (lo === np) piles[np++] = idx;
    else piles[lo] = idx;
  }
  // Reconstruct the anchors in forward order.
  const anchI = scr.anchI;
  const anchJ = scr.anchJ;
  let na = 0;
  if (np > 0) {
    let idx = piles[np - 1];
    while (idx !== -1) {
      anchI[na] = candI[idx];
      anchJ[na] = candJ[idx];
      na++;
      idx = prev[idx];
    }
    for (let l = 0, r = na - 1; l < r; l++, r--) {
      let t = anchI[l];
      anchI[l] = anchI[r];
      anchI[r] = t;
      t = anchJ[l];
      anchJ[l] = anchJ[r];
      anchJ[r] = t;
    }
  }
  let Dub = 0;
  let pa = 0;
  let pb = 0;
  for (let s = 0; s < na; s++) {
    Dub += segD(a, b, pa, anchI[s], pb, anchJ[s], scr);
    pa = anchI[s] + 1;
    pb = anchJ[s] + 1;
  }
  Dub += segD(a, b, pa, n, pb, m, scr);
  return Dub;
}

/**
 * The runs of the edit script of a into b (both Int32Array views of the middle
 * region, after the common prefix/suffix trim): { runs, D }, or null when no
 * path lies within the cone d + |k - k*| <= B (possible only if B < D).
 * Replicates makefun-diff's editRuns exactly: same diagonals, same
 * furthest-into-old choice, deletion on a tie, no edge pruning.
 *
 * layout 'rows': one Int32Array per depth, sized to the cone width.
 * layout 'flat': one pre-sized Int32Array holding every depth, with per-row
 * offsets (falls back to 'rows' when the cone is too big to pre-size, which
 * includes B = Infinity).
 */
function searchRuns(a, b, B, layout) {
  const n = a.length;
  const m = b.length;
  const kStar = n - m;
  const max = n + m;

  // Depth 0: the snake from the start.
  let x0 = 0;
  while (x0 < n && x0 < m && a[x0] === b[x0]) x0++;
  if (x0 >= n && x0 >= m) return { runs: [], D: 0 };

  const dMax = B === Infinity ? max : Math.min(B, max);
  // Row bounds per depth: valid k at depth d satisfy k ≡ d (mod 2) and
  // d + |k - k*| <= B. lo is rounded UP to d's parity, hi DOWN to it.
  const kloArr = new Int32Array(dMax + 2);
  const khiArr = new Int32Array(dMax + 2);
  let total = 0;
  for (let d = 0; d <= dMax; d++) {
    let lo;
    let hi;
    if (B === Infinity) {
      lo = -d;
      hi = d;
    } else {
      lo = Math.max(-d, kStar - (B - d));
      lo += (d - lo) & 1;
      hi = Math.min(d, kStar + (B - d));
      hi -= (hi - d) & 1;
    }
    kloArr[d] = lo;
    khiArr[d] = hi;
    if (hi >= lo) total += ((hi - lo) >> 1) + 1;
  }
  if (khiArr[0] < kloArr[0]) return null; // |k*| > B: the cone cannot reach the end

  const useFlat = layout === 'flat' && total <= FLAT_MAX_ENTRIES;
  let Vs = null;
  let flat = null;
  let offs = null;
  if (useFlat) {
    flat = new Int32Array(total);
    offs = new Int32Array(dMax + 2);
    let t = 0;
    for (let d = 0; d <= dMax; d++) {
      offs[d] = t;
      if (khiArr[d] >= kloArr[d]) t += ((khiArr[d] - kloArr[d]) >> 1) + 1;
    }
  } else {
    Vs = new Array(dMax + 1);
  }

  // Working V: V[off2 + k] is the furthest old-lines-consumed count on diagonal
  // k at the depth just computed, -1 when the diagonal was not reached. One
  // array, updated in place: a diagonal's predecessors have the opposite
  // parity, so they are never overwritten at the current depth. Every cone
  // diagonal is written at every depth (including -1 for unreachable ones),
  // so no stale value can ever be read: a cell's predecessors are in the cone
  // by heredity, and the k > -d / k < d guards keep reads inside the row.
  const off2 = max + 1;
  const V = new Int32Array(2 * max + 3).fill(-1);
  V[off2] = x0;
  if (useFlat) flat[0] = x0;
  else {
    Vs[0] = new Int32Array(1);
    Vs[0][0] = x0;
  }

  let D = -1;
  let done = false;
  for (let d = 1; d <= dMax && !done; d++) {
    const klo = kloArr[d];
    const khi = khiArr[d];
    if (khi < klo) return null; // cone pinched out (cannot happen when B >= D)
    let histArr;
    let base;
    if (useFlat) {
      histArr = flat;
      base = offs[d];
    } else {
      histArr = new Int32Array(((khi - klo) >> 1) + 1);
      Vs[d] = histArr;
      base = 0;
    }
    for (let k = klo, j = 0; k <= khi; k += 2, j++) {
      // Candidates from depth d - 1: deletion off diagonal k - 1, insertion
      // off diagonal k + 1.
      let vDel = -1;
      let vIns = -1;
      if (k > -d) vDel = V[off2 + k - 1];
      if (k < d) vIns = V[off2 + k + 1];
      const canDel = vDel >= 0 && vDel < n;
      const canIns = vIns >= 0 && vIns - k <= m;
      if (!canDel && !canIns) {
        V[off2 + k] = -1;
        histArr[base + j] = -1;
        continue;
      }
      let xx = canDel && (!canIns || vDel + 1 >= vIns) ? vDel + 1 : vIns;
      let yy = xx - k;
      while (xx < n && yy < m && a[xx] === b[yy]) {
        xx++;
        yy++;
      }
      V[off2 + k] = xx;
      histArr[base + j] = xx;
      if (k === kStar && xx >= n) {
        D = d;
        done = true;
        break;
      }
    }
  }
  if (!done) return null;

  // Walk the stored history back from (n, m), re-applying the forward choice
  // at each step, and collect the ops in reverse. V-derived snake endpoints:
  // the snake at depth d is xEnd - xStart, never a line-equality walk-back.
  const histVal = (d, k) => {
    const klo = kloArr[d];
    if (k < klo || k > khiArr[d] || ((k - klo) & 1) !== 0) return -1;
    const j = (k - klo) >> 1;
    return useFlat ? flat[offs[d] + j] : Vs[d][j];
  };
  const rev = [];
  let cx = n;
  let ck = n - m;
  for (let d = D; d >= 1; d--) {
    const xEnd = histVal(d, ck);
    const pvDel = histVal(d - 1, ck - 1);
    const pvIns = histVal(d - 1, ck + 1);
    let byDel = -2;
    let byIns = -2;
    if (pvDel >= 0 && pvDel < n) byDel = pvDel + 1;
    if (pvIns >= 0 && pvIns - ck <= m) byIns = pvIns;
    const del = byDel >= byIns;
    const xStart = del ? byDel : byIns;
    const snake = xEnd - xStart;
    if (snake > 0) rev.push({ kind: KEEP, count: snake });
    if (del) {
      rev.push({ kind: DELETE, count: 1 });
      cx = xStart - 1;
      ck = ck - 1;
    } else {
      rev.push({ kind: INSERT, count: 1 });
      cx = xStart;
      ck = ck + 1;
    }
  }
  if (cx > 0) rev.push({ kind: KEEP, count: cx });

  // Reverse, merging runs of one kind.
  const runs = [];
  for (let i = rev.length - 1; i >= 0; i--) {
    const r = rev[i];
    const lastRun = runs.length > 0 ? runs[runs.length - 1] : undefined;
    if (lastRun !== undefined && lastRun.kind === r.kind) lastRun.count += r.count;
    else runs.push({ kind: r.kind, count: r.count });
  }
  return { runs, D };
}

/** A line as the patch writes it: its op, the line, a newline, and "%" on a line of its own when it had none. */
function written(op, s, nl) {
  return nl ? op + s + '\n' : op + s + '\n%\n';
}

/**
 * makefun-diff 1.0.0's answer for one case's input, with diagnostics.
 * opts: { layout: 'flat' | 'rows', bound: 'estimate' | 'fixed' | number }.
 * bound 'fixed' is B = 4200 with no estimator; a number forces that B (used
 * to exercise the fallback: force B = D - 100 and the cone must fail, the
 * full triangle must still return the reference answer).
 * Returns { patch, Dub, D, usedFallback }.
 */
export function runWith(input, opts = {}) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const layout = opts.layout ?? DEFAULT_LAYOUT;
  const map = new Map();
  const bareMap = new Map();
  const strs = [];
  const hasNL = [];
  const a = tokenize(input.old, map, bareMap, strs, hasNL);
  const b = tokenize(input.new, map, bareMap, strs, hasNL);
  const n = a.length;
  const m = b.length;

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const sa = a.subarray(prefix, n - suffix);
  const sb = b.subarray(prefix, m - suffix);
  const scr = makeScratch(sa.length, sb.length, strs.length);
  let Dub;
  if (opts.bound === 'fixed') Dub = 4200;
  else if (typeof opts.bound === 'number') Dub = opts.bound;
  else Dub = anchorBound(sa, sb, scr);

  let res = searchRuns(sa, sb, Dub, layout);
  let usedFallback = false;
  if (res === null) {
    res = searchRuns(sa, sb, Infinity, 'rows');
    usedFallback = true;
    if (res === null) throw new Error('makefun-diff: the search ended without reaching both ends');
  }

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  runs.push(...res.runs);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  // The change runs: each a stretch of deletions and insertions between two kept lines, at old line o and new line p.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes.length > 0 ? changes[changes.length - 1] : undefined;
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // The hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks.length > 0 ? hunks[hunks.length - 1] : undefined;
    const prev = h !== undefined ? h[h.length - 1] : undefined;
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }
  const out = [`${FORMAT} old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', strs[a[at]], hasNL[a[at]]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', strs[a[c.o + i]], hasNL[a[c.o + i]]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', strs[b[c.p + i]], hasNL[b[c.p + i]]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', strs[a[at]], hasNL[a[at]]));
  }
  return { patch: out.join(''), Dub, D: res.D, usedFallback };
}

/** makefun-diff 1.0.0's answer for one case's input. */
export function run(input) {
  return runWith(input).patch;
}

/** Fixed-bound variant (B = 4200, no estimator), for comparison. */
export function runFixedB(input) {
  return runWith(input, { bound: 'fixed' }).patch;
}
