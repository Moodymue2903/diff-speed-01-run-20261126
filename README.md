[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/Moodymue2903/diff-speed-01-run-20261126/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/Moodymue2903/diff-speed-01-run-20261126/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126)

# Faster makefun-diff drop-in

A faster drop-in for makefun-diff 1.0.0: `solve.js` returns byte-identical
patches for every input, faster. Typed-array forward Myers over interned line
ids, restricted to the exact cone around the target diagonal (bound from a
unique-line LIS anchor estimate), with an automatic full-triangle fallback.
Verified byte-identical to the reference on the practice set, 24 generated
cases and 200 fresh-seed cases. Local driver: ~0.64 s for the 4 practice
cases vs ~1.8 s for the house baseline.

https://make.fun/bounty/diff-speed-01-run-20261126
