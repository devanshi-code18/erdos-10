# Theorem 5.8 chunk generation

`python3 scripts/s58/genmods.py && python3 scripts/s58/genfinal.py` writes `E2/S58/*.lean`:
24 witness chunks `W*` (`decide +kernel`, each cut into pieces of at most about 1.5 GB of kernel
memory, 1825 pieces in all, grouped into 399 modules so that each process starts fresh, on 3 chains), 9 + 9 rescan chunks `RZ*`, `RW*` (`native_decide`, 3 chains,
`plan.json`), the piece lemma `E2/S58/Util.lean`, and `E2/S58/Final.lean`
(`sparse58`, `sparse_witnesses`). `lake build E2.S58.Final` then builds them (about 3.2 h on 3 cores).
Every chunk runs with `maxHeartbeats 0` (the interpreted rescans exceed the default 200000 after
about 13 min). `genmods.py stub` replaces every check by `sorry` (for testing the assembly only).
`chunks.json`: the length ranges of the witness table chunks in `E2/SparseData.lean`.
