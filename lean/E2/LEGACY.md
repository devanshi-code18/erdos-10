# Legacy modules (paper's Lean 4.10 core modules) under Lean 4.36 + Mathlib fc4f59e5

Sources: coordinator tarball [internal] (`lean/*.lean`, `phase3/F4/m4/F4/lean/*.lean`), copied to
`legacy/`. Changes needed to compile under Lean 4.36 core (no proof logic changed):

1. `legacy/Erdos10.lean` line 459: `Nat.pow_le_pow_of_le_left` (removed from core) → `Nat.pow_le_pow_left`
   (same statement: `m ≤ n → m ^ i ≤ n ^ i`).
2. `legacy/F4Chunks.lean` line 31: `· subst h0; simp at haJ; exact absurd haJ (Nat.not_lt_zero _)` →
   `· subst h0; simp at haJ` (4.36's `simp` already closes the goal from `haJ : a < 0`).

Remaining warnings under 4.36 (not errors): deprecations `Nat.lt.step` (Erdos10.lean:361) and
`Lean.levelZero` (F4Kernel.lean). The paper's 4.10 build used `-D warningAsError=true`; under the pin the
deprecation warnings prevent that flag, nothing else.

Axioms: the audit now prints `Classical.choice` for some theorems that printed only `propext, Quot.sound`
under 4.10 (core tactic lemmas changed); every printed set is within `propext, Classical.choice, Quot.sound`,
and the certificate checks `bundles_valid`, `every_small_residue_covered`, `certificate_valid`,
`odd_certificate_valid` still use no axioms.

Proposition 3.6: `E2/Legacy36.lean` discharges the Dirichlet premise of
`Erdos10.progressions_of_local_avoidance` with Mathlib's `Nat.forall_exists_prime_gt_and_eq_mod`
(`Erdos10.E2.Legacy.dirichlet_statement`, `Erdos10.E2.Legacy.progressions`).
