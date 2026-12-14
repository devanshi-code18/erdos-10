# RH and the inputs of Theorem 6.6

## grh-lean

- Repository: https://github.com/lsernau/grh-lean (Apache 2.0), commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, compact edition `grh-compact/` (≈76k lines).
- Pin: Lean v4.35.0, Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` (13 Oct 2026). Our pin is
  Lean 4.36.0 / Mathlib fc4f59e5, so it cannot be imported into the main project.
- `riemannHypothesis : RiemannHypothesis` (`src/Main.lean`), Mathlib's statement
  (`∀ s, ζ s = 0 → ¬(s trivial) → s ≠ 1 → s.re = 1/2`). Build: 37 min on 10 threads.
  `#print axioms riemannHypothesis` = `[propext, Classical.choice, Quot.sound]` (checked here).
- It contains no explicit formula for ψ and no zero counting, so Selberg's mean value is not
  derivable from it off the shelf.

## Bridge (bridge/)

The E4 and rh/ sources compile unchanged on grh-lean's pin, with PrimeNumberTheoremAnd at
a4fb6989 (14 Nov 2026, the last PNT+ commit on Lean v4.35.0 / Mathlib 56a00585; its zero
definitions are identical to 471f10c8's). In-tree build in grh-compact (`lake build E4BridgeRH`;
`bridge/reproduce.sh`). Results, all `[propext, Classical.choice, Quot.sound]` (`bridge/axioms.txt`):
- `E4Bridge.growing_rh_unconditional`: Theorem 6.6 with no hypotheses.
- `E4Bridge.selbergR`: `∫_X^{2X} (ψ(x+h) − ψ(x) − h)² ≪ h X log⁴ X` for `X^{1/5} ≤ h ≤ X`.
- `E4Bridge.localZeroCount`: `N(T+1) − N(T) ≪ log(|T|+2)`.

## The derivation under RH (rh/, our pin, on PNT+ 471f10c8)

1. S1, local zero count: Jensen's inequality (Mathlib) on disks around 3 + i(T+½); under RH the
   zeros lie on Re s = ½ inside the inner disk.
2. S3, truncated Perron at Re s = 2 for ψ, with the error split at |n − x| < 1.
3. S2, Landau's lemma for ζ'/ζ on disks around 51/50 + iu (PNT+ `FinalBound`), giving
   ζ'/ζ ≪ log|u| on Re s = 1/10 and ≪ log² T on the horizontal sides at a height T chosen away
   from the ordinates.
4. The residue theorem on [1/10, 2] × [−T, T] (PNT+ `RectangleIntegral'_eq_sumResiduesIn` and the
   Kadiri eq. (12) helpers).
5. Explicit formula on windows: |ψ(y) − y + Σ_{|γ|≤T} m_ρ y^ρ/ρ| ≪ X^{1/10} log² X for
   y ∈ [X, 3X], T ∈ [X³, X³+1].
6. Mean square of the zero sum (kernel lemma + double sum, S1) plus the window error give the
   mean value for X^{1/5} ≤ h ≤ X; Theorem 6.6 needs only h ≈ X^{0.38}.

Differences from the literature route (none affects Thm 6.6): log⁴ instead of Selberg's log²;
h ≥ X^{1/5} instead of h ≥ 1; the explicit formula is shifted only to Re s = 1/10 (no functional
equation needed), so its error is X^{1/10}·log² X rather than O(log X).

## The full range (rh/E4RH/Full.lean)

7. Functional equation in log-derivative form (Mathlib `logDeriv_riemannZeta_one_sub`) with the
   digamma bound on vertical strips (PNT+ `exists_norm_digamma_le_log`) and |tan z| ≤ 2 for
   |Im z| ≥ 1: ζ'/ζ ≪ log(|t|+2) on Re s = −1, and ≪ log² T on the horizontal segments
   [−1, 1/10] ± iT at the chosen height T.
8. Under RH the rectangle [−1, 1/10] × [−T, T] has a single pole, s = 0, with residue −ζ'(0)/ζ(0)
   (PNT+ `ResidueTheoremOnRectangleWithSimplePole'`).
9. The explicit formula on windows then has error O(log² X), and the mean value holds for every
   1 ≤ h ≤ X with (log X)⁴ (`selbergK_of_RH`). Consequences: Cor 6.7(ii) for all c ∈ (0, 1/4],
   Thm 6.9 for all ϑ ∈ (0, 1/2], and Thm 6.8 with (log X)⁴ (paper: (log X)³), all unconditional
   on the bridge.

## log³ (rh/E4RH/Full3.lean)

10. Splitting the zero sum at |γ| = X/h: the low zeros use the kernel with W ≤ h/X, h²/(1+|γ−γ′|),
    against Σ_{|γ|≤X/h} m ≪ (X/h) log T; the high zeros are a difference F(x+h) − F(x) with
    F(y) = Σ m y^ρ/ρ, whose mean square has the product kernel X²/(|ρ||ρ′|(1+|γ−γ′|)), against
    Σ_{|γ|>X/h} m/|ρ|² ≪ (h/X) log T. Both use the row sum Σ_{ρ′} m′/(1+|γ−γ′|) ≪ log² T. This gives
    the mean value with (log X)³ (`selbergK3_of_RH`), and with a sharper prime-power count in short
    windows, Thm 6.8 in the paper's form (`gaps3_of_RH`).
