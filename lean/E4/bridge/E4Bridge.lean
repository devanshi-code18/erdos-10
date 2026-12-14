import E4
import Main

/-!
# Bridge: Theorem 6.6 with `RiemannHypothesis` discharged by grh-lean

grh-lean (L. Alpöge, https://github.com/lsernau/grh-lean, commit 72fead1, compact edition) proves
`riemannHypothesis : RiemannHypothesis` (Mathlib's statement). Here the E4 development is rebuilt
on grh-lean's pin (Lean v4.35.0, Mathlib 56a00585) and RH is discharged; the remaining input is
the implication `RiemannHypothesis → SelbergMeanValueK k` (Selberg 1943 for `k = 2`).
-/

namespace E4Bridge

open Real

theorem growing_rh_of_selberg_impl (k : ℕ) (hSel : RiemannHypothesis → E4.SelbergMeanValueK k)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧
      (E4.wt (n - p) : ℝ) ≤ (E4.cRH + ε) * logb 2 n :=
  E4.growing_rhK k (hSel riemannHypothesis) ε hε

end E4Bridge
