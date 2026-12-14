import E2.BHCProof
import E2.BlocksCount3

/-!
# Theorem 10.22, counting bound, unconditional

`BHC` is proved (`bhc_proof`, from Mathlib's Hoeffding inequality), so the counting bound holds
outright: for `e = 2^T − 1`, `0 < η < 1/3` and `δ > 0`, eventually
`#{k mod e : |S| ≥ T^{1−η}} ≤ 2^T exp(−T^{1−2η−δ})`.
-/

namespace Erdos10.E2.BlocksCount

open Erdos10.E2.Blocks Finset Filter

theorem count_bound (η δ : ℝ) (hη0 : 0 < η) (hη : η < 1 / 3) (hδ : 0 < δ) :
    ∀ᶠ T : ℕ in atTop, (((range (2 ^ T - 1)).filter fun k : ℕ =>
        (T : ℝ) ^ (1 - η) ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card : ℝ) ≤
      2 ^ T * Real.exp (-((T : ℝ) ^ (1 - 2 * η - δ))) :=
  count_asymp bhc_proof η δ hη0 hη hδ

end Erdos10.E2.BlocksCount
