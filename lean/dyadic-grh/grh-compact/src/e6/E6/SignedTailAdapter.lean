import E6.SignedDiscreteLimits

/-! # Explicit connection of the signed deduction to the all-modulus GRH bridge -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical

noncomputable section

/-- Ramanujan's finite kernel in the real Möbius/totient normalization. -/
lemma modelRamanujanKernel_nat (Q h : ℕ) : modelRamanujanKernel Q (h:ℤ) =
    ∑ q ∈ Icc 1 Q, (ArithmeticFunction.moebius q:ℝ)^2*ramanujanSum q h/(Nat.totient q:ℝ)^2 := by
  unfold modelRamanujanKernel
  refine sum_congr rfl fun q _ => ?_
  have hn : ‖arcCoeff q‖^2 = (ArithmeticFunction.moebius q:ℝ)^2/(Nat.totient q:ℝ)^2 := by
    unfold arcCoeff
    rw [norm_div,div_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  rw [Int.natAbs_natCast,hn,div_mul_eq_mul_div]

/-- Arithmetic tail interface, with no prime exponential sums or GRH. -/
def UniformSingularSeriesApproximation : Prop :=
  ∀ Y : ℝ→ℝ, (∀ᶠ X : ℝ in atTop, X^(1/4:ℝ)≤Y X) →
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0<h → (h:ℝ)≤X → Even h →
      |(∑ q ∈ Icc 1 ⌊Y X⌋₊, (ArithmeticFunction.moebius q:ℝ)^2*ramanujanSum q h/
        (Nat.totient q:ℝ)^2)-singularSeries h|≤ε

theorem uniformRamanujanTail_of_approximation (h : UniformSingularSeriesApproximation) (Y : ℝ→ℝ)
    (hY : ∀ᶠ X : ℝ in atTop, X^(1/4:ℝ)≤Y X) : UniformRamanujanTail Y := by
  intro ε he
  filter_upwards [h Y hY ε he] with X hX
  intro h hpos hle hev
  rw [modelRamanujanKernel_nat]
  exact hX h hpos hle hev

end
end Erdos10.Explicit.Signed
