import Mathlib

/-!
# Polynomial times geometric decay is bounded

`E5.Fixed.poly_geom_bdd`: the statement and proof of `E5.poly_geom_bdd` (`E5.Assemble2`), in its own
namespace so that the level-set consequences need not import `E5.Assemble2`.
-/

namespace E5.Fixed

open Real Finset

/-- polynomial times geometric decay is bounded -/
lemma poly_geom_bdd (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (k : ℕ) :
    ∃ C : ℝ, ∀ s : ℕ, ((s : ℝ) + 1) ^ k * γ ^ s ≤ C := by
  set b := -Real.log γ
  have hb : 0 < b := by simp only [b]; linarith [Real.log_neg h0 h1]
  refine ⟨(k.factorial : ℝ) / b ^ k / γ, fun s => ?_⟩
  set x : ℝ := (s : ℝ) + 1
  have hx : 0 ≤ x := by positivity
  have he := Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx) k
  have hγx : γ ^ s = Real.exp (-b * x) / γ := by
    have : Real.exp (-b * x) = γ ^ s * γ := by
      simp only [b, x]
      rw [show -(-Real.log γ) * ((s : ℝ) + 1) = s * Real.log γ + Real.log γ by ring, Real.exp_add,
        Real.exp_nat_mul, Real.exp_log h0]
    rw [this]; field_simp
  rw [hγx]
  have hk : x ^ k * Real.exp (-b * x) ≤ k.factorial / b ^ k := by
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [mul_pow, div_le_iff₀ hf] at he
    have hE : 0 < Real.exp (b * x) := Real.exp_pos _
    rw [show -b * x = -(b * x) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    calc x ^ k * (Real.exp (b * x))⁻¹ * b ^ k = (b ^ k * x ^ k) / Real.exp (b * x) := by
          field_simp
      _ ≤ k.factorial := by rw [div_le_iff₀ hE]; linarith
  calc x ^ k * (Real.exp (-b * x) / γ) = (x ^ k * Real.exp (-b * x)) / γ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hk h0.le

end E5.Fixed
