import Mathlib

/-!
# E3 (Erdős #10, no-covering theorems S, S′, S″): basic notation

* `ord2 q = ord_q(2)`, the multiplicative order of `2` modulo `q`.
* `eN m x = e(x/m) = exp(2πi x/m)` (`e_m(x)` in the papers).
-/

namespace E3

open Complex

/-- `d_q = ord_q(2)`: multiplicative order of `2` modulo `q`. -/
noncomputable def ord2 (q : ℕ) : ℕ := orderOf (2 : ZMod q)

/-- `e_m(x) = e(x/m) = exp(2πi·x/m)`. -/
noncomputable def eN (m : ℕ) (x : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x / m)

lemma norm_eN (m : ℕ) (x : ℤ) : ‖eN m x‖ = 1 := by
  unfold eN
  rw [Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * (x : ℂ) / (m : ℂ)).re = 0 := by
    have h1 : (2 * Real.pi * Complex.I * (x : ℂ) / (m : ℂ)) = ((2 * Real.pi * x / m : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.re_ofReal_mul]; simp
  rw [this, Real.exp_zero]

/-- `e_m` is `m`-periodic. -/
lemma eN_add_mul (m : ℕ) (hm : m ≠ 0) (x k : ℤ) : eN m (x + m * k) = eN m x := by
  unfold eN
  have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm
  have : 2 * Real.pi * Complex.I * ((x + m * k : ℤ) : ℂ) / (m : ℂ)
      = 2 * Real.pi * Complex.I * (x : ℂ) / (m : ℂ) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- `e_m(x)` depends only on `x mod m`. -/
lemma eN_congr (m : ℕ) (hm : m ≠ 0) {x y : ℤ} (h : (x : ZMod m) = (y : ZMod m)) : eN m x = eN m y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
  obtain ⟨k, hk⟩ := h
  have : y = x + m * k := by linarith
  rw [this, eN_add_mul m hm]

end E3
