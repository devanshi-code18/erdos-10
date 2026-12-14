import Mathlib

/-!
# E7 shared: additive characters `e(x) = exp(2πix)`
-/

open Finset Complex BigOperators

namespace E7.Char

/-- `e(x) = exp(2πix)` -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  have : (2 * ↑Real.pi * Complex.I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_int_mul_two_pi_mul_I]

lemma ee_add_int (x : ℝ) (n : ℤ) : ee (x + n) = ee x := by rw [ee_add, ee_int, mul_one]

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  simp

lemma ee_neg (x : ℝ) : ee (-x) = (starRingEnd ℂ) (ee x) := by
  unfold ee
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, map_ofNat]

lemma ee_nat_mul (x : ℝ) (n : ℕ) : ee (n * x) = ee x ^ n := by
  unfold ee; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

/-- `‖e(x) − 1‖ = 2|sin(πx)|` -/
lemma norm_ee_sub_one (x : ℝ) : ‖ee x - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have h1 : ee x = ⟨Real.cos (2 * Real.pi * x), Real.sin (2 * Real.pi * x)⟩ := by
    unfold ee
    have : (2 * ↑Real.pi * Complex.I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
    · rw [Complex.exp_ofReal_mul_I_im]
  have hsq : ‖ee x - 1‖ ^ 2 = (2 * |Real.sin (Real.pi * x)|) ^ 2 := by
    rw [h1, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero]
    rw [mul_pow, sq_abs]
    have hc : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
      rw [show 2 * Real.pi * x = 2 * (Real.pi * x) by ring, Real.cos_two_mul, Real.cos_sq']; ring
    have hs : Real.sin (2 * Real.pi * x) ^ 2 = 1 - Real.cos (2 * Real.pi * x) ^ 2 := by
      rw [Real.sin_sq]
    nlinarith [hc, hs]
  have h0 : 0 ≤ ‖ee x - 1‖ := norm_nonneg _
  have h0' : 0 ≤ 2 * |Real.sin (Real.pi * x)| := by positivity
  nlinarith [sq_nonneg (‖ee x - 1‖ - 2 * |Real.sin (Real.pi * x)|),
    sq_nonneg (‖ee x - 1‖ + 2 * |Real.sin (Real.pi * x)|)]

/-- orthogonality: `Σ_{b<m} e(bc/m) = m·[m ∣ c]` -/
lemma sum_ee_int (m : ℕ) (hm : 0 < m) (c : ℤ) :
    ∑ b ∈ range m, ee ((b : ℝ) * c / m) = if (m : ℤ) ∣ c then (m : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    have : ∀ b ∈ range m, ee ((b : ℝ) * ((m * k : ℤ) : ℝ) / m) = 1 := by
      intro b _
      have e : (b : ℝ) * ((m * k : ℤ) : ℝ) / m = ((b * k : ℤ) : ℝ) := by
        push_cast; field_simp
      rw [e, ee_int]
    rw [Finset.sum_congr rfl this]; simp
  · set ζ := ee ((c : ℝ) / m)
    have hz : ∀ b : ℕ, ee ((b : ℝ) * c / m) = ζ ^ b := by
      intro b; rw [← ee_nat_mul]; congr 1; ring
    simp only [hz]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      -- `e(c/m) = 1` forces `m ∣ c`
      have := Complex.exp_eq_one_iff.mp h1
      obtain ⟨n, hn⟩ := this
      apply h
      have h2 : (2 * ↑Real.pi * Complex.I * (((c : ℝ) / m : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) := hn
      have hpi : (2 * ↑Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h3 : (((c : ℝ) / m : ℝ) : ℂ) = n := by
        have := h2
        rw [mul_comm (n : ℂ)] at this
        exact mul_left_cancel₀ hpi this
      have h4 : (c : ℝ) / m = n := by exact_mod_cast h3
      have h5 : (c : ℝ) = n * m := by
        field_simp at h4; linarith
      exact ⟨n, by exact_mod_cast (show (c : ℝ) = (m : ℝ) * n by linarith)⟩
    have hζm : ζ ^ m = 1 := by
      rw [← ee_nat_mul]
      have : (m : ℝ) * ((c : ℝ) / m) = (c : ℝ) := by field_simp
      rw [this, ee_int]
    rw [geom_sum_eq hζ1, hζm, sub_self, zero_div]

/-- geometric sums: `‖Σ_{y<R} e(xy)‖ ≤ 1/|sin(πx)|` when `sin(πx) ≠ 0` -/
lemma norm_geom_ee_le (x : ℝ) (hx : Real.sin (Real.pi * x) ≠ 0) (R : ℕ) :
    ‖∑ y ∈ range R, ee (x * y)‖ ≤ 1 / |Real.sin (Real.pi * x)| := by
  set ζ := ee x
  have hz : ∀ y : ℕ, ee (x * y) = ζ ^ y := by intro y; rw [← ee_nat_mul]; congr 1; ring
  simp only [hz]
  have hne : ζ ≠ 1 := by
    intro h
    have := norm_ee_sub_one x
    rw [show ee x = ζ from rfl, h, sub_self, norm_zero] at this
    have : |Real.sin (Real.pi * x)| = 0 := by linarith
    exact hx (abs_eq_zero.mp this)
  rw [geom_sum_eq hne, norm_div]
  have hden : ‖ζ - 1‖ = 2 * |Real.sin (Real.pi * x)| := norm_ee_sub_one x
  have hnum : ‖ζ ^ R - 1‖ ≤ 2 := by
    calc ‖ζ ^ R - 1‖ ≤ ‖ζ ^ R‖ + ‖(1:ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ee, one_pow, norm_one]; norm_num
  rw [hden]
  have hs : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hx
  rw [div_le_div_iff₀ (by positivity) hs]
  nlinarith

end E7.Char
