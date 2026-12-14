import E2.WG14

/-!
# Proposition 6.16(ii), part 15: analytic lemmas for the six-box certificate

Series bounds for `log (1 − u)`; the tangent bound `H2 b − H2 a ≥ (b − a) log₂((1−b)/b)`
(`H2_tangent`), hence `F(β) = 1 − H2(β) − (1/2 − β)/(1 − 2c₀)` decreases on `(0, 1/5]` when
`1/(1 − 2c₀) ≤ 2` (`F_anti`); `D2(δ‖β)` increases in `β ≥ δ` (`D2_mono`), so
`ε_δ(β) ≥ (1−2b)/2 · min{D2(δ‖a), a(1−a)(1 − (1+2δ)^{−1/2})/ln 2}` on `[a, b]` (`eps_box`).
Kernel proofs, no calculus.
-/

open Finset Real

namespace Erdos10.E2.WG

theorem log_lower (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    -(∑ i ∈ range n, u ^ (i + 1) / (i + 1)) - u ^ (n + 1) / (1 - u) ≤ Real.log (1 - u) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |u| < 1 by rw [abs_of_nonneg hu0]; exact hu1) n
  rw [abs_of_nonneg hu0] at h
  have := (abs_le.mp h).1
  linarith

theorem log_upper (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u < 1) (n : ℕ) :
    Real.log (1 - u) ≤ -(∑ i ∈ range n, u ^ (i + 1) / (i + 1)) + u ^ (n + 1) / (1 - u) := by
  have h := Real.abs_log_sub_add_sum_range_le (show |u| < 1 by rw [abs_of_nonneg hu0]; exact hu1) n
  rw [abs_of_nonneg hu0] at h
  have := (abs_le.mp h).2
  linarith

/-- Tangent bound for `−x log x`. -/
theorem negxlogx_tangent (x x₀ : ℝ) (hx : 0 < x) (hx₀ : 0 < x₀) :
    -(x * Real.log x) ≤ -(x₀ * Real.log x₀) - (1 + Real.log x₀) * (x - x₀) := by
  have h : 1 - x₀ / x ≤ Real.log (x / x₀) := by
    have := Real.log_le_sub_one_of_pos (show 0 < x₀ / x by positivity)
    rw [Real.log_div hx₀.ne' hx.ne'] at this
    rw [Real.log_div hx.ne' hx₀.ne']; linarith
  rw [Real.log_div hx.ne' hx₀.ne'] at h
  have h2 : x * (1 - x₀ / x) ≤ x * (Real.log x - Real.log x₀) := mul_le_mul_of_nonneg_left h hx.le
  have e : x * (1 - x₀ / x) = x - x₀ := by field_simp
  rw [e] at h2
  nlinarith

theorem H2_tangent (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) :
    (b - a) * (Real.log ((1 - b) / b) / Real.log 2) ≤ H2 b - H2 a := by
  have hb0 : 0 < b := lt_of_lt_of_le ha hab
  have h1 := negxlogx_tangent a b ha hb0
  have h2 := negxlogx_tangent (1 - a) (1 - b) (by linarith) (by linarith)
  unfold H2
  rw [Real.log_div (by linarith) hb0.ne', ← sub_div,
    show (b - a) * ((Real.log (1 - b) - Real.log b) / Real.log 2) =
      ((b - a) * (Real.log (1 - b) - Real.log b)) / Real.log 2 by ring]
  apply div_le_div_of_nonneg_right _ log2_pos.le
  nlinarith

/-- `F` is antitone on `(0, 1/5]`. -/
theorem F_anti (c₀ β b : ℝ) (hc : 0 < 1 - 2 * c₀) (hc2 : 1 / (1 - 2 * c₀) ≤ 2) (hβ : 0 < β) (hβb : β ≤ b)
    (hb : b ≤ 1 / 5) :
    1 - H2 b - (1 / 2 - b) / (1 - 2 * c₀) ≤ 1 - H2 β - (1 / 2 - β) / (1 - 2 * c₀) := by
  have hb0 : 0 < b := lt_of_lt_of_le hβ hβb
  have ht := H2_tangent β b hβ hβb (by linarith)
  have hl : 2 ≤ Real.log ((1 - b) / b) / Real.log 2 := by
    rw [le_div_iff₀ log2_pos]
    have : (4 : ℝ) ≤ (1 - b) / b := by rw [le_div_iff₀ hb0]; linarith
    calc 2 * Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      _ ≤ Real.log ((1 - b) / b) := Real.log_le_log (by norm_num) this
  have h1 : (b - β) * 2 ≤ H2 b - H2 β := le_trans (mul_le_mul_of_nonneg_left hl (by linarith)) ht
  have h2 : (b - β) / (1 - 2 * c₀) ≤ (b - β) * 2 := by
    rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hc2 (by linarith)
  have e : (1 / 2 - β) / (1 - 2 * c₀) - (1 / 2 - b) / (1 - 2 * c₀) = (b - β) / (1 - 2 * c₀) := by ring
  linarith

theorem D2_mono (d a β : ℝ) (hd : 0 < d) (hda : d ≤ a) (haβ : a ≤ β) (hβ : β < 1) :
    D2 d a ≤ D2 d β := by
  have ha : 0 < a := lt_of_lt_of_le hd hda
  have hβ0 : 0 < β := lt_of_lt_of_le ha haβ
  have h1d : 0 < 1 - d := by linarith
  unfold D2
  apply div_le_div_of_nonneg_right _ log2_pos.le
  rw [Real.log_div hd.ne' ha.ne', Real.log_div hd.ne' hβ0.ne', Real.log_div h1d.ne' (by linarith),
    Real.log_div h1d.ne' (by linarith)]
  -- `log a − log β ≥ 1 − β/a`, `log(1−a) − log(1−β) ≥ (β − a)/(1 − a)`
  have e1 : 1 - β / a ≤ Real.log a - Real.log β := by
    have := Real.log_le_sub_one_of_pos (show 0 < β / a by positivity)
    rw [Real.log_div hβ0.ne' ha.ne'] at this; linarith
  have e2 : 1 - (1 - β) / (1 - a) ≤ Real.log (1 - a) - Real.log (1 - β) := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 - β) / (1 - a) by
      apply div_pos <;> linarith)
    rw [Real.log_div (by linarith) (by linarith)] at this; linarith
  have key : 0 ≤ d * (1 - β / a) + (1 - d) * (1 - (1 - β) / (1 - a)) := by
    have h1a : 1 - a ≠ 0 := by intro h; linarith
    have e : d * (1 - β / a) + (1 - d) * (1 - (1 - β) / (1 - a)) = (β - a) * (a - d) / (a * (1 - a)) := by
      field_simp; ring
    rw [e]; apply div_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg ha.le (by linarith))
  nlinarith [mul_le_mul_of_nonneg_left e1 hd.le, mul_le_mul_of_nonneg_left e2 h1d.le]

theorem eps_box (d a β b : ℝ) (hd : 0 < d) (hda : d < a) (haβ : a ≤ β) (hβb : β ≤ b) (hb : b < 1 / 2) :
    (1 - 2 * b) / 2 * min (D2 d a) (a * (1 - a) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2) ≤ epsD d β := by
  unfold epsD bexp
  have hβ : β < 1 / 2 := lt_of_le_of_lt hβb hb
  have hm : min (D2 d a) (a * (1 - a) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2) ≤
      min (D2 d β) (β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2) := by
    apply min_le_min (D2_mono d a β hd hda.le haβ (by linarith))
    apply div_le_div_of_nonneg_right _ log2_pos.le
    apply mul_le_mul_of_nonneg_right _ (by
      have hsq : 1 ≤ Real.sqrt (1 + 2 * d) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
      have : 1 / Real.sqrt (1 + 2 * d) ≤ 1 := by rw [div_le_one (by linarith)]; exact hsq
      linarith)
    nlinarith
  have h0 : 0 ≤ min (D2 d a) (a * (1 - a) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2) := by
    have := bexp_nonneg d a hd hda (by linarith)
    unfold bexp at this; exact this
  calc (1 - 2 * b) / 2 * min (D2 d a) (a * (1 - a) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2)
      ≤ (1 - 2 * β) / 2 * min (D2 d a) (a * (1 - a) * (1 - 1 / Real.sqrt (1 + 2 * d)) / Real.log 2) :=
        mul_le_mul_of_nonneg_right (by linarith) h0
    _ ≤ _ := mul_le_mul_of_nonneg_left hm (by linarith)

end Erdos10.E2.WG
