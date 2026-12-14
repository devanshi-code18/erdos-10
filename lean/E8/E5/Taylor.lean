import Mathlib

/-!
# Rigorous Taylor bounds for `sin` and `cos` on `[0, ∞)`

The alternating Taylor truncations: for `x ≥ 0`,
`x - x³/6 + x⁵/120 - x⁷/5040 ≤ sin x` and `1 - x²/2 + x⁴/24 - x⁶/720 ≤ cos x`,
by the usual chain of monotonicity arguments (each difference has the previous one as derivative).
-/

namespace E5

open Real

lemma nonneg_of_deriv_nonneg {f : ℝ → ℝ} (hdiff : Differentiable ℝ f) (h0 : f 0 = 0)
    (hd : ∀ x, 0 < x → 0 ≤ deriv f x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
      hdiff.differentiableOn
    intro y hy
    rw [interior_Ici] at hy
    exact hd y hy
  have := hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx
  linarith

lemma sin_ge3 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ sin x := by
  rcases eq_or_lt_of_le hx with rfl | h
  · simp
  · exact (sin_gt_sub_cube h).le

lemma cos_le4 {x : ℝ} (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f : ℝ → ℝ := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t
  have hd : ∀ t, deriv f t = -t + t ^ 3 / 6 + sin t := by
    intro t; simp (disch := fun_prop) [f]; ring
  have := nonneg_of_deriv_nonneg (f := f) (by fun_prop) (by simp [f])
    (fun t ht => by rw [hd]; linarith [sin_ge3 ht.le]) hx
  simp only [f] at this; linarith

lemma sin_le5 {x : ℝ} (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t => t - t ^ 3 / 6 + t ^ 5 / 120 - sin t
  have hd : ∀ t, deriv f t = 1 - t ^ 2 / 2 + t ^ 4 / 24 - cos t := by
    intro t; simp (disch := fun_prop) [f]; ring
  have := nonneg_of_deriv_nonneg (f := f) (by fun_prop) (by simp [f])
    (fun t ht => by rw [hd]; linarith [cos_le4 ht.le]) hx
  simp only [f] at this; linarith

lemma cos_ge6 {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ cos x := by
  let f : ℝ → ℝ := fun t => cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hd : ∀ t, deriv f t = -sin t + t - t ^ 3 / 6 + t ^ 5 / 120 := by
    intro t; simp (disch := fun_prop) [f]; ring
  have := nonneg_of_deriv_nonneg (f := f) (by fun_prop) (by simp [f])
    (fun t ht => by rw [hd]; linarith [sin_le5 ht.le]) hx
  simp only [f] at this; linarith

lemma sin_ge7 {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin x := by
  let f : ℝ → ℝ := fun t => sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hd : ∀ t, deriv f t = cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720) := by
    intro t; simp (disch := fun_prop) [f]; ring
  have := nonneg_of_deriv_nonneg (f := f) (by fun_prop) (by simp [f])
    (fun t ht => by rw [hd]; linarith [cos_ge6 ht.le]) hx
  simp only [f] at this; linarith

/-- `π` bounds used by the certificate -/
lemma pi_lo : (314159265 : ℝ) / 10 ^ 8 < π := by
  have := Real.pi_gt_d20; norm_num at this ⊢; linarith

lemma pi_hi : π < (314159266 : ℝ) / 10 ^ 8 := by
  have := Real.pi_lt_d20; norm_num at this ⊢; linarith

/-- **Lower bound for `sin(π d)`, `0 ≤ d ≤ 1/4`.** -/
lemma sin_pi_ge_small {d : ℝ} (h0 : 0 ≤ d) (h1 : d ≤ 1 / 4) :
    let x := (314159265 : ℝ) / 10 ^ 8 * d
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ sin (π * d) := by
  intro x
  have hx0 : 0 ≤ x := by positivity
  refine (sin_ge7 hx0).trans ?_
  apply sin_le_sin_of_le_of_le_pi_div_two
  · have := pi_pos; linarith
  · have := pi_pos; nlinarith
  · exact mul_le_mul_of_nonneg_right pi_lo.le h0

/-- **Lower bound for `sin(π d)`, `1/4 ≤ d ≤ 1/2`** via `sin(π d) = cos(π(1/2 - d))`. -/
lemma sin_pi_ge_large {d : ℝ} (h0 : 1 / 4 ≤ d) (h1 : d ≤ 1 / 2) :
    let y := (314159266 : ℝ) / 10 ^ 8 * (1 / 2 - d)
    1 - y ^ 2 / 2 + y ^ 4 / 24 - y ^ 6 / 720 ≤ sin (π * d) := by
  intro y
  have hy0 : 0 ≤ y := by have : 0 ≤ 1 / 2 - d := by linarith
                         positivity
  refine (cos_ge6 hy0).trans ?_
  have e : sin (π * d) = cos (π * (1 / 2 - d)) := by
    rw [← Real.sin_pi_div_two_sub]; congr 1; ring
  rw [e]
  apply cos_le_cos_of_nonneg_of_le_pi
  · have := pi_pos; have : 0 ≤ 1 / 2 - d := by linarith
    positivity
  · have : y ≤ (314159266 : ℝ) / 10 ^ 8 * (1 / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
    have := pi_lo; nlinarith
  · exact mul_le_mul_of_nonneg_right pi_hi.le (by linarith)

end E5
