import E2.WG1

/-!
# Proposition 6.16(ii), part 2: entropy in bits, Chernoff and atom bounds

`H2 x = (−x ln x − (1−x) ln(1−x))/ln 2`, `D2 d b = (d ln(d/b) + (1−d) ln((1−d)/(1−b)))/ln 2`.
With `y = β/(1−β)` and `0 < δ < β < 1`:
* `chernoff`: `Σ_{v<2^m, wt v ≤ δ m} y^{wt v} ≤ (1+y)^m 2^{−m D2(δ‖β)}`;
* `atom_eq`: `y^{δ m} = (1+y)^m 2^{−m (H2 δ + D2(δ‖β))}`;
* `strings_le`: `#{v < 2^s : wt v ≤ δ s} ≤ 2^{s H2 δ}` (`δ ≤ 1/2`);
* `ball_eq`: `(1+y)^K y^{−β K} = 2^{K H2 β}`;
* `D2_pos`: `D2(δ‖β) > 0` for `δ ≠ β`.
Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

noncomputable def H2 (x : ℝ) : ℝ := (-(x * log x) - (1 - x) * log (1 - x)) / log 2

noncomputable def D2 (d b : ℝ) : ℝ := (d * log (d / b) + (1 - d) * log ((1 - d) / (1 - b))) / log 2

theorem log2_pos : 0 < log 2 := log_pos (by norm_num)

theorem two_rpow (x : ℝ) : (2 : ℝ) ^ x = exp (log 2 * x) := by
  rw [rpow_def_of_pos (by norm_num)]

/-- `x^a` as an exponential. -/
theorem rpow_exp (x a : ℝ) (hx : 0 < x) : x ^ a = exp (log x * a) := rpow_def_of_pos hx a

theorem pow_exp (x : ℝ) (m : ℕ) (hx : 0 < x) : x ^ m = exp (log x * m) := by
  rw [← rpow_natCast, rpow_exp x m hx]

theorem chernoff (m : ℕ) (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1) :
    ∑ v ∈ (range (2 ^ m)).filter (fun v => (wt v : ℝ) ≤ δ * m), (β / (1 - β)) ^ wt v ≤
      (1 + β / (1 - β)) ^ m * (2 : ℝ) ^ (-(m * D2 δ β)) := by
  have hβ0 : 0 < β := lt_trans hδ hδβ
  have h1β : 0 < 1 - β := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  set x := δ * (1 - β) / ((1 - δ) * β) with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by
    rw [hxdef, div_le_one (by positivity)]; nlinarith
  refine (tail_le m (β / (1 - β)) x (δ * m) (by positivity) hx0 hx1).trans (le_of_eq ?_)
  have e1 : 1 + x * (β / (1 - β)) = 1 / (1 - δ) := by rw [hxdef]; field_simp; ring
  have e2 : 1 + β / (1 - β) = 1 / (1 - β) := by field_simp; ring
  rw [e1, e2, rpow_exp x _ hx0, pow_exp _ m (by positivity), pow_exp _ m (by positivity), two_rpow,
    ← exp_add, ← exp_add]
  congr 1
  have lx : log x = log δ + log (1 - β) - log (1 - δ) - log β := by
    rw [hxdef, log_div (by positivity) (by positivity), log_mul hδ.ne' h1β.ne',
      log_mul h1δ.ne' hβ0.ne']; ring
  rw [lx, log_div one_ne_zero h1δ.ne', log_div one_ne_zero h1β.ne', log_one, D2,
    log_div hδ.ne' hβ0.ne', log_div h1δ.ne' h1β.ne']
  field_simp
  ring

theorem atom_eq (m : ℕ) (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1) :
    (β / (1 - β)) ^ (δ * m) = (1 + β / (1 - β)) ^ m * (2 : ℝ) ^ (-(m * (H2 δ + D2 δ β))) := by
  have hβ0 : 0 < β := lt_trans hδ hδβ
  have h1β : 0 < 1 - β := by linarith
  have h1δ : 0 < 1 - δ := by linarith
  have e2 : 1 + β / (1 - β) = 1 / (1 - β) := by field_simp; ring
  rw [e2, rpow_exp _ _ (by positivity), pow_exp _ m (by positivity), two_rpow, ← exp_add]
  congr 1
  rw [log_div hβ0.ne' h1β.ne', log_div one_ne_zero h1β.ne', log_one, H2, D2,
    log_div hδ.ne' hβ0.ne', log_div h1δ.ne' h1β.ne']
  field_simp
  ring

theorem strings_le (s : ℕ) (δ : ℝ) (hδ : 0 < δ) (hδ2 : δ ≤ 1 / 2) :
    (((range (2 ^ s)).filter (fun v => (wt v : ℝ) ≤ δ * s)).card : ℝ) ≤ (2 : ℝ) ^ (s * H2 δ) := by
  have h1δ : 0 < 1 - δ := by linarith
  set x := δ / (1 - δ) with hxdef
  have hx0 : 0 < x := by positivity
  have hx1 : x ≤ 1 := by rw [hxdef, div_le_one h1δ]; linarith
  have h := tail_le s 1 x (δ * s) zero_le_one hx0 hx1
  simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans (le_of_eq ?_)
  have e1 : 1 + x = 1 / (1 - δ) := by rw [hxdef]; field_simp; ring
  rw [e1, rpow_exp x _ hx0, pow_exp _ s (by positivity), two_rpow, ← exp_add]
  congr 1
  rw [hxdef, log_div hδ.ne' h1δ.ne', log_div one_ne_zero h1δ.ne', log_one, H2]
  field_simp
  ring

theorem ball_eq (K : ℕ) (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1) :
    (1 + β / (1 - β)) ^ K * (β / (1 - β)) ^ (-(β * K)) = (2 : ℝ) ^ (K * H2 β) := by
  have h1β : 0 < 1 - β := by linarith
  have e2 : 1 + β / (1 - β) = 1 / (1 - β) := by field_simp; ring
  rw [e2, rpow_exp _ _ (by positivity), pow_exp _ K (by positivity), two_rpow, ← exp_add]
  congr 1
  rw [log_div hβ0.ne' h1β.ne', log_div one_ne_zero h1β.ne', log_one, H2]
  field_simp
  ring

/-- Gibbs: `D2(δ‖β) > 0` for `δ ≠ β` in `(0,1)`. -/
theorem D2_pos (δ β : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1) (hβ : 0 < β) (hβ1 : β < 1) (hne : δ ≠ β) :
    0 < D2 δ β := by
  unfold D2
  apply div_pos _ log2_pos
  have h1δ : 0 < 1 - δ := by linarith
  have h1β : 0 < 1 - β := by linarith
  -- `log t ≥ 1 − 1/t`, strict for `t ≠ 1`
  have hA : δ * (1 - β / δ) < δ * log (δ / β) := by
    apply mul_lt_mul_of_pos_left _ hδ
    have := log_lt_sub_one_of_pos (show 0 < β / δ by positivity) (by
      intro h; apply hne; field_simp at h; linarith)
    rw [log_div hδ.ne' hβ.ne']; rw [log_div hβ.ne' hδ.ne'] at this; linarith
  have hB : (1 - δ) * (1 - (1 - β) / (1 - δ)) ≤ (1 - δ) * log ((1 - δ) / (1 - β)) := by
    apply mul_le_mul_of_nonneg_left _ h1δ.le
    have := log_le_sub_one_of_pos (show 0 < (1 - β) / (1 - δ) by positivity)
    rw [log_div h1δ.ne' h1β.ne']; rw [log_div h1β.ne' h1δ.ne'] at this; linarith
  have e : δ * (1 - β / δ) + (1 - δ) * (1 - (1 - β) / (1 - δ)) = 0 := by field_simp; ring
  linarith

end Erdos10.E2.WG
