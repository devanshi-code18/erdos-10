import E6.SignedInterface

/-!
# The complex region bound and the large-deviation exponent for the signed count

* `signedPoly_norm_sq_le`: on the Li–Liu region `D_{25/32}`,
  `‖P(z)‖² ≤ 0.000648820 ‖z‖²`, `P(z) = z⁹(z − a)/(1 − a)`, `a = 119/200`.
* `deviationRate_lower`: `0.501 log 2 < I(25/32)`.

Region bound. With `r = |z|²`, `x = Re z`, `|P(z)|²/|z|² = r⁸(r − 2ax + a²)/(1 − a)²`, increasing in
`r` at fixed `x`; on the boundary `r = w := d/(1 + d − x)`, `x = 1 + d − d/w`, it equals
`q(w)/(1 − a)²` with `q(w) = w⁷(w² + Cw + E)`, `C = a² − 2a(1 + d)`, `E = 2ad`, and `w ≤ 527/1000`.
`q' = w⁶(9w² + 8Cw + 7E)`: `q` increases on `[0, l₁]` and decreases on `[h₁, 527/1000]`, where
`[l₁, h₁] = [493237193, 493237194]·10⁻⁹` contains the critical point; on `[l₁, h₁]`,
`q ≤ h₁⁷(h₁² + C l₁ + E)`. Three exact rational checks finish it.
-/

namespace Erdos10.Explicit.Signed

open Complex Set

noncomputable section

namespace Region

/-- `d = (25/32)²/2` -/
def dd : ℝ := 625 / 2048
/-- `a` -/
def aa : ℝ := 119 / 200
/-- `C = a² − 2a(1 + d)` -/
def CC : ℝ := aa ^ 2 - 2 * aa * (1 + dd)
/-- `E = 2ad` -/
def EE : ℝ := 2 * aa * dd
/-- `M (1 − a)²` -/
def QQ : ℝ := 648820 / 1000000000 * (1 - aa) ^ 2
/-- `q(w) = w⁷(w² + Cw + E)` -/
def qf (w : ℝ) : ℝ := w ^ 9 + CC * w ^ 8 + EE * w ^ 7
/-- `q'(w)/w⁶` -/
def ff (w : ℝ) : ℝ := 9 * w ^ 2 + 8 * CC * w + 7 * EE

/-- the critical box -/
def l1 : ℝ := 493237193 / 1000000000
def h1 : ℝ := 493237194 / 1000000000
/-- the right end -/
def WH : ℝ := 527 / 1000

lemma hasDerivAt_qf (w : ℝ) : HasDerivAt qf (w ^ 6 * ff w) w := by
  have h := ((hasDerivAt_pow 9 w).add ((hasDerivAt_pow 8 w).const_mul CC)).add
    ((hasDerivAt_pow 7 w).const_mul EE)
  have e : qf = fun x => x ^ 9 + CC * x ^ 8 + EE * x ^ 7 := rfl
  rw [e]
  convert h using 1
  unfold ff; push_cast; ring

lemma continuous_qf : Continuous qf := by
  have e : qf = fun x => x ^ 9 + CC * x ^ 8 + EE * x ^ 7 := rfl
  rw [e]; fun_prop

lemma qf_mono : MonotoneOn qf (Icc 0 l1) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) continuous_qf.continuousOn
  · intro x _; exact (hasDerivAt_qf x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_qf x).deriv]
    apply mul_nonneg (by positivity)
    have hl : 0 ≤ ff l1 := by norm_num [ff, l1, CC, EE, aa, dd]
    have hc : 9 * (x + l1) + 8 * CC ≤ 0 := by
      have : x ≤ l1 := hx.2.le
      norm_num [CC, aa, dd, l1] at this ⊢; linarith
    have e : ff x - ff l1 = (x - l1) * (9 * (x + l1) + 8 * CC) := by unfold ff; ring
    have := mul_nonneg_of_nonpos_of_nonpos (by linarith [hx.2] : x - l1 ≤ 0) hc
    linarith

lemma qf_anti : AntitoneOn qf (Icc h1 WH) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) continuous_qf.continuousOn
  · intro x _; exact (hasDerivAt_qf x).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_qf x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    have h1' : ff h1 ≤ 0 := by norm_num [ff, h1, CC, EE, aa, dd]
    have h2' : ff WH ≤ 0 := by norm_num [ff, WH, CC, EE, aa, dd]
    have hW : 0 < WH - h1 := by norm_num [WH, h1]
    have e : ff x * (WH - h1) = (WH - x) * ff h1 + (x - h1) * ff WH +
        9 * (x - h1) * (x - WH) * (WH - h1) := by unfold ff; ring
    have t1 : (WH - x) * ff h1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.2]) h1'
    have t2 : (x - h1) * ff WH ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1]) h2'
    have t3 : 9 * (x - h1) * (x - WH) * (WH - h1) ≤ 0 := by
      have := mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1] : 0 ≤ x - h1) (by linarith [hx.2] : x - WH ≤ 0)
      have := mul_nonpos_of_nonpos_of_nonneg this hW.le
      linarith
    by_contra hpos
    push_neg at hpos
    have := mul_pos hpos hW
    linarith

lemma qf_l1 : qf l1 ≤ QQ := by norm_num [qf, l1, QQ, CC, EE, aa, dd]
lemma qf_h1 : qf h1 ≤ QQ := by norm_num [qf, h1, QQ, CC, EE, aa, dd]
lemma box_bound : h1 ^ 7 * (h1 ^ 2 + CC * l1 + EE) ≤ QQ := by
  norm_num [h1, l1, QQ, CC, EE, aa, dd]

/-- **The polynomial bound** on `[0, 527/1000]`. -/
theorem qf_le (w : ℝ) (h0 : 0 ≤ w) (hW : w ≤ WH) : qf w ≤ QQ := by
  have hl1 : (0 : ℝ) ≤ l1 := by norm_num [l1]
  have hlh : l1 ≤ h1 := by norm_num [l1, h1]
  have hhW : h1 ≤ WH := by norm_num [h1, WH]
  rcases le_or_gt w l1 with h | h
  · exact (qf_mono ⟨h0, h⟩ ⟨hl1, le_rfl⟩ h).trans qf_l1
  rcases le_or_gt h1 w with h' | h'
  · exact (qf_anti ⟨le_rfl, hhW⟩ ⟨h', hW⟩ h').trans qf_h1
  · have hC : CC < 0 := by norm_num [CC, aa, dd]
    have hg : 0 ≤ w ^ 2 + CC * w + EE := by
      have : 0 < EE - CC ^ 2 / 4 := by norm_num [CC, EE, aa, dd]
      nlinarith [sq_nonneg (w + CC / 2)]
    have e : qf w = w ^ 7 * (w ^ 2 + CC * w + EE) := by unfold qf; ring
    rw [e]
    refine le_trans ?_ box_bound
    apply mul_le_mul (pow_le_pow_left₀ h0 h'.le 7) _ hg (by norm_num [h1])
    have : w ^ 2 ≤ h1 ^ 2 := pow_le_pow_left₀ h0 h'.le 2
    have : CC * w ≤ CC * l1 := mul_le_mul_of_nonpos_left h.le hC.le
    linarith

/-- **Reduction to the boundary.** -/
theorem key (x r : ℝ) (hx : x ≤ (dd + Real.sqrt (dd ^ 2 + 4 * dd)) / 2) (hr0 : 0 ≤ r)
    (hr : r ≤ dd / (1 + dd - x)) (hg : 0 ≤ r - 2 * aa * x + aa ^ 2) :
    r ^ 8 * (r - 2 * aa * x + aa ^ 2) ≤ QQ := by
  have hs : Real.sqrt (dd ^ 2 + 4 * dd) ≤ 11463 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num [dd]
  have hx' : x ≤ (dd + 11463 / 10000) / 2 := by linarith
  have hpos : 0 < 1 + dd - x := by norm_num [dd] at hx' ⊢; linarith
  have hdd : 0 < dd := by norm_num [dd]
  set w := dd / (1 + dd - x) with hwdef
  have hw0 : 0 < w := div_pos hdd hpos
  have hwW : w ≤ WH := by
    rw [hwdef, div_le_iff₀ hpos]
    norm_num [WH, dd] at hx' ⊢; linarith
  have hxw : x = 1 + dd - dd / w := by
    have h : dd / w = 1 + dd - x := by rw [hwdef]; field_simp
    linarith
  have hmono : r ^ 8 * (r - 2 * aa * x + aa ^ 2) ≤ w ^ 8 * (w - 2 * aa * x + aa ^ 2) :=
    mul_le_mul (pow_le_pow_left₀ hr0 hr 8) (by linarith) hg (by positivity)
  have heq : w ^ 8 * (w - 2 * aa * x + aa ^ 2) = qf w := by
    rw [hxw]; unfold qf CC EE; field_simp; ring
  rw [heq] at hmono
  exact hmono.trans (qf_le w hw0.le hwW)

end Region

open Region

/-- **Region bound.** On `D_{25/32}`, `‖P(z)‖² ≤ 0.000648820 ‖z‖²`. -/
theorem signedPoly_norm_sq_le (z : ℂ) (hz : region (25 / 32) z) :
    ‖signedPoly z‖ ^ 2 ≤ (648820 / 1000000000 : ℝ) * ‖z‖ ^ 2 := by
  simp only [region] at hz
  obtain ⟨hx, hr⟩ := hz
  have hd : ((25 / 32 : ℝ)) ^ 2 / 2 = dd := by norm_num [dd]
  rw [hd] at hx hr
  have hca : correction = aa := rfl
  rw [Complex.sq_norm, Complex.sq_norm]
  set r := Complex.normSq z with hrdef
  set x := z.re with hxdef
  have hr0 : 0 ≤ r := Complex.normSq_nonneg z
  have hza : Complex.normSq (z - (aa : ℂ)) = r - 2 * aa * x + aa ^ 2 := by
    rw [Complex.normSq_apply, hrdef, hxdef, Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
    ring
  have h1a : Complex.normSq (1 - (aa : ℂ)) = (1 - aa) ^ 2 := by
    rw [show (1 : ℂ) - (aa : ℂ) = ((1 - aa : ℝ) : ℂ) by push_cast; ring, Complex.normSq_ofReal]; ring
  have hP : Complex.normSq (signedPoly z) = r ^ 9 * (r - 2 * aa * x + aa ^ 2) / (1 - aa) ^ 2 := by
    unfold signedPoly
    rw [hca, map_div₀, map_mul, map_pow, hza, h1a]
  have hg : 0 ≤ r - 2 * aa * x + aa ^ 2 := by rw [← hza]; exact Complex.normSq_nonneg _
  have hk := key x r hx hr0 hr hg
  have h1a0 : (0 : ℝ) < (1 - aa) ^ 2 := by norm_num [aa]
  rw [hP, div_le_iff₀ h1a0]
  have : r * (r ^ 8 * (r - 2 * aa * x + aa ^ 2)) ≤ r * QQ := mul_le_mul_of_nonneg_left hk hr0
  have e1 : r ^ 9 * (r - 2 * aa * x + aa ^ 2) = r * (r ^ 8 * (r - 2 * aa * x + aa ^ 2)) := by ring
  have e2 : 648820 / 1000000000 * r * (1 - aa) ^ 2 = r * QQ := by unfold QQ; ring
  rw [e1, e2]; exact this

/-! ### The large-deviation exponent -/

/-- `−log(1 − x) ≤ Σ_{i<n} x^{i+1}/(i+1) + x^{n+1}/(1 − x)` for `0 ≤ x < 1`. -/
lemma neg_log_one_sub_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (n : ℕ) :
    -Real.log (1 - x) ≤ (∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + x ^ (n + 1) / (1 - x) := by
  have habs : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le habs n
  rw [abs_of_nonneg h0] at h
  have := (abs_le.1 h).1
  linarith

/-- **The exponent.** `0.501 log 2 < I(25/32)`. -/
theorem deviationRate_lower : (501 / 1000 : ℝ) * Real.log 2 < deviationRate (25 / 32) := by
  unfold deviationRate
  have e1 : (1 + 25 / 32 : ℝ) = 2 * (1 - 7 / 64) := by norm_num
  have e2 : (1 - 25 / 32 : ℝ) = (1 - 1 / 8) / 2 ^ 2 := by norm_num
  rw [e1, e2, Real.log_mul (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
    Real.log_pow]
  have hA := neg_log_one_sub_le (7 / 64) (by norm_num) (by norm_num) 6
  have hB := neg_log_one_sub_le (1 / 8) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hA hB
  have hL := Real.log_two_gt_d9
  norm_num at hL ⊢
  nlinarith

end

end Erdos10.Explicit.Signed
