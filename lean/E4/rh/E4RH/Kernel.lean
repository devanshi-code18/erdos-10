import E4

/-!
# Mean value from the explicit formula: the analytic kernel lemma

For `σ ∈ ℂ` with `Re σ = 1/2`, `h > 0` and `x > 0` let
`c σ x = ((x+h)^σ - x^σ)/σ` and `w σ x = ((x+h)^σ x^{-σ} - 1)/σ`, so `c σ x = x^σ w σ x`.

`kernel_bound`: for `Re σ = Re τ = 1/2`, `1 ≤ X`, `0 < h ≤ X`,
`‖∫_X^{2X} c σ x · c τ x dx‖ ≤ 7 h X (W σ + W τ) min(1, 1/|Im(σ+τ)|)`, where
`W σ = min (h/X) (3/‖σ‖)`.
-/

namespace E4RH

open Real Complex MeasureTheory intervalIntegral Set

noncomputable section

/-- `c σ x = ((x+h)^σ - x^σ)/σ` -/
def cc (h : ℝ) (σ : ℂ) (x : ℝ) : ℂ := (((x + h : ℝ) : ℂ) ^ σ - (x : ℂ) ^ σ) / σ

/-- `w σ x = ((x+h)^σ x^{-σ} - 1)/σ` -/
def ww (h : ℝ) (σ : ℂ) (x : ℝ) : ℂ := (((x + h : ℝ) : ℂ) ^ σ * (x : ℂ) ^ (-σ) - 1) / σ

/-- `W σ = min (h/X) (3/‖σ‖)` -/
def WW (h X : ℝ) (σ : ℂ) : ℝ := min (h / X) (3 / ‖σ‖)

lemma ne_zero_of_re (σ : ℂ) (hσ : σ.re = 1 / 2) : σ ≠ 0 := by
  intro h; rw [h] at hσ; norm_num at hσ

lemma cc_eq (h : ℝ) (σ : ℂ) (x : ℝ) (hx : 0 < x) : cc h σ x = (x : ℂ) ^ σ * ww h σ x := by
  unfold cc ww
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  rw [Complex.cpow_neg]
  have h1 : (x : ℂ) ^ σ ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  field_simp

lemma norm_cpow_half (y : ℝ) (hy : 0 < y) (σ : ℂ) (hσ : σ.re = 1 / 2) :
    ‖(y : ℂ) ^ σ‖ = y ^ (1 / 2 : ℝ) := by
  rw [norm_cpow_eq_rpow_re_of_pos hy, hσ]

lemma norm_cpow_re (y : ℝ) (hy : 0 < y) (σ : ℂ) : ‖(y : ℂ) ^ σ‖ = y ^ σ.re :=
  norm_cpow_eq_rpow_re_of_pos hy σ

/-- `|w σ x| ≤ h/x` -/
lemma norm_ww_le_h (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (σ : ℂ) (hσ : σ.re = 1 / 2) :
    ‖ww h σ x‖ ≤ h / x := by
  have hσ0 := ne_zero_of_re σ hσ
  -- `f s = ((x+s)^σ x^{-σ} - 1)/σ` on `[0, h]`
  set f : ℝ → ℂ := fun s => (((x + s : ℝ) : ℂ) ^ σ * (x : ℂ) ^ (-σ) - 1) / σ with hf
  set f' : ℝ → ℂ := fun s => ((x + s : ℝ) : ℂ) ^ (σ - 1) * (x : ℂ) ^ (-σ) with hf'
  have hderiv : ∀ s ∈ Icc (0 : ℝ) h, HasDerivWithinAt f (f' s) (Icc 0 h) s := by
    intro s hs
    have hxs : x + s ≠ 0 := by linarith [hs.1]
    have h1 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) ^ σ) (σ * ((x + s : ℝ) : ℂ) ^ (σ - 1)) (x + s) :=
      hasDerivAt_ofReal_cpow_const hxs hσ0
    have h2 : HasDerivAt (fun t : ℝ => ((x + t : ℝ) : ℂ) ^ σ) (σ * ((x + s : ℝ) : ℂ) ^ (σ - 1)) s :=
      h1.comp_const_add x s
    have h3 := ((h2.mul_const ((x : ℂ) ^ (-σ))).sub_const 1).div_const σ
    apply HasDerivAt.hasDerivWithinAt
    convert h3 using 1
    simp only [hf']; field_simp
  have hbound : ∀ s ∈ Ico (0 : ℝ) h, ‖f' s‖ ≤ 1 / x := by
    intro s hs
    have hxs : 0 < x + s := by linarith [hs.1]
    simp only [hf', norm_mul]
    rw [norm_cpow_re _ hxs, norm_cpow_re _ hx]
    simp only [sub_re, one_re, neg_re, hσ]
    have e1 : (x + s) ^ (1 / 2 - 1 : ℝ) ≤ x ^ (1 / 2 - 1 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos hx (by linarith [hs.1]) (by norm_num)
    have e2 : x ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) : ℝ) = 1 / x := by
      rw [← Real.rpow_add hx]; norm_num; exact Real.rpow_neg_one x
    calc (x + s) ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) : ℝ) ≤ x ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) : ℝ) :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = 1 / x := e2
  have key := norm_image_sub_le_of_norm_deriv_le_segment' hderiv hbound h ⟨hh, le_rfl⟩
  have hf0 : f 0 = 0 := by
    simp only [hf, add_zero]
    rw [Complex.cpow_neg, mul_inv_cancel₀]; · simp
    rw [Ne, Complex.cpow_eq_zero_iff]; push_neg; intro h0; exact absurd h0 (by exact_mod_cast hx.ne')
  rw [hf0, sub_zero] at key
  have : f h = ww h σ x := rfl
  rw [this] at key
  calc ‖ww h σ x‖ ≤ 1 / x * (h - 0) := key
    _ = h / x := by ring

/-- `|w σ x| ≤ 3/‖σ‖` when `h ≤ x` -/
lemma norm_ww_le_inv (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (hhx : h ≤ x) (σ : ℂ)
    (hσ : σ.re = 1 / 2) : ‖ww h σ x‖ ≤ 3 / ‖σ‖ := by
  have hσ0 := ne_zero_of_re σ hσ
  unfold ww
  rw [norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  have hxh : 0 < x + h := by linarith
  calc ‖((x + h : ℝ) : ℂ) ^ σ * (x : ℂ) ^ (-σ) - 1‖
      ≤ ‖((x + h : ℝ) : ℂ) ^ σ * (x : ℂ) ^ (-σ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = (x + h) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ) + 1 := by
        rw [norm_mul, norm_cpow_re _ hxh, norm_cpow_re _ hx, neg_re, hσ]; simp
    _ ≤ 3 := by
        have e : (x + h) ^ (1 / 2 : ℝ) * x ^ (-(1 / 2) : ℝ) = ((x + h) / x) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_neg hx.le, Real.div_rpow hxh.le hx.le]; ring
        rw [e]
        have h2 : (x + h) / x ≤ 4 := by rw [div_le_iff₀ hx]; linarith
        have h3 : ((x + h) / x) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) h2 (by norm_num)
        have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        linarith

/-- derivative of `w σ`: `w σ' x = -h (x+h)^{σ-1} x^{-σ-1}` -/
lemma hasDerivAt_ww (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (σ : ℂ) (hσ0 : σ ≠ 0) :
    HasDerivAt (ww h σ) (-(h : ℂ) * ((x + h : ℝ) : ℂ) ^ (σ - 1) * (x : ℂ) ^ (-σ - 1)) x := by
  have hxh : x + h ≠ 0 := by linarith
  have h1 : HasDerivAt (fun t : ℝ => ((t + h : ℝ) : ℂ) ^ σ) (σ * ((x + h : ℝ) : ℂ) ^ (σ - 1)) x :=
    (hasDerivAt_ofReal_cpow_const hxh hσ0).comp_add_const x h
  have hnσ : -σ ≠ 0 := neg_ne_zero.2 hσ0
  have h2 : HasDerivAt (fun t : ℝ => ((t : ℝ) : ℂ) ^ (-σ)) (-σ * (x : ℂ) ^ (-σ - 1)) x :=
    hasDerivAt_ofReal_cpow_const hx.ne' hnσ
  have h3 := ((h1.mul h2).sub_const 1).div_const σ
  unfold ww
  convert h3 using 1
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hxh0 : ((x + h : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hxh
  -- `(x+h)^σ = (x+h)^(σ-1) (x+h)` and `x^(-σ) = x^(-σ-1) x`
  have e1 : ((x + h : ℝ) : ℂ) ^ σ = ((x + h : ℝ) : ℂ) ^ (σ - 1) * ((x + h : ℝ) : ℂ) := by
    have := Complex.cpow_add (σ - 1) 1 hxh0
    rwa [Complex.cpow_one, sub_add_cancel] at this
  have e2 : (x : ℂ) ^ (-σ) = (x : ℂ) ^ (-σ - 1) * (x : ℂ) := by
    have := Complex.cpow_add (-σ - 1) 1 hx0
    rwa [Complex.cpow_one, sub_add_cancel] at this
  rw [e1, e2]
  push_cast
  field_simp
  ring

/-- `|w σ' x| ≤ h/x²` -/
lemma norm_deriv_ww_le (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (σ : ℂ) (hσ : σ.re = 1 / 2) :
    ‖-(h : ℂ) * ((x + h : ℝ) : ℂ) ^ (σ - 1) * (x : ℂ) ^ (-σ - 1)‖ ≤ h / x ^ 2 := by
  have hxh : 0 < x + h := by linarith
  rw [norm_mul, norm_mul, norm_neg, norm_cpow_re _ hxh, norm_cpow_re _ hx]
  simp only [sub_re, one_re, neg_re, hσ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh]
  have e1 : (x + h) ^ (1 / 2 - 1 : ℝ) ≤ x ^ (1 / 2 - 1 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hx (by linarith) (by norm_num)
  have e2 : x ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) - 1 : ℝ) = 1 / x ^ 2 := by
    rw [← Real.rpow_add hx]; norm_num
  calc h * (x + h) ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) - 1 : ℝ)
      ≤ h * x ^ (1 / 2 - 1 : ℝ) * x ^ (-(1 / 2) - 1 : ℝ) := by gcongr
    _ = h / x ^ 2 := by rw [mul_assoc, e2]; ring

end

end E4RH

namespace E4RH

open Real Complex MeasureTheory intervalIntegral Set

noncomputable section

lemma contAt_cpow (c : ℂ) (x : ℝ) (hx : 0 < x) : ContinuousAt (fun y : ℝ => (y : ℂ) ^ c) x := by
  by_cases hc : c = 0
  · subst hc; simp only [Complex.cpow_zero]; exact continuousAt_const
  · exact (hasDerivAt_ofReal_cpow_const hx.ne' hc).continuousAt

lemma contAt_cpow_add (c : ℂ) (h x : ℝ) (hx : 0 < x + h) :
    ContinuousAt (fun y : ℝ => ((y + h : ℝ) : ℂ) ^ c) x :=
  ContinuousAt.comp (f := fun y : ℝ => y + h) (g := fun y : ℝ => (y : ℂ) ^ c)
    (contAt_cpow c (x + h) hx) ((continuous_id.add continuous_const).continuousAt)

lemma contAt_ww (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (σ : ℂ) (hσ0 : σ ≠ 0) :
    ContinuousAt (ww h σ) x :=
  (hasDerivAt_ww h x hh hx σ hσ0).continuousAt

/-- the derivative of `w σ` as a function -/
def dww (h : ℝ) (σ : ℂ) (x : ℝ) : ℂ := -(h : ℂ) * ((x + h : ℝ) : ℂ) ^ (σ - 1) * (x : ℂ) ^ (-σ - 1)

lemma contAt_dww (h x : ℝ) (hh : 0 ≤ h) (hx : 0 < x) (σ : ℂ) : ContinuousAt (dww h σ) x := by
  unfold dww
  exact (continuousAt_const.mul (contAt_cpow_add _ h x (by linarith))).mul (contAt_cpow _ x hx)

/-- trivial bound: `‖∫_X^{2X} x^{r+1} v‖ ≤ 2X · M · X` if `Re r = 0`, `‖v‖ ≤ M` on `[X, 2X]` -/
lemma triv_bound (r : ℂ) (hr : r.re = 0) (X M : ℝ) (hX : 0 < X) (v : ℝ → ℂ)
    (hv : ∀ x ∈ Icc X (2 * X), ‖v x‖ ≤ M) :
    ‖∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * v x‖ ≤ 2 * X * M * X := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hv X ⟨le_rfl, by linarith⟩)
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := X) (b := 2 * X)
    (C := 2 * X * M) (f := fun x => (x : ℂ) ^ (r + 1) * v x) (by
      intro x hx
      rw [uIoc_of_le (by linarith)] at hx
      have hx' : x ∈ Icc X (2 * X) := ⟨hx.1.le, hx.2⟩
      have hx0 : 0 < x := by linarith [hx.1]
      rw [norm_mul, norm_cpow_re _ hx0]
      simp only [add_re, hr, one_re, zero_add, Real.rpow_one]
      exact mul_le_mul hx'.2 (hv x hx') (norm_nonneg _) (by positivity))
  rwa [show |2 * X - X| = X by rw [abs_of_nonneg (by linarith)]; ring] at this

/-- the antiderivative `x^{r+2}/(r+2)` -/
def uu (r : ℂ) (y : ℝ) : ℂ := (y : ℂ) ^ (r + 1 + 1) / (r + 1 + 1)

/-- integration by parts bound -/
lemma ibp_bound (r : ℂ) (hr : r.re = 0) (X M M' : ℝ) (hX : 0 < X) (v v' : ℝ → ℂ)
    (hV : ∀ x ∈ Icc X (2 * X), HasDerivAt v (v' x) x)
    (hV' : ContinuousOn v' (Icc X (2 * X)))
    (hv : ∀ x ∈ Icc X (2 * X), ‖v x‖ ≤ M) (hv' : ∀ x ∈ Icc X (2 * X), ‖v' x‖ ≤ M') :
    ‖∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * v x‖ ≤ (5 * X ^ 2 * M + 4 * X ^ 3 * M') / ‖r + 2‖ := by
  have hr1 : r + 1 ≠ -1 := by
    intro h'; have := congrArg Complex.re h'; simp [hr] at this <;> norm_num at this
  have hr2 : r + 1 + 1 ≠ 0 := by
    intro h'; have := congrArg Complex.re h'; simp [hr] at this <;> norm_num at this
  have hn : 0 < ‖r + 1 + 1‖ := norm_pos_iff.2 hr2
  have hX2 : X ≤ 2 * X := by linarith
  have hU : ∀ x ∈ uIcc X (2 * X), HasDerivAt (uu r) ((x : ℂ) ^ (r + 1)) x := by
    intro x hx
    rw [uIcc_of_le hX2] at hx
    exact hasDerivAt_ofReal_cpow_const' (by linarith [hx.1]) hr1
  have hU' : IntervalIntegrable (fun x : ℝ => (x : ℂ) ^ (r + 1)) volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable
    intro x hx
    rw [uIcc_of_le hX2] at hx
    exact (contAt_cpow _ x (by linarith [hx.1])).continuousWithinAt
  have hVi : IntervalIntegrable v' volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hX2]
  have hV2 : ∀ x ∈ uIcc X (2 * X), HasDerivAt v (v' x) x := by
    intro x hx; rw [uIcc_of_le hX2] at hx; exact hV x hx
  have hparts : ∫ x in X..2 * X, v x * (x : ℂ) ^ (r + 1) =
      v (2 * X) * uu r (2 * X) - v X * uu r X - ∫ x in X..2 * X, v' x * uu r x :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul (u := v) (v := uu r) (u' := v')
      (v' := fun x : ℝ => (x : ℂ) ^ (r + 1)) hV2 hU hVi hU'
  have e : ∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * v x = ∫ x in X..2 * X, v x * (x : ℂ) ^ (r + 1) := by
    congr 1; funext x; ring
  rw [e, hparts]
  have bu : ∀ x ∈ Icc X (2 * X), ‖uu r x‖ ≤ (2 * X) ^ 2 / ‖r + 1 + 1‖ := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    simp only [uu, norm_div, norm_cpow_re _ hx0]
    simp only [add_re, hr, one_re]; norm_num
    gcongr
    exact hx.2
  have bX : ‖v X * uu r X‖ ≤ M * (X ^ 2 / ‖r + 1 + 1‖) := by
    rw [norm_mul]
    apply mul_le_mul (hv X ⟨le_rfl, hX2⟩) _ (norm_nonneg _) ((norm_nonneg _).trans (hv X ⟨le_rfl, hX2⟩))
    simp only [uu, norm_div, norm_cpow_re _ hX]
    simp only [add_re, hr, one_re]; norm_num
  have b2X : ‖v (2 * X) * uu r (2 * X)‖ ≤ M * ((2 * X) ^ 2 / ‖r + 1 + 1‖) := by
    rw [norm_mul]
    exact mul_le_mul (hv (2 * X) ⟨hX2, le_rfl⟩) (bu (2 * X) ⟨hX2, le_rfl⟩) (norm_nonneg _)
      ((norm_nonneg _).trans (hv X ⟨le_rfl, hX2⟩))
  have bint : ‖∫ x in X..2 * X, v' x * uu r x‖ ≤ M' * ((2 * X) ^ 2 / ‖r + 1 + 1‖) * X := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := X) (b := 2 * X)
      (C := M' * ((2 * X) ^ 2 / ‖r + 1 + 1‖)) (f := fun x => v' x * uu r x) (by
        intro x hx
        rw [uIoc_of_le hX2] at hx
        have hx' : x ∈ Icc X (2 * X) := ⟨hx.1.le, hx.2⟩
        rw [norm_mul]
        exact mul_le_mul (hv' x hx') (bu x hx') (norm_nonneg _)
          ((norm_nonneg _).trans (hv' x hx')))
    rwa [show |2 * X - X| = X by rw [abs_of_nonneg (by linarith)]; ring] at this
  have e2 : r + 1 + 1 = r + 2 := by ring
  rw [e2] at bX b2X bint
  calc ‖v (2 * X) * uu r (2 * X) - v X * uu r X - ∫ x in X..2 * X, v' x * uu r x‖
      ≤ ‖v (2 * X) * uu r (2 * X)‖ + ‖v X * uu r X‖ + ‖∫ x in X..2 * X, v' x * uu r x‖ := by
        apply (norm_sub_le _ _).trans; gcongr; exact norm_sub_le _ _
    _ ≤ M * ((2 * X) ^ 2 / ‖r + 2‖) + M * (X ^ 2 / ‖r + 2‖) + M' * ((2 * X) ^ 2 / ‖r + 2‖) * X := by
        gcongr
    _ = (5 * X ^ 2 * M + 4 * X ^ 3 * M') / ‖r + 2‖ := by ring

/-- **the kernel bound** -/
theorem kernel_bound (σ τ : ℂ) (hσ : σ.re = 1 / 2) (hτ : τ.re = 1 / 2) (X h : ℝ) (hX : 1 ≤ X)
    (hh : 0 < h) (hhX : h ≤ X) :
    ‖∫ x in X..2 * X, cc h σ x * cc h τ x‖ ≤
      14 * h * X * (WW h X σ + WW h X τ) / (1 + |(σ + τ).im|) := by
  have hX0 : 0 < X := by linarith
  have hσ0 := ne_zero_of_re σ hσ
  have hτ0 := ne_zero_of_re τ hτ
  have hWσ0 : 0 ≤ WW h X σ := le_min (by positivity) (by positivity)
  have hWτ0 : 0 ≤ WW h X τ := le_min (by positivity) (by positivity)
  have bw : ∀ ρ : ℂ, ρ.re = 1 / 2 → ∀ x ∈ Icc X (2 * X), ‖ww h ρ x‖ ≤ WW h X ρ := by
    intro ρ hρ x hx
    have hx0 : 0 < x := by linarith [hx.1]
    apply le_min
    · exact (norm_ww_le_h h x hh.le hx0 ρ hρ).trans (div_le_div_of_nonneg_left hh.le hX0 hx.1)
    · exact norm_ww_le_inv h x hh.le hx0 (by linarith [hx.1]) ρ hρ
  have bdw : ∀ ρ : ℂ, ρ.re = 1 / 2 → ∀ x ∈ Icc X (2 * X), ‖dww h ρ x‖ ≤ h / X ^ 2 := by
    intro ρ hρ x hx
    have hx0 : 0 < x := by linarith [hx.1]
    exact (norm_deriv_ww_le h x hh.le hx0 ρ hρ).trans
      (div_le_div_of_nonneg_left hh.le (by positivity) (pow_le_pow_left₀ hX0.le hx.1 2))
  have hWW : WW h X σ * WW h X τ ≤ h / X * (WW h X σ + WW h X τ) / 2 := by
    have h1 : WW h X σ ≤ h / X := min_le_left _ _
    have h2 : WW h X τ ≤ h / X := min_le_left _ _
    nlinarith
  set r : ℂ := σ + τ - 1 with hr
  have hrre : r.re = 0 := by simp only [hr, sub_re, add_re, hσ, hτ, one_re]; norm_num
  have hint : ∫ x in X..2 * X, cc h σ x * cc h τ x =
      ∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * (ww h σ x * ww h τ x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : 0 < x := by linarith [hx.1]
    simp only
    rw [cc_eq h σ x hx0, cc_eq h τ x hx0, hr, sub_add_cancel,
      Complex.cpow_add _ _ (by exact_mod_cast hx0.ne')]
    ring
  rw [hint]
  have hθ : (σ + τ).im = r.im := by simp [hr]
  -- bounds for `v = w σ w τ` and `v'`
  have hv : ∀ x ∈ Icc X (2 * X), ‖ww h σ x * ww h τ x‖ ≤ WW h X σ * WW h X τ := by
    intro x hx; rw [norm_mul]
    exact mul_le_mul (bw σ hσ x hx) (bw τ hτ x hx) (norm_nonneg _) hWσ0
  have hv' : ∀ x ∈ Icc X (2 * X),
      ‖dww h σ x * ww h τ x + ww h σ x * dww h τ x‖ ≤ h / X ^ 2 * (WW h X σ + WW h X τ) := by
    intro x hx
    calc _ ≤ ‖dww h σ x * ww h τ x‖ + ‖ww h σ x * dww h τ x‖ := norm_add_le _ _
      _ = ‖dww h σ x‖ * ‖ww h τ x‖ + ‖ww h σ x‖ * ‖dww h τ x‖ := by rw [norm_mul, norm_mul]
      _ ≤ h / X ^ 2 * WW h X τ + WW h X σ * (h / X ^ 2) := by
          gcongr
          · exact bdw σ hσ x hx
          · exact bw τ hτ x hx
          · exact bw σ hσ x hx
          · exact bdw τ hτ x hx
      _ = h / X ^ 2 * (WW h X σ + WW h X τ) := by ring
  have hT := triv_bound r hrre X _ hX0 (fun x => ww h σ x * ww h τ x) hv
  have hI := ibp_bound r hrre X _ _ hX0 (fun x => ww h σ x * ww h τ x)
    (fun x => dww h σ x * ww h τ x + ww h σ x * dww h τ x)
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (hasDerivAt_ww h x hh.le hx0 σ hσ0).mul (hasDerivAt_ww h x hh.le hx0 τ hτ0))
    (fun x hx => by
      have hx0 : 0 < x := by linarith [hx.1]
      exact (((contAt_dww h x hh.le hx0 σ).mul (contAt_ww h x hh.le hx0 τ hτ0)).add
        ((contAt_ww h x hh.le hx0 σ hσ0).mul (contAt_dww h x hh.le hx0 τ))).continuousWithinAt)
    hv hv'
  set S := WW h X σ + WW h X τ with hS
  have hS0 : 0 ≤ S := by positivity
  have hpos : 0 ≤ h * X * S := by positivity
  -- trivial bound in final form
  have hT' : ‖∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * (ww h σ x * ww h τ x)‖ ≤ h * X * S := by
    refine hT.trans ?_
    calc 2 * X * (WW h X σ * WW h X τ) * X ≤ 2 * X * (h / X * S / 2) * X := by gcongr
      _ = h * X * S := by field_simp
  -- integration-by-parts bound in final form
  have hI' : ‖∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * (ww h σ x * ww h τ x)‖ ≤
      7 * h * X * S / ‖r + 2‖ := by
    refine hI.trans ?_
    have hn : 0 < ‖r + 2‖ := by
      rw [norm_pos_iff]; intro h'; have := congrArg Complex.re h'; simp [hrre] at this
    apply div_le_div_of_nonneg_right _ hn.le
    calc 5 * X ^ 2 * (WW h X σ * WW h X τ) + 4 * X ^ 3 * (h / X ^ 2 * S)
        ≤ 5 * X ^ 2 * (h / X * S / 2) + 4 * X ^ 3 * (h / X ^ 2 * S) := by gcongr
      _ = 6.5 * h * X * S := by field_simp; ring
      _ ≤ 7 * h * X * S := by nlinarith
  -- combine
  have hnr : |r.im| ≤ ‖r + 2‖ := by
    have : (r + 2).im = r.im := by simp
    rw [← this]; exact Complex.abs_im_le_norm _
  rw [hθ]
  have hd : 0 < 1 + |r.im| := by positivity
  rw [le_div_iff₀ hd]
  rcases le_or_gt |r.im| 1 with h1 | h1
  · calc _ ≤ h * X * S * (1 + |r.im|) := by
          apply mul_le_mul hT' le_rfl hd.le hpos
      _ ≤ h * X * S * 2 := by gcongr; linarith
      _ ≤ 14 * h * X * S := by nlinarith
  · have hpos1 : 0 < |r.im| := by linarith
    have h2 : ‖∫ x in X..2 * X, (x : ℂ) ^ (r + 1) * (ww h σ x * ww h τ x)‖ ≤
        7 * h * X * S / |r.im| :=
      hI'.trans (div_le_div_of_nonneg_left (by positivity) hpos1 hnr)
    rw [le_div_iff₀ hpos1] at h2
    nlinarith

end

end E4RH
