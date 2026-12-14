import DyadicGRH.SignedAdditiveInterface

/-!
# Van der Corput first- and second-derivative tests, and the zero integrals

* `first_deriv_test`: for `g ≥ 0` antitone and `φ''` of constant sign with `|φ'| ≥ λ`,
  `‖∫_a^b g e^{iφ}‖ ≤ 5 g(a)/λ`.
* `second_deriv_test`: if `μ|t − s| ≤ |φ'(t) − φ'(s)|`, `‖∫_a^b g e^{iφ}‖ ≤ 12 g(a)/√μ`.
* `zeroIntegral_bound`: `J = ∫_2^Y t^{iγ−1/2} e(tβ) dt` satisfies
  `‖J‖ ≤ C√Y/√(1+|γ|)`, and `‖J‖ ≤ C√Y/(1+|γ|)` when `4π|β|Y ≤ |γ|` (dyadic blocks).
-/

namespace DyadicGRH

open Complex Set MeasureTheory

noncomputable section

/-- the oscillatory integrand `g(t) e^{iφ(t)}` -/
def osc (g φ : ℝ → ℝ) (t : ℝ) : ℂ := (g t : ℂ) * Complex.exp ((φ t : ℂ) * I)

lemma norm_osc (g φ : ℝ → ℝ) (t : ℝ) : ‖osc g φ t‖ = |g t| := by
  unfold osc; rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

lemma continuousOn_osc {a b : ℝ} {g φ : ℝ → ℝ} (hg : ContinuousOn g (Icc a b))
    (hφ : ContinuousOn φ (Icc a b)) : ContinuousOn (osc g φ) (Icc a b) := by
  unfold osc
  exact (Complex.continuous_ofReal.comp_continuousOn hg).mul
    ((Complex.continuous_ofReal.comp_continuousOn hφ).mul continuousOn_const).cexp

/-- **First-derivative test.** -/
theorem first_deriv_test {a b lam : ℝ} (hab : a ≤ b) {φ φ1 φ2 g g1 : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ1 t) t)
    (hφ1 : ∀ t ∈ Icc a b, HasDerivAt φ1 (φ2 t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g1 t) t)
    (hφ2c : ContinuousOn φ2 (Icc a b)) (hg1c : ContinuousOn g1 (Icc a b))
    (hg1 : ∀ t ∈ Icc a b, g1 t ≤ 0) (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hsign : (∀ t ∈ Icc a b, 0 ≤ φ2 t) ∨ (∀ t ∈ Icc a b, φ2 t ≤ 0))
    (hlam : 0 < lam) (hφ1l : ∀ t ∈ Icc a b, lam ≤ |φ1 t|) :
    ‖∫ t in a..b, osc g φ t‖ ≤ 5 * g a / lam := by
  have hu : uIcc a b = Icc a b := uIcc_of_le hab
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hφ1c : ContinuousOn φ1 (Icc a b) := fun t ht => (hφ1 t ht).continuousAt.continuousWithinAt
  have hne : ∀ t ∈ Icc a b, φ1 t ≠ 0 := fun t ht h => by
    have := hφ1l t ht; rw [h, abs_zero] at this; linarith
  have hneC : ∀ t ∈ Icc a b, (φ1 t : ℂ) * I ≠ 0 := fun t ht =>
    mul_ne_zero (by exact_mod_cast hne t ht) I_ne_zero
  -- antitone `g`
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hgc
    · intro t ht
      exact (hg t (interior_subset ht)).hasDerivWithinAt
    · intro t ht; exact hg1 t (interior_subset ht)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hgle : ∀ t ∈ Icc a b, g t ≤ g a := fun t ht => hanti ha ht ht.1
  set u : ℝ → ℂ := fun t => (g t : ℂ) / ((φ1 t : ℂ) * I)
  set u' : ℝ → ℂ := fun t => ((g1 t : ℂ) * ((φ1 t : ℂ) * I) - (g t : ℂ) * ((φ2 t : ℂ) * I)) /
    ((φ1 t : ℂ) * I) ^ 2
  set v : ℝ → ℂ := fun t => Complex.exp ((φ t : ℂ) * I)
  set v' : ℝ → ℂ := fun t => Complex.exp ((φ t : ℂ) * I) * ((φ1 t : ℂ) * I)
  have hud : ∀ t ∈ uIcc a b, HasDerivAt u (u' t) t := by
    intro t ht; rw [hu] at ht
    exact ((hg t ht).ofReal_comp).div (((hφ1 t ht).ofReal_comp).mul_const I) (hneC t ht)
  have hvd : ∀ t ∈ uIcc a b, HasDerivAt v (v' t) t := by
    intro t ht; rw [hu] at ht
    exact (((hφ t ht).ofReal_comp).mul_const I).cexp
  have hu'c : ContinuousOn u' (Icc a b) := by
    apply ContinuousOn.div
    · exact ((Complex.continuous_ofReal.comp_continuousOn hg1c).mul
        ((Complex.continuous_ofReal.comp_continuousOn hφ1c).mul continuousOn_const)).sub
        ((Complex.continuous_ofReal.comp_continuousOn hgc).mul
        ((Complex.continuous_ofReal.comp_continuousOn hφ2c).mul continuousOn_const))
    · exact ((Complex.continuous_ofReal.comp_continuousOn hφ1c).mul continuousOn_const).pow 2
    · intro t ht; exact pow_ne_zero 2 (hneC t ht)
  have hv'c : ContinuousOn v' (Icc a b) :=
    ((Complex.continuous_ofReal.comp_continuousOn hφc).mul continuousOn_const).cexp.mul
      ((Complex.continuous_ofReal.comp_continuousOn hφ1c).mul continuousOn_const)
  have hu'i : IntervalIntegrable u' volume a b := by rw [← hu] at hu'c; exact hu'c.intervalIntegrable
  have hv'i : IntervalIntegrable v' volume a b := by rw [← hu] at hv'c; exact hv'c.intervalIntegrable
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hud hvd hu'i hv'i
  have heq : ∫ t in a..b, osc g φ t = ∫ t in a..b, u t * v' t := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [hu] at ht
    simp only [osc, u, v']
    have h1 : (φ1 t : ℂ) ≠ 0 := by exact_mod_cast hne t ht
    field_simp [hneC t ht, h1]
  rw [heq, hparts]
  -- the boundary terms
  have hbd : ∀ t ∈ Icc a b, ‖u t * v t‖ ≤ g a / lam := by
    intro t ht
    simp only [u, v]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 t ht)]
    calc g t / |φ1 t| ≤ g a / |φ1 t| := div_le_div_of_nonneg_right (hgle t ht) (abs_nonneg _)
      _ ≤ g a / lam := div_le_div_of_nonneg_left ((hg0 a ha)) hlam (hφ1l t ht)
  -- the integral term
  have hpt : ∀ t ∈ Icc a b, ‖u' t * v t‖ ≤ (-g1 t) / lam + g a * (|φ2 t| / φ1 t ^ 2) := by
    intro t ht
    simp only [u', v]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, norm_pow, norm_mul, Complex.norm_I,
      mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hφ1t := hφ1l t ht
    have hpos : 0 < |φ1 t| := lt_of_lt_of_le hlam hφ1t
    have hnum : ‖(g1 t : ℂ) * ((φ1 t : ℂ) * I) - (g t : ℂ) * ((φ2 t : ℂ) * I)‖ ≤
        (-g1 t) * |φ1 t| + g t * |φ2 t| := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, mul_one, Complex.norm_real,
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (hg1 t ht), abs_of_nonneg (hg0 t ht)]
    rw [div_le_iff₀ (pow_pos hpos 2)]
    refine hnum.trans ?_
    have hsq : |φ1 t| ^ 2 = φ1 t ^ 2 := sq_abs _
    have h1 : (-g1 t) * |φ1 t| ≤ (-g1 t) / lam * |φ1 t| ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlam, sq]
      have := mul_le_mul_of_nonneg_left hφ1t (mul_nonneg (neg_nonneg.2 (hg1 t ht)) (abs_nonneg (φ1 t)))
      linarith
    have h2 : g t * |φ2 t| ≤ g a * (|φ2 t| / φ1 t ^ 2) * |φ1 t| ^ 2 := by
      rw [hsq, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 (hne t ht))]
      exact mul_le_mul_of_nonneg_right (hgle t ht) (abs_nonneg _)
    nlinarith
  have hbi : IntervalIntegrable (fun t => (-g1 t) / lam + g a * (|φ2 t| / φ1 t ^ 2)) volume a b := by
    apply ContinuousOn.intervalIntegrable
    rw [hu]
    exact (hg1c.neg.div_const _).add (continuousOn_const.mul (hφ2c.abs.div (hφ1c.pow 2)
      (fun t ht => pow_ne_zero 2 (hne t ht))))
  have hint1 : ∫ t in a..b, (-g1 t) = g a - g b := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -g t) (f' := fun t => -g1 t)
      (fun t ht => by rw [hu] at ht; exact (hg t ht).neg)
      (by rw [← hu] at hg1c; exact hg1c.neg.intervalIntegrable)
    rw [this]; ring
  have hint2 : ∫ t in a..b, |φ2 t| / φ1 t ^ 2 ≤ 2 / lam := by
    have hF : ∀ t ∈ uIcc a b, HasDerivAt (fun t => -(φ1 t)⁻¹) (φ2 t / φ1 t ^ 2) t := by
      intro t ht; rw [hu] at ht
      have := ((hφ1 t ht).inv (hne t ht)).neg
      convert this using 1; ring
    have hFi : IntervalIntegrable (fun t => φ2 t / φ1 t ^ 2) volume a b := by
      apply ContinuousOn.intervalIntegrable; rw [hu]
      exact hφ2c.div (hφ1c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht))
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hF hFi
    have hia : |(φ1 a)⁻¹| ≤ 1 / lam := by
      rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le hlam (hφ1l a ha)
    have hib : |(φ1 b)⁻¹| ≤ 1 / lam := by
      rw [abs_inv, ← one_div]; exact one_div_le_one_div_of_le hlam (hφ1l b hb)
    rcases hsign with hs | hs
    · have e : ∫ t in a..b, |φ2 t| / φ1 t ^ 2 = ∫ t in a..b, φ2 t / φ1 t ^ 2 := by
        apply intervalIntegral.integral_congr; intro t ht; rw [hu] at ht
        show |φ2 t| / φ1 t ^ 2 = φ2 t / φ1 t ^ 2
        rw [abs_of_nonneg (hs t ht)]
      rw [e, hFTC]
      beta_reduce
      have h3 : (φ1 a)⁻¹ ≤ 1 / lam := (le_abs_self _).trans hia
      have h4 : -(φ1 b)⁻¹ ≤ 1 / lam := (neg_le_abs _).trans hib
      have e2 : 2 / lam = 1 / lam + 1 / lam := by ring
      linarith
    · have e : ∫ t in a..b, |φ2 t| / φ1 t ^ 2 = -∫ t in a..b, φ2 t / φ1 t ^ 2 := by
        rw [← intervalIntegral.integral_neg]
        apply intervalIntegral.integral_congr; intro t ht; rw [hu] at ht
        show |φ2 t| / φ1 t ^ 2 = -(φ2 t / φ1 t ^ 2)
        rw [abs_of_nonpos (hs t ht), neg_div]
      rw [e, hFTC]
      beta_reduce
      have h3 : -(φ1 a)⁻¹ ≤ 1 / lam := (neg_le_abs _).trans hia
      have h4 : (φ1 b)⁻¹ ≤ 1 / lam := (le_abs_self _).trans hib
      have e2 : 2 / lam = 1 / lam + 1 / lam := by ring
      linarith
  have hI : ‖∫ t in a..b, u' t * v t‖ ≤ 3 * g a / lam := by
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    refine (intervalIntegral.integral_mono_on hab ?_ hbi hpt).trans ?_
    · apply ContinuousOn.intervalIntegrable; rw [hu]
      exact (hu'c.mul ((Complex.continuous_ofReal.comp_continuousOn hφc).mul continuousOn_const).cexp).norm
    rw [intervalIntegral.integral_add ?_ ?_, intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
      hint1]
    · have hga := hg0 a ha
      have hgb := hg0 b hb
      have := mul_le_mul_of_nonneg_left hint2 hga
      have e1 : (g a - g b) / lam ≤ g a / lam := div_le_div_of_nonneg_right (by linarith) hlam.le
      have e2 : g a * (2 / lam) = 2 * g a / lam := by ring
      have e3 : 3 * g a / lam = g a / lam + 2 * g a / lam := by ring
      linarith
    · apply ContinuousOn.intervalIntegrable; rw [hu]; exact hg1c.neg.div_const _
    · apply ContinuousOn.intervalIntegrable; rw [hu]
      exact continuousOn_const.mul (hφ2c.abs.div (hφ1c.pow 2) (fun t ht => pow_ne_zero 2 (hne t ht)))
  calc ‖u b * v b - u a * v a - ∫ t in a..b, u' t * v t‖
      ≤ ‖u b * v b‖ + ‖u a * v a‖ + ‖∫ t in a..b, u' t * v t‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_sub_le _ _
    _ ≤ g a / lam + g a / lam + 3 * g a / lam := by
        gcongr
        · exact hbd b hb
        · exact hbd a ha
    _ = 5 * g a / lam := by ring

lemma abs_sub_le_of_same_sign {x y : ℝ} (hxy : 0 ≤ x * y) (hyx : |y| ≤ |x|) : |x - y| ≤ |x| := by
  have e1 : x * y = |x| * |y| := by rw [← abs_mul, abs_of_nonneg hxy]
  have e2 : |y| * |y| = y ^ 2 := by rw [← sq, sq_abs]
  have h3 : y ^ 2 ≤ x * y := by
    rw [e1, ← e2]; exact mul_le_mul_of_nonneg_right hyx (abs_nonneg y)
  apply sq_le_sq.1
  nlinarith [sq_nonneg y]

/-- **Second-derivative test.** -/
theorem second_deriv_test {a b μ : ℝ} (hab : a ≤ b) {φ φ1 φ2 g g1 : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc a b, HasDerivAt φ (φ1 t) t)
    (hφ1 : ∀ t ∈ Icc a b, HasDerivAt φ1 (φ2 t) t)
    (hg : ∀ t ∈ Icc a b, HasDerivAt g (g1 t) t)
    (hφ2c : ContinuousOn φ2 (Icc a b)) (hg1c : ContinuousOn g1 (Icc a b))
    (hg1 : ∀ t ∈ Icc a b, g1 t ≤ 0) (hg0 : ∀ t ∈ Icc a b, 0 ≤ g t)
    (hsign : (∀ t ∈ Icc a b, 0 ≤ φ2 t) ∨ (∀ t ∈ Icc a b, φ2 t ≤ 0))
    (hμ : 0 < μ) (hsep : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, μ * |t - s| ≤ |φ1 t - φ1 s|) :
    ‖∫ t in a..b, osc g φ t‖ ≤ 12 * g a / Real.sqrt μ := by
  have hgc : ContinuousOn g (Icc a b) := fun t ht => (hg t ht).continuousAt.continuousWithinAt
  have hφc : ContinuousOn φ (Icc a b) := fun t ht => (hφ t ht).continuousAt.continuousWithinAt
  have hφ1c : ContinuousOn φ1 (Icc a b) := fun t ht => (hφ1 t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Icc a b) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hgc
    · intro t ht; exact (hg t (interior_subset ht)).hasDerivWithinAt
    · intro t ht; exact hg1 t (interior_subset ht)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hgle : ∀ t ∈ Icc a b, g t ≤ g a := fun t ht => hanti ha ht ht.1
  have hsμ : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hab) hφ1c.abs
  have hkey : ∀ t ∈ Icc a b, μ * |t - m| ≤ |φ1 t| := by
    intro t ht
    have h1 := hsep m hm t ht
    have hmt : |φ1 m| ≤ |φ1 t| := hmin ht
    refine h1.trans ?_
    by_cases hprod : φ1 t * φ1 m < 0
    · exfalso
      have hsub : uIcc m t ⊆ Icc a b := uIcc_subset_Icc hm ht
      have h0 : (0 : ℝ) ∈ uIcc (φ1 m) (φ1 t) := by
        rw [mem_uIcc]
        rcases mul_neg_iff.1 hprod with ⟨h2, h3⟩ | ⟨h2, h3⟩
        · exact Or.inl ⟨h3.le, h2.le⟩
        · exact Or.inr ⟨h2.le, h3.le⟩
      obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc (hφ1c.mono hsub) h0
      have hcm : |φ1 m| ≤ |φ1 c| := hmin (hsub hc)
      rw [hc0, abs_zero] at hcm
      have hm0 : φ1 m = 0 := abs_nonpos_iff.1 hcm
      rw [hm0, mul_zero] at hprod
      exact lt_irrefl 0 hprod
    · push_neg at hprod
      exact abs_sub_le_of_same_sign hprod hmt
  set δ := 1 / Real.sqrt μ with hδ
  have hδ0 : 0 < δ := by positivity
  have hμδ : μ * δ = Real.sqrt μ := by
    rw [hδ, mul_one_div, div_eq_iff hsμ.ne', Real.mul_self_sqrt hμ.le]
  set p := max a (min b (m - δ)) with hp
  set r := max a (min b (m + δ)) with hr
  have hap : a ≤ p := le_max_left _ _
  have hpb : p ≤ b := max_le hab (min_le_left _ _)
  have hpr : p ≤ r := max_le_max le_rfl (min_le_min le_rfl (by linarith))
  have hrb : r ≤ b := max_le hab (min_le_left _ _)
  have hrp : r - p ≤ 2 * δ := by
    have h1 : min b (m + δ) ≤ min b (m - δ) + 2 * δ := by
      rcases le_total b (m - δ) with h | h
      · rw [min_eq_left h]; exact (min_le_left _ _).trans (by linarith)
      · rw [min_eq_right h]; exact (min_le_right _ _).trans (by linarith)
    have h2 : r ≤ p + 2 * δ := max_le (by linarith [le_max_left a (min b (m - δ))])
      (h1.trans (by linarith [le_max_right a (min b (m - δ))]))
    linarith
  have hoscc : ContinuousOn (osc g φ) (Icc a b) := continuousOn_osc hgc hφc
  have hint : ∀ c d, a ≤ c → c ≤ d → d ≤ b → IntervalIntegrable (osc g φ) volume c d := by
    intro c d hc hcd hd
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hcd]
    exact hoscc.mono (Icc_subset_Icc hc hd)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a p le_rfl hap hpb)
    (hint p b hap hpb le_rfl), ← intervalIntegral.integral_add_adjacent_intervals
    (hint p r hap hpr hrb) (hint r b (hap.trans hpr) hrb le_rfl)]
  have hsubIcc : ∀ c d, a ≤ c → d ≤ b → Icc c d ⊆ Icc a b := fun c d hc hd => Icc_subset_Icc hc hd
  -- left piece
  have hL : ‖∫ t in a..p, osc g φ t‖ ≤ 5 * g a / Real.sqrt μ := by
    rcases eq_or_lt_of_le hap with he | hlt
    · rw [← he, intervalIntegral.integral_same, norm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) (hg0 a ha)) hsμ.le
    · have hpm : p ≤ m - δ := by
        rcases le_total a (min b (m - δ)) with h | h
        · rw [hp, max_eq_right h]; exact min_le_right _ _
        · rw [hp, max_eq_left h] at hlt; exact absurd hlt (lt_irrefl a)
      have S := hsubIcc a p le_rfl hpb
      refine first_deriv_test hap (fun t ht => hφ t (S ht)) (fun t ht => hφ1 t (S ht))
        (fun t ht => hg t (S ht)) (hφ2c.mono S) (hg1c.mono S) (fun t ht => hg1 t (S ht))
        (fun t ht => hg0 t (S ht)) ?_ hsμ ?_
      · rcases hsign with h | h
        · exact Or.inl fun t ht => h t (S ht)
        · exact Or.inr fun t ht => h t (S ht)
      · intro t ht
        have h1 := hkey t (S ht)
        have h2 : δ ≤ |t - m| := by
          rw [abs_sub_comm]; rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]
        rw [← hμδ]; exact (mul_le_mul_of_nonneg_left h2 hμ.le).trans h1
  -- middle piece
  have hM : ‖∫ t in p..r, osc g φ t‖ ≤ 2 * g a / Real.sqrt μ := by
    have hb : ∀ t ∈ Set.uIoc p r, ‖osc g φ t‖ ≤ g a := by
      intro t ht
      rw [uIoc_of_le hpr] at ht
      have htI : t ∈ Icc a b := ⟨hap.trans ht.1.le, ht.2.trans hrb⟩
      rw [norm_osc, abs_of_nonneg (hg0 t htI)]; exact hgle t htI
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans ?_
    rw [abs_of_nonneg (by linarith)]
    calc g a * (r - p) ≤ g a * (2 * δ) := mul_le_mul_of_nonneg_left hrp (hg0 a ha)
      _ = 2 * g a / Real.sqrt μ := by rw [hδ]; ring
  -- right piece
  have hR : ‖∫ t in r..b, osc g φ t‖ ≤ 5 * g a / Real.sqrt μ := by
    rcases eq_or_lt_of_le hrb with he | hlt
    · rw [he, intervalIntegral.integral_same, norm_zero]
      exact div_nonneg (mul_nonneg (by norm_num) (hg0 a ha)) hsμ.le
    · have hmr : m + δ ≤ r := by
        have h1 : min b (m + δ) ≤ r := le_max_right _ _
        have h2 : min b (m + δ) < b := lt_of_le_of_lt h1 hlt
        have h3 : min b (m + δ) = m + δ := by
          rcases min_choice b (m + δ) with h | h
          · rw [h] at h2; exact absurd h2 (lt_irrefl b)
          · exact h
        rw [← h3]; exact h1
      have har : a ≤ r := hap.trans hpr
      have S := hsubIcc r b har le_rfl
      have hfd := first_deriv_test hrb (fun t ht => hφ t (S ht)) (fun t ht => hφ1 t (S ht))
        (fun t ht => hg t (S ht)) (hφ2c.mono S) (hg1c.mono S) (fun t ht => hg1 t (S ht))
        (fun t ht => hg0 t (S ht)) (by
          rcases hsign with h | h
          · exact Or.inl fun t ht => h t (S ht)
          · exact Or.inr fun t ht => h t (S ht)) hsμ (by
          intro t ht
          have h1 := hkey t (S ht)
          have h2 : δ ≤ |t - m| := by rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.1]
          rw [← hμδ]; exact (mul_le_mul_of_nonneg_left h2 hμ.le).trans h1)
      refine hfd.trans ?_
      have hgr : g r ≤ g a := hgle r ⟨har, hrb⟩
      exact div_le_div_of_nonneg_right (by linarith) hsμ.le
  calc ‖(∫ t in a..p, osc g φ t) + ((∫ t in p..r, osc g φ t) + ∫ t in r..b, osc g φ t)‖
      ≤ ‖∫ t in a..p, osc g φ t‖ + (‖∫ t in p..r, osc g φ t‖ + ‖∫ t in r..b, osc g φ t‖) :=
        (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ 5 * g a / Real.sqrt μ + (2 * g a / Real.sqrt μ + 5 * g a / Real.sqrt μ) := by gcongr
    _ = 12 * g a / Real.sqrt μ := by ring

/-! ### The zero integrals -/

/-- amplitude `t^{-1/2}` -/
def gpow (t : ℝ) : ℝ := t ^ (-1 / 2 : ℝ)
/-- its derivative -/
def gpow1 (t : ℝ) : ℝ := (-1 / 2) * t ^ (-1 / 2 - 1 : ℝ)
/-- phase `γ log t + 2πβt` -/
def ph (γ β t : ℝ) : ℝ := γ * Real.log t + 2 * Real.pi * β * t
/-- `φ'` -/
def ph1 (γ β t : ℝ) : ℝ := γ * t⁻¹ + 2 * Real.pi * β
/-- `φ''` -/
def ph2 (γ t : ℝ) : ℝ := γ * (-(t ^ 2)⁻¹)

lemma gpow_hasDerivAt {t : ℝ} (ht : 0 < t) : HasDerivAt gpow (gpow1 t) t :=
  Real.hasDerivAt_rpow_const (Or.inl ht.ne')

lemma ph_hasDerivAt (γ β : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (ph γ β) (ph1 γ β t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').const_mul γ).add ((hasDerivAt_id t).const_mul (2 * Real.pi * β))
  convert h using 1
  · funext x; simp [ph]
  · simp [ph1]

lemma ph1_hasDerivAt (γ β : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (ph1 γ β) (ph2 γ t) t := by
  have h := ((hasDerivAt_inv ht.ne').const_mul γ).add_const (2 * Real.pi * β)
  convert h using 1 <;> first | rfl | (funext x; rfl)

lemma gpow_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ gpow t := Real.rpow_nonneg ht.le _

lemma gpow1_nonpos {t : ℝ} (ht : 0 < t) : gpow1 t ≤ 0 := by
  unfold gpow1; have := Real.rpow_nonneg ht.le (-1 / 2 - 1 : ℝ); nlinarith

lemma gpow_mul_self {U : ℝ} (hU : 0 < U) : gpow U * U = Real.sqrt U := by
  unfold gpow
  rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg hU.le]
  have hp : 0 < U ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hU _
  have h : U = U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hU]; norm_num
  rw [inv_mul_eq_div, div_eq_iff hp.ne']
  exact h

lemma gpow_anti {U t : ℝ} (hU : 0 < U) (ht : U ≤ t) : gpow t ≤ gpow U :=
  Real.rpow_le_rpow_of_nonpos hU ht (by norm_num)

lemma integrand_eq (β γ : ℝ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ ((γ : ℂ) * I - 1 / 2) * signedPhase (t * β) = osc gpow (ph γ β) t := by
  unfold osc gpow ph signedPhase
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ht.ne'), ← Complex.ofReal_log ht.le,
    Real.rpow_def_of_pos ht, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- the three bounds on one block `[U, b]`, `b ≤ 2U` -/
theorem block_bounds (β γ : ℝ) {U b : ℝ} (hU : 0 < U) (hUb : U ≤ b) (hb : b ≤ 2 * U) :
    ‖∫ t in U..b, osc gpow (ph γ β) t‖ ≤ Real.sqrt U ∧
    (γ ≠ 0 → ‖∫ t in U..b, osc gpow (ph γ β) t‖ ≤ 24 * Real.sqrt U / Real.sqrt |γ|) ∧
    (γ ≠ 0 → 4 * Real.pi * |β| * b ≤ |γ| → ‖∫ t in U..b, osc gpow (ph γ β) t‖ ≤ 20 * Real.sqrt U / |γ|) := by
  have hpos : ∀ t ∈ Icc U b, 0 < t := fun t ht => lt_of_lt_of_le hU ht.1
  have hb0 : 0 < b := lt_of_lt_of_le hU hUb
  have hφ : ∀ t ∈ Icc U b, HasDerivAt (ph γ β) (ph1 γ β t) t := fun t ht => ph_hasDerivAt γ β (hpos t ht)
  have hφ1 : ∀ t ∈ Icc U b, HasDerivAt (ph1 γ β) (ph2 γ t) t := fun t ht => ph1_hasDerivAt γ β (hpos t ht)
  have hg : ∀ t ∈ Icc U b, HasDerivAt gpow (gpow1 t) t := fun t ht => gpow_hasDerivAt (hpos t ht)
  have hφ2c : ContinuousOn (ph2 γ) (Icc U b) := by
    unfold ph2
    exact continuousOn_const.mul ((continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero 2 (hpos t ht).ne')).neg
  have hg1c : ContinuousOn gpow1 (Icc U b) := by
    unfold gpow1
    exact continuousOn_const.mul (continuousOn_id.rpow_const (fun t ht => Or.inl (hpos t ht).ne'))
  have hg1 : ∀ t ∈ Icc U b, gpow1 t ≤ 0 := fun t ht => gpow1_nonpos (hpos t ht)
  have hg0 : ∀ t ∈ Icc U b, 0 ≤ gpow t := fun t ht => gpow_nonneg (hpos t ht)
  have hsign : (∀ t ∈ Icc U b, 0 ≤ ph2 γ t) ∨ (∀ t ∈ Icc U b, ph2 γ t ≤ 0) := by
    rcases le_total 0 γ with h | h
    · right; intro t ht; unfold ph2
      have : 0 ≤ (t ^ 2)⁻¹ := by positivity
      nlinarith
    · left; intro t ht; unfold ph2
      have : 0 ≤ (t ^ 2)⁻¹ := by positivity
      nlinarith
  have hgU : gpow U * U = Real.sqrt U := gpow_mul_self hU
  have hgU0 : 0 ≤ gpow U := gpow_nonneg hU
  refine ⟨?_, ?_, ?_⟩
  · have hbd : ∀ t ∈ Set.uIoc U b, ‖osc gpow (ph γ β) t‖ ≤ gpow U := by
      intro t ht
      rw [Set.uIoc_of_le hUb] at ht
      rw [norm_osc, abs_of_nonneg (gpow_nonneg (lt_of_lt_of_le hU ht.1.le))]
      exact gpow_anti hU ht.1.le
    refine (intervalIntegral.norm_integral_le_of_norm_le_const hbd).trans ?_
    rw [abs_of_nonneg (by linarith), ← hgU]
    exact mul_le_mul_of_nonneg_left (by linarith) hgU0
  · intro hγ
    have hγ0 : 0 < |γ| := abs_pos.2 hγ
    have hμ : 0 < |γ| / b ^ 2 := by positivity
    have hsep : ∀ s ∈ Icc U b, ∀ t ∈ Icc U b, |γ| / b ^ 2 * |t - s| ≤ |ph1 γ β t - ph1 γ β s| := by
      intro s hs t ht
      have hs0 := hpos s hs
      have ht0 := hpos t ht
      have e : ph1 γ β t - ph1 γ β s = γ * (s - t) / (t * s) := by
        unfold ph1; field_simp; ring
      rw [e, abs_div, abs_mul, abs_of_pos (mul_pos ht0 hs0), abs_sub_comm s t]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (mul_pos ht0 hs0)]
      have hts : t * s ≤ b ^ 2 := by
        have := mul_le_mul ht.2 hs.2 hs0.le hb0.le; nlinarith
      have := mul_le_mul_of_nonneg_left hts (mul_nonneg hγ0.le (abs_nonneg (t - s)))
      nlinarith
    have h := second_deriv_test hUb hφ hφ1 hg hφ2c hg1c hg1 hg0 hsign hμ hsep
    refine h.trans ?_
    have hs : Real.sqrt (|γ| / b ^ 2) = Real.sqrt |γ| / b := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq hb0.le]
    rw [hs]
    have hsg : 0 < Real.sqrt |γ| := Real.sqrt_pos.2 hγ0
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hsg]
    calc 12 * gpow U * b ≤ 12 * gpow U * (2 * U) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 24 * (gpow U * U) := by ring
      _ = 24 * Real.sqrt U := by rw [hgU]
  · intro hγ hβ
    have hγ0 : 0 < |γ| := abs_pos.2 hγ
    have hlam : 0 < |γ| / (4 * U) := by positivity
    have hl : ∀ t ∈ Icc U b, |γ| / (4 * U) ≤ |ph1 γ β t| := by
      intro t ht
      have ht0 := hpos t ht
      have h1 : |γ * t⁻¹| = |γ| / t := by rw [abs_mul, abs_inv, abs_of_pos ht0, div_eq_mul_inv]
      have h2 : |2 * Real.pi * β| = 2 * Real.pi * |β| := by
        rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2 * Real.pi)]
      have h3 : |γ| / t - 2 * Real.pi * |β| ≤ |ph1 γ β t| := by
        unfold ph1
        have := abs_sub_abs_le_abs_sub (γ * t⁻¹) (-(2 * Real.pi * β))
        rw [abs_neg, h1, h2, sub_neg_eq_add] at this; exact this
      have h4 : 2 * Real.pi * |β| ≤ |γ| / (2 * t) := by
        rw [le_div_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left ht.2 (by positivity : (0:ℝ) ≤ 4 * Real.pi * |β|)
        nlinarith
      have h5 : |γ| / (4 * U) ≤ |γ| / t - |γ| / (2 * t) := by
        have e : |γ| / t - |γ| / (2 * t) = |γ| / (2 * t) := by field_simp; ring
        rw [e]
        apply div_le_div_of_nonneg_left hγ0.le (by positivity); linarith [ht.2]
      linarith
    have h := first_deriv_test hUb hφ hφ1 hg hφ2c hg1c hg1 hg0 hsign hlam hl
    refine h.trans (le_of_eq ?_)
    rw [div_div_eq_mul_div]
    field_simp
    rw [← hgU]; ring

lemma sqrt_two_pow_succ (K : ℕ) : Real.sqrt (2 ^ (K + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ K) := by
  rw [pow_succ, mul_comm, Real.sqrt_mul (by norm_num)]

lemma sum_sqrt_two_pow (K : ℕ) : ∑ j ∈ Finset.range K, Real.sqrt (2 ^ (j + 1)) ≤ 4 * Real.sqrt (2 ^ K) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, sqrt_two_pow_succ K]
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h2' : 7 / 5 ≤ Real.sqrt 2 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    have h0 : 0 ≤ Real.sqrt (2 ^ K) := Real.sqrt_nonneg _
    nlinarith

/-- `∫_2^Y t^{iγ − 1/2} e(tβ) dt` -/
def zeroIntegral (Y β γ : ℝ) : ℂ :=
  ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ ((γ : ℂ) * Complex.I - 1 / 2) * signedPhase (t * β)

lemma block_combined (β γ : ℝ) {U b : ℝ} (hU : 0 < U) (hUb : U ≤ b) (hb : b ≤ 2 * U) :
    ‖∫ t in U..b, osc gpow (ph γ β) t‖ ≤ 35 * Real.sqrt U / Real.sqrt (1 + |γ|) ∧
    (4 * Real.pi * |β| * b ≤ |γ| → ‖∫ t in U..b, osc gpow (ph γ β) t‖ ≤ 40 * Real.sqrt U / (1 + |γ|)) := by
  obtain ⟨h0, h1, h2⟩ := block_bounds β γ hU hUb hb
  have hsU : 0 ≤ Real.sqrt U := Real.sqrt_nonneg U
  have hs1 : 0 < Real.sqrt (1 + |γ|) := Real.sqrt_pos.2 (by positivity)
  constructor
  · rcases le_or_gt |γ| 1 with hg | hg
    · refine h0.trans ?_
      rw [le_div_iff₀ hs1]
      have : Real.sqrt (1 + |γ|) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
      nlinarith
    · have hγ : γ ≠ 0 := fun h => by rw [h, abs_zero] at hg; linarith
      refine (h1 hγ).trans ?_
      have hsg : 0 < Real.sqrt |γ| := Real.sqrt_pos.2 (by linarith)
      rw [div_le_div_iff₀ hsg hs1]
      have : Real.sqrt (1 + |γ|) ≤ Real.sqrt 2 * Real.sqrt |γ| := by
        rw [← Real.sqrt_mul (by norm_num)]; exact Real.sqrt_le_sqrt (by linarith)
      have h2' : Real.sqrt 2 ≤ 1415 / 1000 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      calc 24 * Real.sqrt U * Real.sqrt (1 + |γ|) ≤ 24 * Real.sqrt U * (Real.sqrt 2 * Real.sqrt |γ|) :=
            mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ 24 * Real.sqrt U * (1415 / 1000 * Real.sqrt |γ|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2' hsg.le) (by positivity)
        _ ≤ 35 * Real.sqrt U * Real.sqrt |γ| := by nlinarith [mul_nonneg hsU hsg.le]
  · intro hβ
    rcases le_or_gt |γ| 1 with hg | hg
    · refine h0.trans ?_
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    · have hγ : γ ≠ 0 := fun h => by rw [h, abs_zero] at hg; linarith
      refine (h2 hγ hβ).trans ?_
      rw [div_le_div_iff₀ (by linarith) (by positivity)]
      nlinarith

/-- **Zero integrals**, explicit constant. -/
theorem zeroIntegral_bound_explicit (Y β γ : ℝ) (hY : 2 ≤ Y) :
    ‖zeroIntegral Y β γ‖ ≤ 160 * Real.sqrt Y / Real.sqrt (1 + |γ|) ∧
    (4 * Real.pi * |β| * Y ≤ |γ| → ‖zeroIntegral Y β γ‖ ≤ 160 * Real.sqrt Y / (1 + |γ|)) := by
  have hconv : zeroIntegral Y β γ = ∫ t in (2 : ℝ)..Y, osc gpow (ph γ β) t := by
    unfold zeroIntegral
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hY] at ht
    exact integrand_eq β γ (by linarith [ht.1])
  set K := Nat.log 2 ⌊Y⌋₊ with hK
  set u : ℕ → ℝ := fun j => min Y (2 ^ (j + 1)) with hu
  have hfl : (2 : ℕ) ≤ ⌊Y⌋₊ := Nat.le_floor (by exact_mod_cast hY)
  have hpowK : ((2 : ℝ) ^ K) ≤ Y := by
    have h1 : 2 ^ K ≤ ⌊Y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le (by linarith))
  have hu0 : u 0 = 2 := by simp only [hu]; norm_num; exact hY
  have huK : u K = Y := by
    simp only [hu]
    apply min_eq_left
    have h1 : ⌊Y⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : (⌊Y⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [Nat.lt_floor_add_one Y]
  have hblock : ∀ j < K, u j = 2 ^ (j + 1) ∧ u j ≤ u (j + 1) ∧ u (j + 1) ≤ 2 * u j ∧ u (j + 1) ≤ Y := by
    intro j hj
    have hj1 : (2 : ℝ) ^ (j + 1) ≤ Y := by
      have : (2 : ℝ) ^ (j + 1) ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have e : u j = 2 ^ (j + 1) := by simp only [hu]; exact min_eq_right hj1
    refine ⟨e, ?_, ?_, min_le_left _ _⟩
    · rw [e]; simp only [hu]
      exact le_min hj1 (pow_le_pow_right₀ (by norm_num) (by omega))
    · rw [e]; simp only [hu]
      refine (min_le_right _ _).trans (le_of_eq ?_); ring
  have hcont : ContinuousOn (osc gpow (ph γ β)) (Icc 2 Y) := by
    apply continuousOn_osc
    · intro t ht; exact (gpow_hasDerivAt (by linarith [ht.1] : (0:ℝ) < t)).continuousAt.continuousWithinAt
    · intro t ht; exact (ph_hasDerivAt γ β (by linarith [ht.1] : (0:ℝ) < t)).continuousAt.continuousWithinAt
  have hint : ∀ j < K, IntervalIntegrable (osc gpow (ph γ β)) volume (u j) (u (j + 1)) := by
    intro j hj
    obtain ⟨e, h1, h2, h3⟩ := hblock j hj
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le h1]
    apply hcont.mono (Icc_subset_Icc _ h3)
    rw [e]
    calc (2 : ℝ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (j + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hsum := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hu0, huK] at hsum
  rw [hconv, ← hsum]
  have hsY : Real.sqrt (2 ^ K) ≤ Real.sqrt Y := Real.sqrt_le_sqrt hpowK
  have hgeo := sum_sqrt_two_pow K
  have hs1 : 0 < Real.sqrt (1 + |γ|) := Real.sqrt_pos.2 (by positivity)
  constructor
  · calc ‖∑ j ∈ Finset.range K, ∫ t in u j..u (j + 1), osc gpow (ph γ β) t‖
        ≤ ∑ j ∈ Finset.range K, ‖∫ t in u j..u (j + 1), osc gpow (ph γ β) t‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, 35 * Real.sqrt (2 ^ (j + 1)) / Real.sqrt (1 + |γ|) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨e, h1, h2, h3⟩ := hblock j (Finset.mem_range.1 hj)
          have := (block_combined β γ (by rw [e]; positivity) h1 h2).1
          rw [e] at this ⊢; exact this
      _ = 35 / Real.sqrt (1 + |γ|) * ∑ j ∈ Finset.range K, Real.sqrt (2 ^ (j + 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 35 / Real.sqrt (1 + |γ|) * (4 * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left (hgeo.trans (by linarith)) (by positivity)
      _ ≤ 160 * Real.sqrt Y / Real.sqrt (1 + |γ|) := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs1]
          nlinarith [Real.sqrt_nonneg Y]
  · intro hβ
    calc ‖∑ j ∈ Finset.range K, ∫ t in u j..u (j + 1), osc gpow (ph γ β) t‖
        ≤ ∑ j ∈ Finset.range K, ‖∫ t in u j..u (j + 1), osc gpow (ph γ β) t‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.range K, 40 * Real.sqrt (2 ^ (j + 1)) / (1 + |γ|) := by
          apply Finset.sum_le_sum
          intro j hj
          obtain ⟨e, h1, h2, h3⟩ := hblock j (Finset.mem_range.1 hj)
          have hb : 4 * Real.pi * |β| * u (j + 1) ≤ |γ| :=
            le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) hβ
          have := (block_combined β γ (by rw [e]; positivity) h1 h2).2 hb
          rw [e] at this ⊢; exact this
      _ = 40 / (1 + |γ|) * ∑ j ∈ Finset.range K, Real.sqrt (2 ^ (j + 1)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
      _ ≤ 40 / (1 + |γ|) * (4 * Real.sqrt Y) :=
          mul_le_mul_of_nonneg_left (hgeo.trans (by linarith)) (by positivity)
      _ = 160 * Real.sqrt Y / (1 + |γ|) := by ring

/-- **Zero integrals.** -/
theorem zeroIntegral_bound : ∃ C : ℝ, 0 < C ∧ ∀ Y β γ : ℝ, 2 ≤ Y →
    ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / Real.sqrt (1 + |γ|) ∧
    (4 * Real.pi * |β| * Y ≤ |γ| → ‖zeroIntegral Y β γ‖ ≤ C * Real.sqrt Y / (1 + |γ|)) :=
  ⟨160, by norm_num, zeroIntegral_bound_explicit⟩

end

end DyadicGRH
