import E4RH.ZeroSums
import PrimeNumberTheoremAnd.ResidueCalcOnRectangles
import Mathlib.NumberTheory.LSeries.Dirichlet

/-!
# The truncated Perron kernel

For `y > 0`, `c > 0`, `T > 0` let `I(y) = (1/2πi) ∫_{c-iT}^{c+iT} y^s/s ds`
(`perronI c T y`, PNT+'s `VIntegral'`). Then
* `y > 1`: `|I(y) - 1| ≤ y^c/(π T log y)`;
* `0 < y < 1`: `|I(y)| ≤ y^c/(π T |log y|)`;
* always: `|I(y)| ≤ y^c log(2T/c + 1)/π`.
-/

namespace E4RH

open Real Complex MeasureTheory intervalIntegral Set Filter Topology

noncomputable section

/-- the Perron kernel `y^s/s` -/
def pk (y : ℝ) (s : ℂ) : ℂ := (y : ℂ) ^ s / s

/-- `I(y) = (1/2πi) ∫_{c-iT}^{c+iT} y^s/s ds` -/
def perronI (c T y : ℝ) : ℂ := VIntegral' (pk y) c (-T) T

lemma norm_pk (y : ℝ) (hy : 0 < y) (s : ℂ) : ‖pk y s‖ = y ^ s.re / ‖s‖ := by
  rw [pk, norm_div, norm_cpow_eq_rpow_re_of_pos hy]

/-- `∫_a^b y^σ dσ = (y^b - y^a)/log y` -/
lemma integral_rpow_const (y a b : ℝ) (hy : 0 < y) (hy1 : y ≠ 1) :
    ∫ σ in a..b, y ^ σ = (y ^ b - y ^ a) / Real.log y := by
  have hl : Real.log y ≠ 0 := by
    intro h; rcases Real.log_eq_zero.1 h with h | h | h <;> [linarith; exact hy1 h; linarith]
  rw [integral_eq_sub_of_hasDerivAt (f := fun σ => y ^ σ / Real.log y)]
  · ring
  · intro x _
    have := (Real.hasStrictDerivAt_const_rpow hy x).hasDerivAt.div_const (Real.log y)
    convert this using 1; field_simp
  · apply ContinuousOn.intervalIntegrable
    exact (Real.continuous_const_rpow hy.ne').continuousOn

/-- horizontal sides: `‖∫_a^b y^{σ+iT}/(σ+iT) dσ‖ ≤ (1/|T|) ∫_a^b y^σ dσ` -/
lemma norm_HIntegral_pk_le (y a b T : ℝ) (hy : 0 < y) (hab : a ≤ b) (hT : T ≠ 0) :
    ‖HIntegral (pk y) a b T‖ ≤ (1 / |T|) * ∫ σ in a..b, y ^ σ := by
  unfold HIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le hab
  · refine Eventually.of_forall (fun σ _ => ?_)
    rw [norm_pk y hy]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    have h1 : |T| ≤ ‖(σ : ℂ) + T * I‖ := by
      have := Complex.abs_im_le_norm ((σ : ℂ) + T * I); simpa using this
    have hT0 : 0 < |T| := abs_pos.2 hT
    rw [div_le_iff₀ (hT0.trans_le h1)]
    calc y ^ σ = 1 / |T| * y ^ σ * |T| := by field_simp
      _ ≤ 1 / |T| * y ^ σ * ‖(σ : ℂ) + T * I‖ := by gcongr
  · apply ContinuousOn.intervalIntegrable
    exact continuousOn_const.mul (Real.continuous_const_rpow hy.ne').continuousOn

/-- vertical side at `σ ≠ 0`: `‖∫_{-T}^{T} …‖ ≤ 2T y^σ/|σ|` -/
lemma norm_VIntegral_pk_le (y σ T : ℝ) (hy : 0 < y) (hσ : σ ≠ 0) (hT : 0 ≤ T) :
    ‖VIntegral (pk y) σ (-T) T‖ ≤ 2 * T * (y ^ σ / |σ|) := by
  unfold VIntegral
  rw [norm_smul, Complex.norm_I, one_mul]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -T) (b := T)
    (C := y ^ σ / |σ|) (f := fun t : ℝ => pk y ((σ : ℂ) + t * I)) (by
      intro t _
      rw [norm_pk y hy]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have h1 : |σ| ≤ ‖(σ : ℂ) + t * I‖ := by
        have := Complex.abs_re_le_norm ((σ : ℂ) + t * I); simpa using this
      exact div_le_div_of_nonneg_left (by positivity) (abs_pos.2 hσ) h1)
  rw [show |T - -T| = 2 * T by rw [abs_of_nonneg (by linarith)]; ring] at this
  linarith

/-- the residue of `y^s/s` at `0` is `1`, on rectangles around `0` -/
lemma rect_pk (y : ℝ) (hy : 0 < y) (z w : ℂ) (hzw1 : z.re ≤ w.re) (hzw2 : z.im ≤ w.im)
    (h0 : Rectangle z w ∈ 𝓝 0) : RectangleIntegral' (pk y) z w = 1 := by
  have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  apply ResidueTheoremOnRectangleWithSimplePole' hzw1 hzw2 h0
  · intro s hs
    have hs0 : s ≠ 0 := hs.2
    apply DifferentiableAt.differentiableWithinAt
    unfold pk
    exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hy0)).div differentiableAt_id hs0
  · -- `(y^s - 1)/s → log y`
    have hd : HasDerivAt (fun s : ℂ => (y : ℂ) ^ s) (Complex.log y) 0 := by
      have := (hasDerivAt_id (0 : ℂ)).const_cpow (c := (y : ℂ)) (Or.inl hy0)
      simpa using this
    have ht := hasDerivAt_iff_tendsto_slope.1 hd
    have ht' : Tendsto (pk y - fun s => (1 : ℂ) / (s - 0)) (𝓝[≠] 0) (𝓝 (Complex.log y)) := by
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs0 : s ≠ 0 := hs
      simp only [slope, vsub_eq_sub, sub_zero, smul_eq_mul, Complex.cpow_zero, Pi.sub_apply, pk]
      field_simp
    exact ht'.isBigO_one ℂ

lemma norm_one_div_two_pi_I : ‖(1 : ℂ) / (2 * π * I)‖ = 1 / (2 * π) := by
  rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos]; norm_num

/-- `y > 1`: `|I(y) - 1| ≤ y^c/(π T log y)` -/
theorem perron_gt (y c T : ℝ) (hy : 1 < y) (hc : 0 < c) (hT : 0 < T) :
    ‖perronI c T y - 1‖ ≤ y ^ c / (π * T * Real.log y) := by
  have hy0 : 0 < y := by linarith
  have hl : 0 < Real.log y := Real.log_pos hy
  apply le_of_forall_pos_le_add
  intro ε hε
  set U := T / (π * ε) with hU
  have hU0 : 0 < U := by positivity
  set z : ℂ := ⟨-U, -T⟩
  set w : ℂ := ⟨c, T⟩
  have hrect : RectangleIntegral' (pk y) z w = 1 := by
    apply rect_pk y hy0 z w (by simp [z, w]; linarith) (by simp [z, w]; linarith)
    rw [rectangle_mem_nhds_iff]
    simp only [z, w, Set.uIoo_of_le (show -U ≤ c by linarith),
      Set.uIoo_of_le (show -T ≤ T by linarith)]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hdecomp : perronI c T y - 1 = (1 / (2 * π * I)) •
      (HIntegral (pk y) (-U) c T - HIntegral (pk y) (-U) c (-T) + VIntegral (pk y) (-U) (-T) T) := by
    have e := hrect
    simp only [RectangleIntegral', RectangleIntegral, z, w, smul_eq_mul] at e
    simp only [perronI, VIntegral', smul_eq_mul]
    linear_combination e
  rw [hdecomp, norm_smul, norm_one_div_two_pi_I]
  have hH : ∀ t : ℝ, t ≠ 0 → ‖HIntegral (pk y) (-U) c t‖ ≤ (1 / |t|) * (y ^ c / Real.log y) := by
    intro t ht
    refine (norm_HIntegral_pk_le y (-U) c t hy0 (by linarith) ht).trans ?_
    rw [integral_rpow_const y (-U) c hy0 hy.ne']
    gcongr
    have : 0 < y ^ (-U) := Real.rpow_pos_of_pos hy0 _
    linarith
  have h1 := hH T hT.ne'
  have h2 := hH (-T) (by linarith)
  rw [abs_neg, abs_of_pos hT] at h2
  rw [abs_of_pos hT] at h1
  have h3 := norm_VIntegral_pk_le y (-U) T hy0 (by linarith) hT.le
  have hyU : y ^ (-U) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy.le (by linarith)
  rw [abs_neg, abs_of_pos hU0] at h3
  have h3' : ‖VIntegral (pk y) (-U) (-T) T‖ ≤ 2 * T / U := by
    refine h3.trans ?_
    rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hU0.le
    nlinarith
  have hsum : ‖HIntegral (pk y) (-U) c T - HIntegral (pk y) (-U) c (-T) +
      VIntegral (pk y) (-U) (-T) T‖ ≤ 2 * (1 / T * (y ^ c / Real.log y)) + 2 * T / U := by
    calc _ ≤ ‖HIntegral (pk y) (-U) c T‖ + ‖HIntegral (pk y) (-U) c (-T)‖ +
          ‖VIntegral (pk y) (-U) (-T) T‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have hUe : 1 / (2 * π) * (2 * T / U) = ε := by
    rw [hU]; field_simp
  calc 1 / (2 * π) * ‖HIntegral (pk y) (-U) c T - HIntegral (pk y) (-U) c (-T) +
        VIntegral (pk y) (-U) (-T) T‖
      ≤ 1 / (2 * π) * (2 * (1 / T * (y ^ c / Real.log y)) + 2 * T / U) := by gcongr
    _ = y ^ c / (π * T * Real.log y) + 1 / (2 * π) * (2 * T / U) := by field_simp
    _ = y ^ c / (π * T * Real.log y) + ε := by rw [hUe]

/-- `0 < y < 1`: `|I(y)| ≤ y^c/(π T |log y|)` -/
theorem perron_lt (y c T : ℝ) (hy0 : 0 < y) (hy : y < 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronI c T y‖ ≤ y ^ c / (π * T * |Real.log y|) := by
  have hl : Real.log y < 0 := Real.log_neg hy0 hy
  rw [abs_of_neg hl]
  apply le_of_forall_pos_le_add
  intro ε hε
  set U := c + T / (π * ε) with hU
  have hU0 : c < U := by have : 0 < T / (π * ε) := by positivity
                         linarith
  set z : ℂ := ⟨c, -T⟩
  set w : ℂ := ⟨U, T⟩
  have hrect : RectangleIntegral (pk y) z w = 0 := by
    apply HolomorphicOn.vanishesOnRectangle (U := {s : ℂ | 0 < s.re})
    · intro s hs
      have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs
      apply DifferentiableAt.differentiableWithinAt
      unfold pk
      exact (DifferentiableAt.const_cpow differentiableAt_id
        (Or.inl (by exact_mod_cast hy0.ne'))).div differentiableAt_id hs0
    · intro s hs
      simp only [Rectangle, z, w, mem_reProdIm, Set.uIcc_of_le hU0.le] at hs
      simp only [Set.mem_setOf_eq]; linarith [hs.1.1]
  have hdecomp : perronI c T y = (1 / (2 * π * I)) •
      (HIntegral (pk y) c U (-T) - HIntegral (pk y) c U T + VIntegral (pk y) U (-T) T) := by
    simp only [RectangleIntegral, z, w] at hrect
    simp only [perronI, VIntegral']
    congr 1
    linear_combination (-1 : ℂ) * hrect
  rw [hdecomp, norm_smul, norm_one_div_two_pi_I]
  have hH : ∀ t : ℝ, t ≠ 0 → ‖HIntegral (pk y) c U t‖ ≤ (1 / |t|) * (y ^ c / -Real.log y) := by
    intro t ht
    refine (norm_HIntegral_pk_le y c U t hy0 hU0.le ht).trans ?_
    rw [integral_rpow_const y c U hy0 hy.ne]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have : 0 < y ^ U := Real.rpow_pos_of_pos hy0 _
    rw [show (y ^ U - y ^ c) / Real.log y = (y ^ c - y ^ U) / -Real.log y by
      rw [← neg_div_neg_eq]; ring_nf]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  have h1 := hH T hT.ne'
  have h2 := hH (-T) (by linarith)
  rw [abs_neg, abs_of_pos hT] at h2
  rw [abs_of_pos hT] at h1
  have hU00 : 0 < U := by linarith
  have h3 := norm_VIntegral_pk_le y U T hy0 hU00.ne' hT.le
  have hyU : y ^ U ≤ 1 := Real.rpow_le_one hy0.le hy.le hU00.le
  rw [abs_of_pos hU00] at h3
  have hUT : T / U ≤ π * ε := by
    rw [div_le_iff₀ hU00, hU]
    have : T = π * ε * (T / (π * ε)) := by field_simp
    nlinarith [Real.pi_pos]
  have h3' : ‖VIntegral (pk y) U (-T) T‖ ≤ 2 * T / U := by
    refine h3.trans ?_
    rw [mul_div_assoc']; apply div_le_div_of_nonneg_right _ hU00.le
    nlinarith
  have hsum : ‖HIntegral (pk y) c U (-T) - HIntegral (pk y) c U T + VIntegral (pk y) U (-T) T‖ ≤
      2 * (1 / T * (y ^ c / -Real.log y)) + 2 * T / U := by
    calc _ ≤ ‖HIntegral (pk y) c U (-T)‖ + ‖HIntegral (pk y) c U T‖ +
          ‖VIntegral (pk y) U (-T) T‖ := by
          refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
      _ ≤ _ := by linarith
  have hUe : 1 / (2 * π) * (2 * T / U) ≤ ε := by
    have : 1 / (2 * π) * (2 * T / U) = (T / U) / π := by field_simp
    rw [this, div_le_iff₀ Real.pi_pos]; linarith
  calc 1 / (2 * π) * ‖HIntegral (pk y) c U (-T) - HIntegral (pk y) c U T +
        VIntegral (pk y) U (-T) T‖
      ≤ 1 / (2 * π) * (2 * (1 / T * (y ^ c / -Real.log y)) + 2 * T / U) := by gcongr
    _ = y ^ c / (π * T * -Real.log y) + 1 / (2 * π) * (2 * T / U) := by field_simp
    _ ≤ y ^ c / (π * T * -Real.log y) + ε := by linarith

lemma integral_inv_sqrt (c T : ℝ) (hc : 0 < c) :
    ∫ t in -T..T, 1 / Real.sqrt (c ^ 2 + t ^ 2) = 2 * Real.arsinh (T / c) := by
  rw [integral_eq_sub_of_hasDerivAt (f := fun t => Real.arsinh (t / c))]
  · rw [show -T / c = -(T / c) by ring, Real.arsinh_neg]; ring
  · intro t _
    have h := (Real.hasDerivAt_arsinh (t / c)).comp t ((hasDerivAt_id t).div_const c)
    have h1 : c ^ 2 + t ^ 2 = c ^ 2 * (1 + (t / c) ^ 2) := by field_simp
    have e : 1 / Real.sqrt (c ^ 2 + t ^ 2) = (Real.sqrt (1 + (t / c) ^ 2))⁻¹ * (1 / c) := by
      rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
      field_simp
    rw [e]; exact h
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.div continuousOn_const
    · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
    · intro t _; positivity

lemma arsinh_le_log (x : ℝ) (hx : 0 ≤ x) : Real.arsinh x ≤ Real.log (2 * x + 1) := by
  unfold Real.arsinh
  apply Real.log_le_log (by positivity)
  have : Real.sqrt (1 + x ^ 2) ≤ 1 + x := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith
  linarith

/-- the trivial bound `|I(y)| ≤ y^c log(2T/c + 1)/π` -/
theorem perron_triv (y c T : ℝ) (hy : 0 < y) (hc : 0 < c) (hT : 0 ≤ T) :
    ‖perronI c T y‖ ≤ y ^ c * Real.log (2 * (T / c) + 1) / π := by
  unfold perronI VIntegral' VIntegral
  rw [norm_smul, norm_smul, norm_one_div_two_pi_I, Complex.norm_I, one_mul]
  have hb : ‖∫ t in -T..T, pk y ((c : ℂ) + t * I)‖ ≤
      ∫ t in -T..T, y ^ c * (1 / Real.sqrt (c ^ 2 + t ^ 2)) := by
    apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
    · refine Eventually.of_forall (fun t _ => ?_)
      rw [norm_pk y hy]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have hn : ‖(c : ℂ) + t * I‖ = Real.sqrt (c ^ 2 + t ^ 2) := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
      rw [hn]; field_simp; rfl
    · apply ContinuousOn.intervalIntegrable
      apply continuousOn_const.mul
      apply ContinuousOn.div continuousOn_const
      · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
      · intro t _; positivity
  rw [intervalIntegral.integral_const_mul, integral_inv_sqrt c T hc] at hb
  have ha := arsinh_le_log (T / c) (by positivity)
  have hyc : 0 < y ^ c := Real.rpow_pos_of_pos hy c
  calc 1 / (2 * π) * ‖∫ t in -T..T, pk y ((c : ℂ) + t * I)‖
      ≤ 1 / (2 * π) * (y ^ c * (2 * Real.arsinh (T / c))) := by gcongr
    _ ≤ 1 / (2 * π) * (y ^ c * (2 * Real.log (2 * (T / c) + 1))) := by gcongr
    _ = y ^ c * Real.log (2 * (T / c) + 1) / π := by field_simp

open ArithmeticFunction in
lemma summable_vonMangoldt_div_sq : Summable (fun n : ℕ => Λ n / (n : ℝ) ^ 2) := by
  have hs : Summable (fun n : ℕ => 2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    (Real.summable_nat_rpow_inv.2 (by norm_num)).mul_left 2
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : Λ n ≤ Real.log n := vonMangoldt_le_log
  have h2 : Real.log n ≤ 2 * Real.sqrt n := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hn0)
    rw [Real.log_sqrt hn0.le] at this; linarith
  have h3 : Real.sqrt n = (n : ℝ) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow n
  have h4 : (n : ℝ) ^ ((3 : ℝ) / 2) = (n : ℝ) ^ 2 / (n : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [eq_div_iff (by positivity), ← Real.rpow_add hn0]; norm_num
  rw [h4, inv_div, div_le_iff₀ (by positivity)]
  have : Λ n ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := h3 ▸ (h1.trans h2)
  calc Λ n ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := this
    _ = 2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 := by field_simp

lemma contAt_pk_line (y c : ℝ) (hy : 0 ≤ y) (hc : 0 < c) (t : ℝ) :
    ContinuousAt (fun t : ℝ => pk y ((c : ℂ) + t * I)) t := by
  have hs : ∀ t : ℝ, ((c : ℂ) + t * I) ≠ 0 := by
    intro t h; have := congrArg Complex.re h; simp at this; linarith
  rcases eq_or_lt_of_le hy with h | h
  · subst h
    have : (fun t : ℝ => pk 0 ((c : ℂ) + t * I)) = fun _ => 0 := by
      funext t; simp only [pk, Complex.ofReal_zero]; rw [Complex.zero_cpow (hs t), zero_div]
    rw [this]; exact continuousAt_const
  · unfold pk
    have hy0 : (y : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    have h2 : ContinuousAt (fun t : ℝ => (c : ℂ) + t * I) t := by fun_prop
    have h1 : ContinuousAt (fun t : ℝ => (y : ℂ) ^ ((c : ℂ) + t * I)) t := h2.const_cpow (Or.inl hy0)
    exact h1.div h2 (hs t)

/-- the Perron integral of `-ζ'/ζ(s) x^s/s` on `Re s = 2`, `|Im s| ≤ T` -/
def psiJ (x T : ℝ) : ℂ :=
  VIntegral' (fun s => -(deriv riemannZeta s / riemannZeta s) * ((x : ℂ) ^ s / s)) 2 (-T) T

open ArithmeticFunction LSeries in
lemma integrand_eq_tsum (x : ℝ) (hx : 0 < x) (t : ℝ) :
    -(deriv riemannZeta ((2 : ℝ) + t * I) / riemannZeta ((2 : ℝ) + t * I)) *
      ((x : ℂ) ^ ((2 : ℝ) + t * I : ℂ) / ((2 : ℝ) + t * I)) =
      ∑' n : ℕ, (Λ n : ℂ) * pk (x / n) ((2 : ℝ) + t * I) := by
  set s : ℂ := (2 : ℝ) + t * I with hs
  have hre : 1 < s.re := by simp [hs]
  rw [← neg_div, ← LSeries_vonMangoldt_eq_deriv_riemannZeta_div hre, LSeries, ← tsum_mul_right]
  apply tsum_congr; intro n
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [term]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h
  rw [term_def₀ (by simp) s n, pk]
  have e : ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (n : ℂ) ^ (-s) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (by positivity),
      Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm),
      Complex.cpow_neg]
  rw [e]
  ring

open ArithmeticFunction in
/-- `J(x) = Σ_n Λ(n) I(x/n)` -/
theorem psiJ_eq_tsum (x T : ℝ) (hx : 0 < x) :
    psiJ x T = ∑' n : ℕ, (Λ n : ℂ) * perronI 2 T (x / n) := by
  -- the summands as continuous functions
  let f : ℕ → C(ℝ, ℂ) := fun n => ⟨fun t => (Λ n : ℂ) * pk (x / n) ((2 : ℝ) + t * I),
    continuous_iff_continuousAt.2 (fun t => continuousAt_const.mul
      (by simpa using contAt_pk_line (x / n) 2 (by positivity) (by norm_num) t))⟩
  have hbound : ∀ n : ℕ, ‖(f n).restrict (⟨Set.uIcc (-T) T, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ ≤ x ^ 2 / 2 * (Λ n / (n : ℝ) ^ 2) := by
    intro n
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_mul]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    have hxn : 0 < x / n := by positivity
    rw [norm_pk _ hxn, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero]
    have h2 : (2 : ℝ) ≤ ‖((2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
      have := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) + (t : ℂ) * I); simpa using this
    have hr : (x / n) ^ (2 : ℝ) = x ^ 2 / (n : ℝ) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow]
    rw [hr]
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    calc Λ n * (x ^ 2 / (n : ℝ) ^ 2 / ‖((2 : ℝ) : ℂ) + (t : ℂ) * I‖)
        ≤ Λ n * (x ^ 2 / (n : ℝ) ^ 2 / 2) := by gcongr
      _ = x ^ 2 / 2 * (Λ n / (n : ℝ) ^ 2) := by ring
  have hsum : Summable fun n : ℕ => ‖(f n).restrict (⟨Set.uIcc (-T) T, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound
      (summable_vonMangoldt_div_sq.mul_left _)
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum
  unfold psiJ perronI VIntegral' VIntegral
  have hint : ∫ t in -T..T, -(deriv riemannZeta (((2 : ℝ) : ℂ) + t * I) /
      riemannZeta (((2 : ℝ) : ℂ) + t * I)) * ((x : ℂ) ^ (((2 : ℝ) : ℂ) + t * I) /
      (((2 : ℝ) : ℂ) + t * I)) = ∑' n : ℕ, (Λ n : ℂ) * ∫ t in -T..T, pk (x / n) (((2 : ℝ) : ℂ) + t * I) := by
    rw [intervalIntegral.integral_congr (g := fun t => ∑' n : ℕ, f n t)
      (fun t _ => integrand_eq_tsum x hx t)]
    rw [← hswap]
    apply tsum_congr; intro n
    simp only [f, ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  push_cast at hint ⊢
  rw [hint, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr; intro n; ring

open ArithmeticFunction in
/-- `ψ(x) = Σ_n Λ(n) [n ≤ x]` as a `tsum` -/
lemma psi_eq_tsum (x : ℝ) (hx : 0 ≤ x) :
    ((Chebyshev.psi x : ℝ) : ℂ) = ∑' n : ℕ, (Λ n : ℂ) * (if (n : ℝ) ≤ x then 1 else 0) := by
  rw [tsum_eq_sum (s := Finset.range (⌊x⌋₊ + 1))]
  · rw [Chebyshev.psi]
    push_cast
    have hsub : Finset.Ioc 0 ⌊x⌋₊ ⊆ Finset.range (⌊x⌋₊ + 1) := by
      intro n hn; simp only [Finset.mem_Ioc] at hn; simp only [Finset.mem_range]; omega
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl; intro n hn
      simp only [Finset.mem_Ioc] at hn
      have : (n : ℝ) ≤ x := (Nat.cast_le.2 hn.2).trans (Nat.floor_le hx)
      simp [this]
    · intro n hn hn'
      simp only [Finset.mem_range, Finset.mem_Ioc, not_and, not_le] at hn hn'
      have : n = 0 := by by_contra h; have := hn' (Nat.pos_of_ne_zero h); omega
      subst this; simp
  · intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have : ¬ ((n : ℝ) ≤ x) := by
      intro h; have := Nat.le_floor h; omega
    simp [this]

lemma rpow_two_eq (y : ℝ) : y ^ (2 : ℝ) = y ^ 2 := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- the Perron error at one `n` -/
lemma perron_err_n (x T : ℝ) (hx : 2 ≤ x) (hT : 1 ≤ T) (n : ℕ) (hn : 1 ≤ n) :
    ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) - perronI 2 T (x / n)‖ ≤
      (x / n) ^ 2 * (x + 1) / (π * T) +
        (if |(n : ℝ) - x| < 1 then 1 + 4 * Real.log (T + 1) / π else 0) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hy : 0 < x / n := by positivity
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hfar : 0 ≤ (x / n) ^ 2 * (x + 1) / (π * T) := by positivity
  by_cases hnear : |(n : ℝ) - x| < 1
  · rw [if_pos hnear]
    have hb := perron_triv (x / n) 2 T hy (by norm_num) (by linarith)
    rw [rpow_two_eq, show 2 * (T / 2) + 1 = T + 1 by ring] at hb
    have hxn : x / n ≤ 2 := by
      rw [div_le_iff₀ hn0]; have := (abs_lt.1 hnear).1; linarith
    have hsq : (x / n) ^ 2 ≤ 4 := by nlinarith
    have hlog : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
    have ha : ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0)‖ ≤ 1 := by split_ifs <;> simp
    calc _ ≤ ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0)‖ + ‖perronI 2 T (x / n)‖ := norm_sub_le _ _
      _ ≤ 1 + (x / n) ^ 2 * Real.log (T + 1) / π := by linarith
      _ ≤ 1 + 4 * Real.log (T + 1) / π := by gcongr
      _ ≤ _ := by linarith
  · rw [if_neg hnear, add_zero]
    push_neg at hnear
    rcases le_or_gt (n : ℝ) x with hle | hgt
    · -- `n ≤ x - 1`, `y > 1`
      rw [if_pos hle]
      have hn1 : (n : ℝ) ≤ x - 1 := by
        rw [abs_of_nonpos (by linarith)] at hnear; linarith
      have hy1 : 1 < x / n := by rw [lt_div_iff₀ hn0]; linarith
      have hb := perron_gt (x / n) 2 T hy1 (by norm_num) hT0
      rw [rpow_two_eq] at hb
      have hlog : 1 / x ≤ Real.log (x / n) := by
        have := Real.one_sub_inv_le_log_of_pos hy
        have h2 : 1 / x ≤ 1 - (x / n)⁻¹ := by
          rw [inv_div, show 1 - (n : ℝ) / x = (x - n) / x by field_simp]
          apply div_le_div_of_nonneg_right (by linarith) (by linarith)
        linarith
      have hlogpos : 0 < Real.log (x / n) := Real.log_pos hy1
      rw [norm_sub_rev]
      refine hb.trans ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ (x + 1) * Real.log (x / n) := by
        have h3 : 1 ≤ x * Real.log (x / n) := by
          rw [div_le_iff₀ (by linarith)] at hlog; linarith
        nlinarith
      have hsq : 0 ≤ (x / n) ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (x / n) ^ 2 * (π * T) by positivity)]
    · -- `n ≥ x + 1`, `y < 1`
      rw [if_neg (not_le.2 hgt), zero_sub, norm_neg]
      have hn1 : x + 1 ≤ (n : ℝ) := by
        rw [abs_of_pos (by linarith)] at hnear; linarith
      have hy1 : x / n < 1 := by rw [div_lt_iff₀ hn0]; linarith
      have hb := perron_lt (x / n) 2 T hy hy1 (by norm_num) hT0
      rw [rpow_two_eq] at hb
      have hlogneg : Real.log (x / n) < 0 := Real.log_neg hy hy1
      have hlog : 1 / (x + 1) ≤ |Real.log (x / n)| := by
        rw [abs_of_neg hlogneg, ← Real.log_inv, inv_div]
        have := Real.one_sub_inv_le_log_of_pos (show 0 < (n : ℝ) / x by positivity)
        have h2 : 1 / (x + 1) ≤ 1 - ((n : ℝ) / x)⁻¹ := by
          rw [inv_div, show 1 - x / (n : ℝ) = (n - x) / n by field_simp]
          rw [div_le_div_iff₀ (by linarith) hn0]; nlinarith
        linarith
      refine hb.trans ?_
      have habs : 0 < |Real.log (x / n)| := abs_pos.2 hlogneg.ne
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : 1 ≤ (x + 1) * |Real.log (x / n)| := by
        rw [div_le_iff₀ (by linarith)] at hlog; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ (x / n) ^ 2 * (π * T) by positivity)]

open ArithmeticFunction in
/-- `K = Σ Λ(n)/n²` -/
def KΛ : ℝ := ∑' n : ℕ, Λ n / (n : ℝ) ^ 2

open ArithmeticFunction in
/-- **truncated Perron for ψ**: `|ψ(x) - J(x)| ≤ K x²(x+1)/(πT) + 2 log(x+1)(1 + 4 log(T+1)/π)` -/
theorem psi_perron_bound (x T : ℝ) (hx : 2 ≤ x) (hT : 1 ≤ T) :
    ‖((Chebyshev.psi x : ℝ) : ℂ) - psiJ x T‖ ≤
      KΛ * x ^ 2 * (x + 1) / (π * T) + 2 * Real.log (x + 1) * (1 + 4 * Real.log (T + 1) / π) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  set C' := 1 + 4 * Real.log (T + 1) / π with hC'
  have hlogT : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  have hC'0 : 0 ≤ C' := by positivity
  set a : ℕ → ℂ := fun n => (Λ n : ℂ) * (if (n : ℝ) ≤ x then 1 else 0)
  set b : ℕ → ℂ := fun n => (Λ n : ℂ) * perronI 2 T (x / n)
  have ha : Summable a := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1))
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have : ¬ ((n : ℝ) ≤ x) := by intro h; have := Nat.le_floor h; omega
    simp [a, this]
  have hb : Summable b := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => x ^ 2 * Real.log (T + 1) / π * (Λ n / (n : ℝ) ^ 2))
      (summable_vonMangoldt_div_sq.mul_left _) (fun n => ?_)
    simp only [b, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    have htr := perron_triv (x / n) 2 T (by positivity) (by norm_num) hT0.le
    rw [rpow_two_eq, show 2 * (T / 2) + 1 = T + 1 by ring, div_pow] at htr
    calc Λ n * ‖perronI 2 T (x / n)‖ ≤ Λ n * (x ^ 2 / (n : ℝ) ^ 2 * Real.log (T + 1) / π) :=
          mul_le_mul_of_nonneg_left htr ArithmeticFunction.vonMangoldt_nonneg
      _ = x ^ 2 * Real.log (T + 1) / π * (Λ n / (n : ℝ) ^ 2) := by ring
  rw [psi_eq_tsum x hx0.le, psiJ_eq_tsum x T hx0, ← ha.tsum_sub hb]
  -- the dominating function
  set g1 : ℕ → ℝ := fun n => KΛ⁻¹ * 0 + x ^ 2 * (x + 1) / (π * T) * (Λ n / (n : ℝ) ^ 2)
  set g2 : ℕ → ℝ := fun n => Λ n * (if |(n : ℝ) - x| < 1 then C' else 0)
  have hg1 : HasSum g1 (KΛ * x ^ 2 * (x + 1) / (π * T)) := by
    have := (summable_vonMangoldt_div_sq.mul_left (x ^ 2 * (x + 1) / (π * T))).hasSum
    simp only [g1, mul_zero, zero_add]
    convert this using 1
    rw [tsum_mul_left, KΛ]; ring
  set S : Finset ℕ := {⌊x⌋₊, ⌊x⌋₊ + 1}
  have hS : ∀ n ∉ S, g2 n = 0 := by
    intro n hn
    simp only [g2]
    rw [if_neg, mul_zero]
    intro hlt
    apply hn
    have h1 := (abs_lt.1 hlt).1; have h2 := (abs_lt.1 hlt).2
    have hfl := Nat.floor_le hx0.le
    have hfl2 := Nat.lt_floor_add_one x
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have e1 : ⌊x⌋₊ ≤ n := by
      have : (⌊x⌋₊ : ℝ) < n + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have e2 : n ≤ ⌊x⌋₊ + 1 := by
      have : (n : ℝ) < ⌊x⌋₊ + 2 := by linarith
      have : n < ⌊x⌋₊ + 2 := by exact_mod_cast this
      omega
    omega
  have hg2 : HasSum g2 (∑ n ∈ S, g2 n) := hasSum_sum_of_ne_finset_zero hS
  have hg2le : ∑ n ∈ S, g2 n ≤ 2 * Real.log (x + 1) * C' := by
    have hterm : ∀ n ∈ S, g2 n ≤ Real.log (x + 1) * C' := by
      intro n _
      simp only [g2]
      split_ifs with hlt
      · apply mul_le_mul_of_nonneg_right _ hC'0
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp; exact Real.log_nonneg (by linarith)
        · exact Real.log_le_log (by exact_mod_cast h) (by linarith [(abs_lt.1 hlt).2])
      · rw [mul_zero]
        have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        positivity
    calc ∑ n ∈ S, g2 n ≤ ∑ n ∈ S, Real.log (x + 1) * C' := Finset.sum_le_sum hterm
      _ = S.card * (Real.log (x + 1) * C') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Real.log (x + 1) * C') := by
          gcongr
          · have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
            positivity
          · exact_mod_cast Finset.card_le_two
      _ = 2 * Real.log (x + 1) * C' := by ring
  have hbound : ∀ n : ℕ, ‖a n - b n‖ ≤ g1 n + g2 n := by
    intro n
    simp only [a, b, g1, g2, mul_zero, zero_add]
    rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    have he := perron_err_n x T hx hT n h
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    calc Λ n * ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) - perronI 2 T (x / n)‖
        ≤ Λ n * ((x / n) ^ 2 * (x + 1) / (π * T) + (if |(n : ℝ) - x| < 1 then C' else 0)) :=
          mul_le_mul_of_nonneg_left he hΛ
      _ = x ^ 2 * (x + 1) / (π * T) * (Λ n / (n : ℝ) ^ 2) +
            Λ n * (if |(n : ℝ) - x| < 1 then C' else 0) := by
          rw [div_pow]; field_simp
  have := tsum_of_norm_bounded (hg1.add hg2) hbound
  linarith

end

end E4RH
