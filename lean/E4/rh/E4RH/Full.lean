import E4RH.Explicit
import E4RH.Selberg2
import E4.GapsMV
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Gamma.DigammaSeries
import Mathlib.NumberTheory.LSeries.RiemannZetaLogDeriv

/-!
# The full Selberg range under RH: the contour shifted to `Re s = -1`

With the functional equation in log-derivative form (`logDeriv_riemannZeta_one_sub`) and the
digamma bound on vertical strips (`exists_norm_digamma_le_log`, PNT+), `ζ'/ζ ≪ log(|t|+2)` on
`Re s = -1` and `≪ log² T` on the horizontal segments `[-1, 1/10] ± iT`. The rectangle
`[-1, 1/10] × [-T, T]` contains only the pole `s = 0` of `x^s/s` (under RH there are no zeros
there). The explicit formula then has error `O(log² X)` on windows (`explicit_window_full`), and the
mean value holds for every `1 ≤ h ≤ X` (`selbergK_of_RH`).
-/

namespace E4RH

open Real Complex Finset Filter Topology MeasureTheory intervalIntegral

noncomputable section

lemma one_le_sinh_sq (y : ℝ) (hy : 1 ≤ |y|) : 1 ≤ Real.sinh y ^ 2 := by
  have h1 : 1 ≤ Real.sinh 1 := by
    rw [Real.sinh_eq]
    have he := Real.exp_one_gt_d9
    have hpos : 0 < Real.exp 1 := Real.exp_pos 1
    have : Real.exp (-1) = (Real.exp 1)⁻¹ := by rw [Real.exp_neg]
    rw [this]
    rw [le_div_iff₀ (by norm_num), le_sub_iff_add_le]
    have : (Real.exp 1)⁻¹ ≤ 1 / 2 := by
      rw [inv_le_comm₀ hpos (by norm_num)]; linarith
    linarith
  have h2 : Real.sinh 1 ≤ Real.sinh |y| := Real.sinh_le_sinh.2 hy
  have h3 : Real.sinh y ^ 2 = Real.sinh |y| ^ 2 := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h, Real.sinh_neg, neg_sq]
  rw [h3]; nlinarith

/-- `|tan z| ≤ 2` once `|Im z| ≥ 1` -/
lemma norm_tan_le (z : ℂ) (hz : 1 ≤ |z.im|) : ‖Complex.tan z‖ ≤ 2 := by
  set x := z.re; set y := z.im
  have hzxy : z = (x : ℂ) + (y : ℂ) * I := (Complex.re_add_im z).symm
  have hS := one_le_sinh_sq y hz
  have hsin : ‖Complex.sin z‖ ^ 2 = Real.sin x ^ 2 + Real.sinh y ^ 2 := by
    rw [hzxy, Complex.sin_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := Real.cosh_sq' y
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcos : ‖Complex.cos z‖ ^ 2 = Real.cos x ^ 2 + Real.sinh y ^ 2 := by
    rw [hzxy, Complex.cos_add_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cosh,
      ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    have := Real.cosh_sq' y
    nlinarith [Real.sin_sq_add_cos_sq x]
  have hcos0 : 0 < ‖Complex.cos z‖ := by
    have : 1 ≤ ‖Complex.cos z‖ ^ 2 := by rw [hcos]; nlinarith [sq_nonneg (Real.cos x)]
    nlinarith [norm_nonneg (Complex.cos z)]
  rw [Complex.tan_eq_sin_div_cos, norm_div, div_le_iff₀ hcos0]
  have h1 : ‖Complex.sin z‖ ^ 2 ≤ (2 * ‖Complex.cos z‖) ^ 2 := by
    rw [mul_pow, hsin, hcos]
    nlinarith [Real.sin_sq_le_one x, sq_nonneg (Real.cos x)]
  have := (pow_le_pow_iff_left₀ (norm_nonneg (Complex.sin z)) (by positivity) two_ne_zero).1 h1
  linarith

/-- the functional equation turns `ζ'/ζ` on `-1 ≤ Re w ≤ 1/10` into `ζ'/ζ(1 - w)` plus `O(log)` -/
theorem fe_bound (hRH : RiemannHypothesis) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ w : ℂ, -1 ≤ w.re → w.re ≤ 1 / 10 → 1 ≤ |w.im| →
      ‖logDeriv riemannZeta w‖ ≤ ‖logDeriv riemannZeta (1 - w)‖ + K * Real.log (|w.im| + 2) := by
  obtain ⟨Cψ, hCψ, hψ⟩ := exists_norm_digamma_le_log (a := 9 / 10) (b := 2) (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2π : 0 < Real.log (2 * π) := Real.log_pos (by nlinarith [Real.pi_gt_three])
  refine ⟨Cψ + (Real.log (2 * π) + π) / Real.log 2, by positivity, fun w h1 h2 hw => ?_⟩
  set s := 1 - w with hsdef
  have hsre : s.re = 1 - w.re := by simp [hsdef]
  have hsim : s.im = -w.im := by simp [hsdef]
  have hs : ∀ n : ℤ, s ≠ n := by
    intro n h
    have := congrArg Complex.im h
    rw [hsim] at this; simp at this
    rw [this] at hw; simp at hw; linarith
  have hz : riemannZeta s ≠ 0 := by
    intro h
    rcases le_or_gt 1 s.re with h' | h'
    · exact riemannZeta_ne_zero_of_one_le_re h' h
    · have := crit_line hRH s h (by rw [hsre]; linarith) h'
      rw [hsre] at this; linarith
  have hfe := logDeriv_riemannZeta_one_sub hs hz
  have h1s : 1 - s = w := by rw [hsdef]; ring
  rw [h1s] at hfe
  have hw' : logDeriv riemannZeta w = -logDeriv riemannZeta s + Complex.log (2 * π) -
      digamma s + π / 2 * Complex.tan (π * s / 2) := by linear_combination hfe
  rw [hw']
  have hlog : ‖Complex.log (2 * (π : ℂ))‖ = Real.log (2 * π) := by
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_log (by positivity),
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl2π]
  have hdig : ‖digamma s‖ ≤ Cψ * Real.log (|w.im| + 2) := by
    have := hψ s (by rw [hsre]; linarith) (by rw [hsre]; linarith)
    rwa [hsim, abs_neg] at this
  have htan : ‖(π : ℂ) / 2 * Complex.tan (π * s / 2)‖ ≤ π := by
    rw [norm_mul]
    have hπ2 : ‖(π : ℂ) / 2‖ = π / 2 := by
      rw [show (π : ℂ) / 2 = ((π / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hπ2]
    have him : (π * s / 2 : ℂ).im = π / 2 * s.im := by
      simp [Complex.div_ofNat_im]; ring
    have h3 : 1 ≤ |(π * s / 2 : ℂ).im| := by
      rw [him, abs_mul, abs_of_pos (by positivity), hsim, abs_neg]
      have := Real.pi_gt_three; nlinarith
    have := norm_tan_le _ h3
    nlinarith [Real.pi_pos]
  have hL : Real.log 2 ≤ Real.log (|w.im| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg w.im])
  have hK : Real.log (2 * π) + π ≤ (Real.log (2 * π) + π) / Real.log 2 * Real.log (|w.im| + 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
    have : 0 ≤ Real.log (2 * π) + π := by positivity
    nlinarith
  calc ‖-logDeriv riemannZeta s + Complex.log (2 * π) - digamma s + π / 2 * Complex.tan (π * s / 2)‖
      ≤ ‖logDeriv riemannZeta s‖ + Real.log (2 * π) + Cψ * Real.log (|w.im| + 2) + π := by
        refine (norm_add_le _ _).trans ?_
        refine add_le_add ?_ htan
        refine (norm_sub_le _ _).trans ?_
        refine add_le_add ?_ hdig
        refine (norm_add_le _ _).trans ?_
        rw [norm_neg, hlog]
    _ ≤ _ := by linarith

lemma no_zero_left (hRH : RiemannHypothesis) (w : ℂ) (h1 : w.re ≤ 1 / 10) (h2 : -2 < w.re) :
    riemannZeta w ≠ 0 := by
  intro h
  have := hRH w h (by
    rintro ⟨n, hn⟩
    have : w.re = -2 * (n + 1) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith) (by intro h'; rw [h'] at h1; norm_num at h1)
  linarith

/-- `ζ'/ζ` on `Re s = -1`, under RH: `≪ log(|t| + 2)` -/
theorem far_left_bound (hRH : RiemannHypothesis) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ,
      ‖deriv riemannZeta ((-1 : ℂ) + t * I) / riemannZeta ((-1 : ℂ) + t * I)‖ ≤
        M * Real.log (|t| + 2) := by
  obtain ⟨K, hK0, hK⟩ := fe_bound hRH
  obtain ⟨C32, hC32⟩ := LogDerivZetaBdd_of_Re_ge_three_halves
  have hC320 : 0 ≤ C32 := (norm_nonneg _).trans (hC32 2 (by norm_num))
  have hnz : ∀ t : ℝ, riemannZeta ((-1 : ℂ) + t * I) ≠ 0 := fun t =>
    no_zero_left hRH _ (by simp; norm_num) (by simp)
  have hn1 : ∀ t : ℝ, ((-1 : ℂ) + t * I) ≠ 1 := by
    intro t h; have := congrArg Complex.re h; simp at this; norm_num at this
  have hcont : ContinuousOn (fun t : ℝ => deriv riemannZeta ((-1 : ℂ) + t * I) /
      riemannZeta ((-1 : ℂ) + t * I)) (Set.Icc (-1) 1) := by
    intro t _
    apply ContinuousAt.continuousWithinAt
    have hlin : ContinuousAt (fun u : ℝ => (-1 : ℂ) + u * I) t := by fun_prop
    exact (ContinuousAt.comp (g := fun s => deriv riemannZeta s)
      (f := fun u : ℝ => (-1 : ℂ) + u * I)
      (analyticAt_riemannZeta (hn1 t)).deriv.continuousAt hlin).div
      (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (-1 : ℂ) + u * I)
        (analyticAt_riemannZeta (hn1 t)).continuousAt hlin) (hnz t)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max (C32 / Real.log 2 + K) (max M0 0 / Real.log 2),
    le_max_of_le_left (by positivity), fun t => ?_⟩
  have hlog : Real.log 2 ≤ Real.log (|t| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg t])
  rcases lt_or_ge |t| 1 with ht | ht
  · have hb := hM0 t ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
    calc _ ≤ max M0 0 := hb.trans (le_max_left _ _)
      _ = max M0 0 / Real.log 2 * Real.log 2 := by field_simp
      _ ≤ max M0 0 / Real.log 2 * Real.log (|t| + 2) := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.log_nonneg (by linarith [abs_nonneg t]))
  · have hre : ((-1 : ℂ) + t * I).re = -1 := by simp
    have him : ((-1 : ℂ) + t * I).im = t := by simp
    have hw := hK ((-1 : ℂ) + t * I) (by rw [hre]) (by rw [hre]; norm_num) (by rw [him]; exact ht)
    rw [him, logDeriv_apply] at hw
    have h1w : (1 : ℂ) - ((-1 : ℂ) + t * I) = (2 : ℂ) + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [h1w, logDeriv_apply] at hw
    have hC := hC32 ((2 : ℂ) + ((-t : ℝ) : ℂ) * I) (by simp; norm_num)
    have hC' : C32 ≤ C32 / Real.log 2 * Real.log (|t| + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
    calc _ ≤ C32 + K * Real.log (|t| + 2) := by linarith
      _ ≤ (C32 / Real.log 2 + K) * Real.log (|t| + 2) := by nlinarith
      _ ≤ _ := by
          gcongr
          · exact Real.log_nonneg (by linarith [abs_nonneg t])
          · exact le_max_left _ _

/-- the rectangle `[-1, 1/10] × [-T, T]` -/
def lz (T : ℝ) : ℂ := ⟨-1, -T⟩
def lw (T : ℝ) : ℂ := ⟨1 / 10, T⟩

lemma mem_rectL (T : ℝ) (hT : 0 ≤ T) (s : ℂ) :
    s ∈ Rectangle (lz T) (lw T) ↔ -1 ≤ s.re ∧ s.re ≤ 1 / 10 ∧ -T ≤ s.im ∧ s.im ≤ T := by
  simp only [Rectangle, lz, lw, Complex.mem_reProdIm,
    Set.uIcc_of_le (show (-1 : ℝ) ≤ 1 / 10 by norm_num),
    Set.uIcc_of_le (show -T ≤ T by linarith), Set.mem_Icc]
  tauto

/-- **the left rectangle**: under RH its only pole is `s = 0`, with residue `-ζ'(0)/ζ(0)` -/
theorem rect_left (hRH : RiemannHypothesis) (x T : ℝ) (hx : 0 < x) (hT : 2 ≤ T) :
    RectangleIntegral' (FF x) (lz T) (lw T) = -deriv riemannZeta 0 / riemannZeta 0 := by
  have hT0 : 0 ≤ T := by linarith
  set R := Rectangle (lz T) (lw T)
  have hR := mem_rectL T hT0
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  set G : ℂ → ℂ := fun s => (-deriv riemannZeta s / riemannZeta s) * (x : ℂ) ^ s with hG
  have hζR : ∀ s ∈ R, riemannZeta s ≠ 0 ∧ s ≠ 1 := by
    intro s hs
    obtain ⟨h1, h2, _, _⟩ := (hR s).1 hs
    refine ⟨no_zero_left hRH s h2 (by linarith), ?_⟩
    intro h; rw [h] at h2; norm_num at h2
  have hGan : ∀ s ∈ R, AnalyticAt ℂ G s := by
    intro s hs
    obtain ⟨hζ, hs1⟩ := hζR s hs
    have hζ_an : AnalyticAt ℂ riemannZeta s := analyticAt_riemannZeta hs1
    have h1 : AnalyticAt ℂ (fun s : ℂ => (x : ℂ) ^ s) s := by
      apply DifferentiableOn.analyticAt (s := {w : ℂ | True}) _ (by simp)
      intro w _
      exact (DifferentiableAt.const_cpow differentiableAt_id (Or.inl hx0)).differentiableWithinAt
    exact ((hζ_an.deriv.neg).div hζ_an hζ).mul h1
  have hFF : ∀ s, s ≠ 0 → FF x s = G s / s := by
    intro s _; simp only [FF, wgt, hG]; ring
  have h0R : (0 : ℂ) ∈ R := (hR 0).2 ⟨by norm_num, by norm_num, by simp; linarith, by simp; linarith⟩
  have hnhds : R ∈ 𝓝 (0 : ℂ) := by
    rw [rectangle_mem_nhds_iff]
    simp only [lz, lw, Complex.mem_reProdIm, Complex.zero_re, Complex.zero_im,
      Set.uIoo_of_le (show (-1 : ℝ) ≤ 1 / 10 by norm_num), Set.uIoo_of_le (show -T ≤ T by linarith),
      Set.mem_Ioo]
    refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith⟩
  have hres := ResidueTheoremOnRectangleWithSimplePole' (f := FF x) (p := 0) (A := G 0)
    (by simp [lz, lw]; norm_num) (by simp [lz, lw]; linarith) hnhds ?_ ?_
  · rw [hres]; simp [hG]
  · -- holomorphic away from `0`
    intro s hs
    have hs0 : s ≠ 0 := hs.2
    have : FF x =ᶠ[𝓝 s] fun w => G w / w := by
      filter_upwards [isOpen_ne.mem_nhds hs0] with w hw using hFF w hw
    exact ((((hGan s hs.1).differentiableAt).div differentiableAt_id hs0).congr_of_eventuallyEq
      this).differentiableWithinAt
  · -- the singular part at `0`
    have hd : HasDerivAt G (deriv G 0) 0 := (hGan 0 h0R).differentiableAt.hasDerivAt
    have hsl := (hasDerivAt_iff_tendsto_slope.1 hd).isBigO_one ℂ
    refine hsl.congr' ?_ (by rfl)
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hs
    simp only [slope_def_field, Pi.sub_apply, sub_zero, hFF s hs]
    field_simp

/-- a horizontal side `[a, b] + it`, `|t| = T`, `b ≤ 2` -/
lemma hor_bound (y : ℝ) (hy : 1 ≤ y) (a b : ℝ) (hab : a ≤ b) (hb2 : b ≤ 2) (t T MH : ℝ)
    (ht : |t| = T) (hT0 : 0 < T)
    (hbnd : ∀ σ : ℝ, a ≤ σ → σ ≤ b →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ MH) :
    ‖HIntegral (FF y) a b t‖ ≤ (b - a) * (MH * y ^ 2 / T) := by
  have hy0 : 0 < y := by linarith
  unfold HIntegral
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
    (C := MH * y ^ 2 / T) (f := fun σ : ℝ => FF y ((σ : ℂ) + (t : ℂ) * I)) (by
      intro σ hσ
      rw [Set.uIoc_of_le hab] at hσ
      rw [norm_FF y hy0]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero]
      have h1 := hbnd σ hσ.1.le hσ.2
      have h2 : y ^ σ ≤ y ^ 2 := by
        calc y ^ σ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (by linarith [hσ.2])
          _ = y ^ 2 := rpow_two_eq y
      have h3 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I); simp at this; linarith
      have hMH : 0 ≤ MH := (norm_nonneg _).trans h1
      calc ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ *
            (y ^ σ / ‖(σ : ℂ) + (t : ℂ) * I‖) ≤ MH * (y ^ 2 / T) := by gcongr
          _ = MH * y ^ 2 / T := by ring)
  rw [abs_of_nonneg (by linarith)] at this
  linarith

/-- **the explicit formula at one `(y, T)`, with the contour at `Re s = -1`** -/
theorem explicit_at_full (hRH : RiemannHypothesis) (ML1 : ℝ) (hML1 : 0 ≤ ML1)
    (hMLb : ∀ u : ℝ, ‖deriv riemannZeta ((-1 : ℂ) + u * I) /
      riemannZeta ((-1 : ℂ) + u * I)‖ ≤ ML1 * Real.log (|u| + 2))
    (MH T : ℝ) (hT : 3 ≤ T)
    (hgapT : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T)
    (hH : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH)
    (y : ℝ) (hy : 2 ≤ y) :
    ‖((Chebyshev.psi y : ℝ) : ℂ) - y + ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ≤
      (KΛ * y ^ 2 * (y + 1) / (π * T) + 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π)) +
      ‖-deriv riemannZeta 0 / riemannZeta 0‖ +
      1 / (2 * π) * (2 * (3 * (MH * y ^ 2 / T)) +
        ML1 * Real.log (T + 2) * y⁻¹ * (2 * Real.log (2 * (T / 1) + 1))) := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hMH : 0 ≤ MH := (norm_nonneg _).trans (hH 1 (by norm_num) (by norm_num)).1
  have hP := psi_perron_bound y T hy (by linarith)
  have hR := rect_explicit hRH y T hy0 (by linarith) hgapT
  have hL := rect_left hRH y T hy0 (by linarith)
  have hJ : psiJ y T = (1 / (2 * π * I)) • VIntegral (FF y) 2 (-T) T := by
    unfold psiJ VIntegral'
    congr 2
    funext s; simp only [FF, wgt, neg_div]
  have hRdef : RectangleIntegral' (FF y) (rz T) (rw' T) = (1 / (2 * π * I)) •
      (HIntegral (FF y) (1 / 10) 2 (-T) - HIntegral (FF y) (1 / 10) 2 T +
        VIntegral (FF y) 2 (-T) T - VIntegral (FF y) (1 / 10) (-T) T) := by
    simp only [RectangleIntegral', RectangleIntegral, rz, rw']
  have hLdef : RectangleIntegral' (FF y) (lz T) (lw T) = (1 / (2 * π * I)) •
      (HIntegral (FF y) (-1) (1 / 10) (-T) - HIntegral (FF y) (-1) (1 / 10) T +
        VIntegral (FF y) (1 / 10) (-T) T - VIntegral (FF y) (-1) (-T) T) := by
    simp only [RectangleIntegral', RectangleIntegral, lz, lw]
  set c0 := -deriv riemannZeta 0 / riemannZeta 0 with hc0
  have hdec : ((Chebyshev.psi y : ℝ) : ℂ) - y + ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
      (((Chebyshev.psi y : ℝ) : ℂ) - psiJ y T) + c0 + (1 / (2 * π * I)) •
        (HIntegral (FF y) (1 / 10) 2 T - HIntegral (FF y) (1 / 10) 2 (-T) +
          (HIntegral (FF y) (-1) (1 / 10) T - HIntegral (FF y) (-1) (1 / 10) (-T)) +
          VIntegral (FF y) (-1) (-T) T) := by
    have e1 : ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
        ∑ ρ ∈ Z (-T) T, wgt y ρ * (riemannZeta.order ρ : ℂ) := rfl
    rw [e1]
    have e2 : ∑ ρ ∈ Z (-T) T, wgt y ρ * (riemannZeta.order ρ : ℂ) =
        (y : ℂ) - RectangleIntegral' (FF y) (rz T) (rw' T) := by rw [hR]; ring
    rw [e2, hRdef, hJ]
    rw [hLdef] at hL
    simp only [smul_eq_mul] at hL ⊢
    linear_combination hL
  rw [hdec]
  -- the sides
  have hH1 := hor_bound y (by linarith) (1 / 10) 2 (by norm_num) le_rfl T T MH (abs_of_pos hT0) hT0
    (fun σ h1 h2 => (hH σ (by linarith) h2).1)
  have hH2 := hor_bound y (by linarith) (1 / 10) 2 (by norm_num) le_rfl (-T) T MH
    (by rw [abs_neg, abs_of_pos hT0]) hT0 (fun σ h1 h2 => (hH σ (by linarith) h2).2)
  have hH3 := hor_bound y (by linarith) (-1) (1 / 10) (by norm_num) (by norm_num) T T MH
    (abs_of_pos hT0) hT0 (fun σ h1 h2 => (hH σ h1 (by linarith)).1)
  have hH4 := hor_bound y (by linarith) (-1) (1 / 10) (by norm_num) (by norm_num) (-T) T MH
    (by rw [abs_neg, abs_of_pos hT0]) hT0 (fun σ h1 h2 => (hH σ h1 (by linarith)).2)
  -- the left side
  have hV : ‖VIntegral (FF y) (-1) (-T) T‖ ≤
      ML1 * Real.log (T + 2) * y⁻¹ * (2 * Real.log (2 * (T / 1) + 1)) := by
    unfold VIntegral
    rw [norm_smul, Complex.norm_I, one_mul]
    have hb : ‖∫ u in -T..T, FF y (((-1 : ℝ) : ℂ) + u * I)‖ ≤
        ∫ u in -T..T, ML1 * Real.log (T + 2) * y⁻¹ * (1 / Real.sqrt (1 ^ 2 + u ^ 2)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      · refine Eventually.of_forall (fun u hu => ?_)
        rw [Set.mem_Ioc] at hu
        rw [norm_FF y hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        have hn : ‖(((-1 : ℝ) : ℂ) + u * I)‖ = Real.sqrt (1 ^ 2 + u ^ 2) := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
        have h1 := hMLb u
        have e : (((-1 : ℝ) : ℂ) + u * I) = (-1 : ℂ) + u * I := by push_cast; ring
        rw [e] at hn ⊢
        have hlog : ML1 * Real.log (|u| + 2) ≤ ML1 * Real.log (T + 2) := by
          apply mul_le_mul_of_nonneg_left _ hML1
          apply Real.log_le_log (by positivity)
          have : |u| ≤ T := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
          linarith
        rw [hn]
        have hsq : 0 < Real.sqrt (1 ^ 2 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
        have hyr : y ^ (-1 : ℝ) = y⁻¹ := Real.rpow_neg_one y
        rw [hyr]
        calc ‖deriv riemannZeta ((-1 : ℂ) + u * I) / riemannZeta ((-1 : ℂ) + u * I)‖ *
              (y⁻¹ / Real.sqrt (1 ^ 2 + u ^ 2))
            ≤ ML1 * Real.log (T + 2) * (y⁻¹ / Real.sqrt (1 ^ 2 + u ^ 2)) := by
              gcongr; exact h1.trans hlog
          _ = _ := by ring
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.mul
        apply ContinuousOn.div continuousOn_const
        · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
        · intro t _; positivity
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt 1 T (by norm_num)] at hb
    have ha := arsinh_le_log (T / 1) (by positivity)
    have hc : 0 ≤ ML1 * Real.log (T + 2) * y⁻¹ := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ T + 2 by linarith); positivity
    calc _ ≤ ML1 * Real.log (T + 2) * y⁻¹ * (2 * Real.arsinh (T / 1)) := hb
      _ ≤ _ := by gcongr
  calc _ ≤ ‖((Chebyshev.psi y : ℝ) : ℂ) - psiJ y T‖ + ‖c0‖ + ‖(1 / (2 * π * I)) •
        (HIntegral (FF y) (1 / 10) 2 T - HIntegral (FF y) (1 / 10) 2 (-T) +
          (HIntegral (FF y) (-1) (1 / 10) T - HIntegral (FF y) (-1) (1 / 10) (-T)) +
          VIntegral (FF y) (-1) (-T) T)‖ := by
        refine (norm_add_le _ _).trans ?_; gcongr; exact norm_add_le _ _
    _ ≤ _ := by
        rw [norm_smul, norm_one_div_two_pi_I]
        gcongr
        calc _ ≤ ‖HIntegral (FF y) (1 / 10) 2 T‖ + ‖HIntegral (FF y) (1 / 10) 2 (-T)‖ +
              (‖HIntegral (FF y) (-1) (1 / 10) T‖ + ‖HIntegral (FF y) (-1) (1 / 10) (-T)‖) +
              ‖VIntegral (FF y) (-1) (-T) T‖ := by
              refine (norm_add_le _ _).trans ?_
              gcongr
              refine (norm_add_le _ _).trans ?_
              gcongr
              · exact norm_sub_le _ _
              · exact norm_sub_le _ _
          _ ≤ _ := by
              rw [show (2 : ℝ) - 1 / 10 = 19 / 10 by norm_num] at hH1 hH2
              rw [show (1 / 10 : ℝ) - (-1) = 11 / 10 by norm_num] at hH3 hH4
              linarith

theorem explicit_window_full (hRH : RiemannHypothesis) :
    ∃ C X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ T : ℝ, X ^ 3 ≤ T ∧ T ≤ X ^ 3 + 1 ∧
      ∀ y ∈ Set.Icc X (3 * X), ‖((Chebyshev.psi y : ℝ) : ℂ) - y +
        ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ≤
          C * Real.log X ^ 2 := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  have hA0 := A_nonneg hA
  obtain ⟨ML, hML0, hML⟩ := far_left_bound hRH
  obtain ⟨Kf, hKf0, hKf⟩ := fe_bound hRH
  obtain ⟨C32, hC32⟩ := LogDerivZetaBdd_of_Re_ge_three_halves
  have hC320 : 0 ≤ C32 := (norm_nonneg _).trans (hC32 2 (by norm_num))
  have hKL : 0 ≤ KL := by
    unfold KL
    have : 0 < Real.log ((99 / 100 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (99 / 100) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
    positivity
  set cB := Real.log 3604 / Real.log 6 + 2 with hcB
  have hcB0 : 0 ≤ cB := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3604 by norm_num)
    have := Real.log_pos (show (1 : ℝ) < 6 by norm_num); positivity
  set cH := C32 + 4 * KL * cB + 8 * A * (64 * A + 4) with hcH
  have hcH0 : 0 ≤ cH := by positivity
  have hpi := Real.pi_pos
  refine ⟨36 * KΛ / π + (4 + 64 / π) + ‖-deriv riemannZeta 0 / riemannZeta 0‖ +
    27 / π * (cH + 4 * Kf) + 20 / π * ML, 5, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log X with hLdef
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; linarith
  obtain ⟨T, hT1, hT2, hgap⟩ := exists_good_T hRH A hA (X ^ 3) (by linarith)
  set δ := 1 / (4 * (4 * A * Real.log (X ^ 3 + 4) + 1))
  have hδ0 : 0 < δ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X ^ 3 + 4 by linarith); positivity
  have hT3 : 3 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set MH := C32 + KL * Real.log (Bu T) + 2 * A * Real.log (T + 3) / δ with hMHdef
  have hH0 : ∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH := by
    intro σ h1 h2
    constructor
    · have := horiz_bound hRH C32 hC32 A hA T δ (by rw [abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => (hgap ρ hρ a b).1) σ h1 h2
      rw [abs_of_pos hT0] at this; exact this
    · have := horiz_bound hRH C32 hC32 A hA (-T) δ (by rw [abs_neg, abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => by rw [sub_neg_eq_add]; exact (hgap ρ hρ a b).2) σ h1 h2
      have e1 : Bu (-T) = Bu T := by simp [Bu]
      rw [e1, abs_neg, abs_of_pos hT0] at this; exact this
  have hgapT : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T := by
    intro ρ hρ a b
    obtain ⟨g1, g2⟩ := hgap ρ hρ a b
    constructor
    · intro h; rw [h, sub_self, abs_zero] at g1; linarith
    · intro h; rw [h, neg_add_cancel, abs_zero] at g2; linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := log_bounds2 X T X hX hT1 hT2 le_rfl (by linarith)
  rw [← hLdef] at b1 b2 b3 b4 b5
  -- the bound on `MH`
  have hMH : MH ≤ cH * L ^ 2 := by
    have hBu := log_Bu_le T (by rw [abs_of_pos hT0]; exact hT3)
    rw [abs_of_pos hT0] at hBu
    have hδinv : 1 / δ ≤ (64 * A + 4) * L := by
      simp only [δ, one_div_one_div]; nlinarith
    have hLL : L ≤ L ^ 2 := by nlinarith
    have h1 : KL * Real.log (Bu T) ≤ 4 * KL * cB * L ^ 2 := by
      have : Real.log (Bu T) ≤ cB * (4 * L) := hBu.trans (by gcongr)
      calc KL * Real.log (Bu T) ≤ KL * (cB * (4 * L)) := by gcongr
        _ = 4 * KL * cB * L := by ring
        _ ≤ 4 * KL * cB * L ^ 2 := by gcongr
    have h2 : 2 * A * Real.log (T + 3) / δ ≤ 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [div_eq_mul_one_div]
      have hl0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      calc 2 * A * Real.log (T + 3) * (1 / δ) ≤ 2 * A * (4 * L) * ((64 * A + 4) * L) := by
            gcongr
        _ = 8 * A * (64 * A + 4) * L ^ 2 := by ring
    have h3 : C32 ≤ C32 * L ^ 2 := le_mul_of_one_le_right hC320 (by nlinarith)
    have e : cH * L ^ 2 = C32 * L ^ 2 + 4 * KL * cB * L ^ 2 + 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [hcH]; ring
    rw [hMHdef, e]
    linarith
  -- the horizontal bound on `[-1, 2]`
  set MH' := MH + Kf * Real.log (T + 2) with hMH'def
  have hlogT2 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hH0 1 (by norm_num) (by norm_num)).1
  have hH : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH' ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH' := by
    intro σ h1 h2
    have hKl : 0 ≤ Kf * Real.log (T + 2) := by positivity
    rcases le_or_gt (1 / 10) σ with hσ | hσ
    · obtain ⟨a1, a2⟩ := hH0 σ hσ h2
      exact ⟨by linarith, by linarith⟩
    · obtain ⟨a1, a2⟩ := hH0 (1 - σ) (by linarith) (by linarith)
      constructor
      · have him : ((σ : ℂ) + (T : ℂ) * I).im = T := by simp
        have hre : ((σ : ℂ) + (T : ℂ) * I).re = σ := by simp
        have hw := hKf ((σ : ℂ) + (T : ℂ) * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
          (by rw [him, abs_of_pos hT0]; linarith)
        rw [him, abs_of_pos hT0, logDeriv_apply, logDeriv_apply] at hw
        have e : (1 : ℂ) - ((σ : ℂ) + (T : ℂ) * I) = (((1 - σ : ℝ)) : ℂ) + ((-T : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [e] at hw
        linarith
      · have him : ((σ : ℂ) + ((-T : ℝ) : ℂ) * I).im = -T := by simp
        have hre : ((σ : ℂ) + ((-T : ℝ) : ℂ) * I).re = σ := by simp
        have hw := hKf ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) (by rw [hre]; linarith) (by rw [hre]; linarith)
          (by rw [him, abs_neg, abs_of_pos hT0]; linarith)
        rw [him, abs_neg, abs_of_pos hT0, logDeriv_apply, logDeriv_apply] at hw
        have e : (1 : ℂ) - ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) = (((1 - σ : ℝ)) : ℂ) + (T : ℂ) * I := by
          push_cast; ring
        rw [e] at hw
        linarith
  have hMH' : MH' ≤ (cH + 4 * Kf) * L ^ 2 := by
    have h1 : Real.log (T + 2) ≤ 4 * L := le_trans (Real.log_le_log (by linarith) (by linarith)) b2
    have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have : Kf * Real.log (T + 2) ≤ 4 * Kf * L ^ 2 := by
      calc Kf * Real.log (T + 2) ≤ Kf * (4 * L) := mul_le_mul_of_nonneg_left h1 hKf0
        _ = 4 * Kf * L := by ring
        _ ≤ 4 * Kf * L ^ 2 := mul_le_mul_of_nonneg_left hLL (by positivity)
    rw [hMH'def]; nlinarith only [hMH, this]
  refine ⟨T, hT1, hT2, fun y hy => ?_⟩
  have hy2 : 2 ≤ y := by linarith only [hy.1, hX]
  have hE := explicit_at_full hRH ML hML0 hML MH' T hT3 hgapT hH y hy2
  refine hE.trans ?_
  obtain ⟨c1, c2, c3, c4, c5⟩ := log_bounds2 X T y hX hT1 hT2 hy.1 hy.2
  rw [← hLdef] at c1 c2 c3 c4 c5
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  have hK := KΛ_nonneg
  have hP1 : KΛ * y ^ 2 * (y + 1) / (π * T) ≤ 36 * KΛ / π * L ^ 2 := by
    have hy2' : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
    have hy1' : y + 1 ≤ 4 * X := by linarith only [hy.2, hX]
    have h36 : y ^ 2 * (y + 1) ≤ 36 * T := by
      calc y ^ 2 * (y + 1) ≤ 9 * X ^ 2 * (4 * X) := by gcongr
        _ = 36 * X ^ 3 := by ring
        _ ≤ 36 * T := by linarith only [hT1]
    calc KΛ * y ^ 2 * (y + 1) / (π * T) = KΛ * (y ^ 2 * (y + 1)) / (π * T) := by ring
      _ ≤ KΛ * (36 * T) / (π * T) := by gcongr
      _ = 36 * KΛ / π := by field_simp
      _ ≤ 36 * KΛ / π * L ^ 2 := le_mul_of_one_le_right (by positivity) hL2
  have hP2 : 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π) ≤ (4 + 64 / π) * L ^ 2 := by
    have hl0 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith only [hy2])
    have hlT : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith only [hT0])
    have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h1 : 1 + 4 * Real.log (T + 1) / π ≤ 1 + 4 * (4 * L) / π := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c1 (by norm_num : (0 : ℝ) ≤ 4))
        hpi.le
      linarith
    calc 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π)
        ≤ 2 * (2 * L) * (1 + 4 * (4 * L) / π) :=
          mul_le_mul (mul_le_mul_of_nonneg_left c5 (by norm_num)) h1 (by positivity) (by positivity)
      _ = 4 * L + 64 / π * (L * L) := by ring
      _ ≤ 4 * L ^ 2 + 64 / π * L ^ 2 := by
          have : L * L = L ^ 2 := by ring
          rw [this]; gcongr
      _ = (4 + 64 / π) * L ^ 2 := by ring
  have hc0 : ‖-deriv riemannZeta 0 / riemannZeta 0‖ ≤ ‖-deriv riemannZeta 0 / riemannZeta 0‖ * L ^ 2 :=
    le_mul_of_one_le_right (norm_nonneg _) hL2
  have hMH'0 : 0 ≤ MH' := by positivity
  have hQ1 : MH' * y ^ 2 / T ≤ 9 * (cH + 4 * Kf) * L ^ 2 := by
    have h9 : y ^ 2 / T ≤ 9 := by
      rw [div_le_iff₀ hT0]
      have : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
      have hx2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
      linarith only [this, hx2, hT1]
    calc MH' * y ^ 2 / T = MH' * (y ^ 2 / T) := by ring
      _ ≤ ((cH + 4 * Kf) * L ^ 2) * 9 := mul_le_mul hMH' h9 (by positivity) (by positivity)
      _ = 9 * (cH + 4 * Kf) * L ^ 2 := by ring
  have hQ2 : ML * Real.log (T + 2) * y⁻¹ * (2 * Real.log (2 * (T / 1) + 1)) ≤ 40 * ML * L ^ 2 := by
    have h0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith only [hT0])
    have h1 : Real.log (T + 2) ≤ 4 * L := le_trans (Real.log_le_log (by linarith) (by linarith)) c2
    have h2 : Real.log (2 * (T / 1) + 1) ≤ 5 * L := by
      refine le_trans (Real.log_le_log (by positivity) ?_) c4
      have : T / 1 ≤ T / (1 / 10) := div_le_div_of_nonneg_left hT0.le (by norm_num) (by norm_num)
      linarith
    have h3 : 0 ≤ Real.log (2 * (T / 1) + 1) := Real.log_nonneg (by
      have : 0 ≤ T / 1 := by positivity
      linarith)
    have hyinv : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [hy2])
    calc ML * Real.log (T + 2) * y⁻¹ * (2 * Real.log (2 * (T / 1) + 1))
        ≤ ML * (4 * L) * 1 * (2 * (5 * L)) := by gcongr
      _ = 40 * ML * L ^ 2 := by ring
  have hQ : 1 / (2 * π) * (2 * (3 * (MH' * y ^ 2 / T)) +
        ML * Real.log (T + 2) * y⁻¹ * (2 * Real.log (2 * (T / 1) + 1))) ≤
      (27 / π * (cH + 4 * Kf) + 20 / π * ML) * L ^ 2 := by
    calc _ ≤ 1 / (2 * π) * (2 * (3 * (9 * (cH + 4 * Kf) * L ^ 2)) + 40 * ML * L ^ 2) := by gcongr
      _ = (27 / π * (cH + 4 * Kf) + 20 / π * ML) * L ^ 2 := by field_simp; ring
  have e : (36 * KΛ / π + (4 + 64 / π) + ‖-deriv riemannZeta 0 / riemannZeta 0‖ +
      27 / π * (cH + 4 * Kf) + 20 / π * ML) * L ^ 2 =
      36 * KΛ / π * L ^ 2 + (4 + 64 / π) * L ^ 2 + ‖-deriv riemannZeta 0 / riemannZeta 0‖ * L ^ 2 +
      (27 / π * (cH + 4 * Kf) + 20 / π * ML) * L ^ 2 := by ring
  rw [e]
  linarith

/-- **Selberg's mean value under RH, for every `1 ≤ h ≤ X`** (with `(log X)^4`) -/
theorem selbergK_of_RH (hRH : RiemannHypothesis) : E4.SelbergMeanValueK 4 := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  obtain ⟨C, X₁, hC⟩ := explicit_window_full hRH
  have hA0 := A_nonneg hA
  refine ⟨2 * (14 * 24 * (40 * A) ^ 2) + 8 * |C| ^ 2, max X₁ 5, fun X h hX hh hhX => ?_⟩
  have hX5 : 5 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := by linarith
  obtain ⟨hl1, -, -, -, -, -⟩ := log_bounds X (by linarith)
  obtain ⟨T, hT1', hT2', hwin⟩ := hC X (le_trans (le_max_left _ _) hX)
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX5 3; norm_num at this; linarith
  have hT1 : 1 ≤ T := by linarith
  set L := Real.log X with hLdef
  have h4 : 5 * X ^ 3 ≤ X ^ 4 := by
    have e : X ^ 4 = X * X ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hX5 (by positivity)
  have hl2 : Real.log (3 * T + 4) ≤ 4 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 3 * T + 4 by linarith) (show 3 * T + 4 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hl3 : 1 + Real.log (2 * T + 1) ≤ 5 * L := by
    have := Real.log_le_log (show (0 : ℝ) < 2 * T + 1 by linarith) (show 2 * T + 1 ≤ X ^ 4 by linarith)
    rw [Real.log_pow] at this; push_cast at this; linarith
  -- zero-sum part
  have hS := mean_square_SS hRH hA X h T (by linarith) (by linarith) hhX hT1
  have hB : 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) ≤ 40 * A * L ^ 2 := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    calc 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))
        ≤ 2 * A * (4 * L) * (5 * L) := by
          gcongr <;> assumption
      _ = 40 * A * L ^ 2 := by ring
  have hB0 : 0 ≤ 2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1)) := by
    have h1 : 0 ≤ Real.log (3 * T + 4) := Real.log_nonneg (by linarith)
    have h2 : 0 ≤ 1 + Real.log (2 * T + 1) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * T + 1 by linarith); linarith
    positivity
  have hS' : ∫ x in X..2 * X, ‖SS h T x‖ ^ 2 ≤ 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by
    refine hS.trans ?_
    have := pow_le_pow_left₀ hB0 hB 2
    calc 14 * h * X * (24 * (2 * A * Real.log (3 * T + 4) * (1 + Real.log (2 * T + 1))) ^ 2)
        ≤ 14 * h * X * (24 * (40 * A * L ^ 2) ^ 2) := by gcongr
      _ = 14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4 := by ring
  -- explicit-formula part
  set D : ℝ → ℂ := fun y => ((Chebyshev.psi y : ℝ) : ℂ) - y +
    ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) with hD
  set E := |C| * L ^ 2 with hEdef
  have hDb : ∀ y ∈ Set.Icc X (3 * X), ‖D y‖ ≤ E := by
    intro y hy
    refine (hwin y hy).trans ?_
    rw [hEdef]
    have : 0 ≤ L ^ 2 := by positivity
    have := le_abs_self C
    nlinarith
  -- the decomposition `ψ(x+h) - ψ(x) - h = D(x+h) - D(x) - S(x)`
  have hdec : ∀ x : ℝ, (((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ) =
      D (x + h) - D x - SS h T x := by
    intro x
    simp only [hD, SS, cc]
    have key : ∑ ρ ∈ Z (-T) T, ((x + h : ℝ) : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) -
        ∑ ρ ∈ Z (-T) T, (x : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
        ∑ ρ ∈ Z (-T) T, (((x + h : ℝ) : ℂ) ^ ρ - (x : ℂ) ^ ρ) / ρ * (riemannZeta.order ρ : ℂ) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro ρ _; ring
    have e := Complex.ofReal_add x h
    rw [Complex.ofReal_sub, Complex.ofReal_sub]
    linear_combination e - key
  -- pointwise bound
  have hE0 : 0 ≤ E := by rw [hEdef]; positivity
  have hpt : ∀ x ∈ Set.Icc X (2 * X), (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2 ≤
      2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2 := by
    intro x hx
    have h1 : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| ≤ ‖SS h T x‖ + 2 * E := by
      have hn : |Chebyshev.psi (x + h) - Chebyshev.psi x - h| =
          ‖(((Chebyshev.psi (x + h) - Chebyshev.psi x - h : ℝ)) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hn, hdec x]
      have hDa := hDb (x + h) ⟨by linarith [hx.1], by linarith [hx.2]⟩
      have hDb' := hDb x ⟨hx.1, by linarith [hx.2]⟩
      calc ‖D (x + h) - D x - SS h T x‖ ≤ ‖D (x + h)‖ + ‖D x‖ + ‖SS h T x‖ := by
            refine (norm_sub_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
        _ ≤ E + E + ‖SS h T x‖ := by gcongr
        _ = ‖SS h T x‖ + 2 * E := by ring
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [sq_nonneg (‖SS h T x‖ - 2 * E)]
  have hXX : X ≤ 2 * X := by linarith
  have hcont : ContinuousOn (fun x => 2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) (Set.uIcc X (2 * X)) := by
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact (continuousOn_const.mul (this.norm.pow 2)).add continuousOn_const
  have hf : IntervalIntegrable (fun x => (Chebyshev.psi (x + h) - Chebyshev.psi x - h) ^ 2)
      volume X (2 * X) := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hXX]
    exact E4.integrableOn_sq_psi h (by linarith) X (2 * X) hX0.le
  have hg := hcont.intervalIntegrable (μ := volume)
  have hmono := intervalIntegral.integral_mono_on hXX hf hg hpt
  have hSint : IntervalIntegrable (fun x => ‖SS h T x‖ ^ 2) volume X (2 * X) := by
    apply ContinuousOn.intervalIntegrable
    have : ContinuousOn (SS h T) (Set.uIcc X (2 * X)) := by
      unfold SS
      apply continuousOn_finsetSum; intro ρ _
      exact (contOn_cc h X (by linarith) hX0 ρ).mul continuousOn_const
    exact this.norm.pow 2
  have hgint : ∫ x in X..2 * X, (2 * ‖SS h T x‖ ^ 2 + 8 * E ^ 2) =
      2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * E ^ 2 * X := by
    rw [intervalIntegral.integral_add (hSint.const_mul 2) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  rw [hgint] at hmono
  refine hmono.trans ?_
  have hL0 : 0 ≤ L := by linarith
  have hE2 : E ^ 2 = |C| ^ 2 * 1 * L ^ 4 := by
    rw [hEdef, mul_pow]; ring
  rw [hE2]
  have hK0 : 0 ≤ 14 * 24 * (40 * A) ^ 2 := by positivity
  calc 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) + 8 * (|C| ^ 2 * 1 * L ^ 4) * X
      ≤ 2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) + 8 * (|C| ^ 2 * h * L ^ 4) * X := by
        have t1 : 2 * (∫ x in X..2 * X, ‖SS h T x‖ ^ 2) ≤
            2 * (14 * 24 * (40 * A) ^ 2 * h * X * L ^ 4) := by linarith [hS']
        have t2 : 8 * (|C| ^ 2 * 1 * L ^ 4) * X ≤ 8 * (|C| ^ 2 * h * L ^ 4) * X := by
          gcongr
        linarith
    _ = (2 * (14 * 24 * (40 * A) ^ 2) + 8 * |C| ^ 2) * h * X * L ^ 4 := by ring


open Classical in
/-- **Corollary 6.7(ii) under RH, the full range**: for every `c ∈ (0, 1/4]` and `ε > 0`,
`#{n ≤ X : f(n) > c log₂ n} ≤ A X^{1-2c+ε}` for large `X`. -/
theorem exceptional_full_of_RH (hRH : RiemannHypothesis) (c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 4)
    (ε : ℝ) (hε : 0 < ε) : ∃ A X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
      ((((Finset.range (⌊X⌋₊ + 1)).filter (E4.Exc c)).card : ℕ) : ℝ) ≤ A * X ^ (1 - 2 * c + ε) :=
  E4.exceptional_cL 4 0 le_rfl ((selbergK_of_RH hRH).toR 0) c (by linarith) hc ε hε

/-- **Theorem 6.9 under RH, every window exponent `ϑ ∈ (0, 1/2]`** -/
theorem many_primes_full_of_RH (hRH : RiemannHypothesis) (lam ϑ : ℝ) (hϑ : 0 < ϑ) (hϑ2 : ϑ ≤ 1 / 2)
    (ha0 : 0 < (lam - ϑ / 2) / (1 - ϑ)) (ha1 : (lam - ϑ / 2) / (1 - ϑ) ≤ 1 / 2)
    (hcon : 1 - 2 * ϑ < (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ))) (ε : ℝ) (hε : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
      X ^ (ϑ + (1 - ϑ) * E4.H2 ((lam - ϑ / 2) / (1 - ϑ)) - ε) ≤
        ((((Finset.range ⌊X⌋₊).filter (fun p => p.Prime ∧ (E4.wt p : ℝ) ≤ lam * logb 2 X)).card
          : ℕ) : ℝ) :=
  E4.many_primes_few_ones 4 0 le_rfl ((selbergK_of_RH hRH).toR 0) lam ϑ hϑ hϑ2 ha0 ha1 hcon ε hε

/-- **Theorem 6.8 under RH** (with `(log X)^4`): uniformly in `k ≥ 0`,
`E_k(X) = #{2 ≤ n ≤ X : f(n) > k} ≤ C X (log X)^4 2^{-k}`. -/
theorem gaps_full_of_RH (hRH : RiemannHypothesis) :
    ∃ C X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ k : ℕ, (E4.Ek k X : ℝ) ≤ C * X * Real.log X ^ 4 / 2 ^ k := by
  apply E4.gaps_of_mv 4 le_rfl (selbergK_of_RH hRH)
  obtain ⟨n₀, h⟩ := growing_rh_of_RH_02369 hRH
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  obtain ⟨p, hp, -, hpn, hw⟩ := h n (le_trans (le_max_left _ _) hn)
  refine ⟨p, hp, hpn, hw.trans ?_⟩
  have : 0 ≤ logb 2 (n : ℝ) := Real.logb_nonneg one_lt_two (by
    have : 1 ≤ n := le_trans (le_max_right _ _) hn
    exact_mod_cast this)
  nlinarith

end

end E4RH
