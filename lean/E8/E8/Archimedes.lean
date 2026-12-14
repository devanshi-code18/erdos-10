import E8.ConductorEnergy
import Mathlib.Analysis.Fourier.LpSpace

/-!
# The two smooth kernels in growing.tex, lines 18–22

The constants below are absolute and do not depend on the imaginary part of `ρ`.
For the zero kernel we use `0 ≤ ρ.re ≤ 1`, the range needed in the paper.
-/

namespace E8.Archimedes

open MeasureTheory SchwartzMap FourierTransform
open scoped SchwartzMap ContDiff FourierTransform

set_option autoImplicit false

/-- The smooth cutoff assumptions used by these estimates. The plateau is not needed. -/
structure Cutoff where
  w : ℝ → ℝ
  smooth : ContDiff ℝ ∞ w
  nonneg : ∀ x, 0 ≤ w x
  le_one : ∀ x, w x ≤ 1
  zero_off : ∀ x, x ∉ Set.Icc (1 / 2 : ℝ) 3 → w x = 0

/-- The support interval on the physical side, before the Fourier transform. -/
noncomputable def inputWindow (Y : ℝ) : Set ℝ := Set.Icc (Y / 2) (3 * Y)

/-- Physical-side kernel of the main term. -/
noncomputable def mainInput (w : Cutoff) (Y : ℝ) (t : ℝ) : ℂ := (w.w (t / Y) : ℂ)

/-- Physical-side kernel of a zero term. The complex power is the usual one. -/
noncomputable def zeroInput (w : Cutoff) (Y : ℝ) (ρ : ℂ) (t : ℝ) : ℂ :=
  mainInput w Y t * (t : ℂ) ^ (ρ - 1)

/-- The positive-sign Fourier integral with the paper's normalization. -/
noncomputable def plusFourier (f : ℝ → ℂ) (β : ℝ) : ℂ :=
  ∫ t : ℝ, f t * E5.ee (β * t)

/-- `I(β) = ∫ w(t/Y)e(βt) dt`. -/
noncomputable def I (w : Cutoff) (Y : ℝ) : ℝ → ℂ := plusFourier (mainInput w Y)

/-- `Fρ(β) = ∫ w(t/Y)t^(ρ-1)e(βt) dt`. -/
noncomputable def Fρ (w : Cutoff) (Y : ℝ) (ρ : ℂ) : ℝ → ℂ := plusFourier (zeroInput w Y ρ)

theorem mainInput_zero_off (w : Cutoff) {Y : ℝ} (hY : 0 < Y) {t : ℝ} (ht : t ∉ inputWindow Y) :
    mainInput w Y t = 0 := by
  unfold mainInput
  rw [w.zero_off _ ?_, Complex.ofReal_zero]
  intro h
  apply ht
  refine ⟨?_, ?_⟩
  · have ht' := (le_div_iff₀ hY).mp h.1
    linarith
  · exact (div_le_iff₀ hY).mp h.2

theorem zeroInput_zero_off (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) {t : ℝ}
    (ht : t ∉ inputWindow Y) : zeroInput w Y ρ t = 0 := by
  simp [zeroInput, mainInput_zero_off w hY ht]

theorem mainInput_smooth (w : Cutoff) (Y : ℝ) : ContDiff ℝ ∞ (mainInput w Y) := by
  exact Complex.ofRealCLM.contDiff.comp (w.smooth.comp (contDiff_id.div_const Y))

theorem mainInput_compactSupport (w : Cutoff) {Y : ℝ} (hY : 0 < Y) : HasCompactSupport (mainInput w Y) :=
  HasCompactSupport.intro isCompact_Icc (fun _ ht => mainInput_zero_off w hY ht)

theorem zeroInput_compactSupport (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) :
    HasCompactSupport (zeroInput w Y ρ) :=
  HasCompactSupport.intro isCompact_Icc (fun _ ht => zeroInput_zero_off w hY ρ ht)

/-- Positivity of `t` makes the power smooth on the support. At nonpositive `t`
the whole product vanishes on a neighborhood, even when the power is singular. -/
theorem zeroInput_smooth (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) :
    ContDiff ℝ ∞ (zeroInput w Y ρ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : 0 < t
  · have hpow : ContDiffAt ℝ ∞ (fun x : ℝ => (x : ℂ) ^ (ρ - 1)) t := by
      have hlog : ContDiffAt ℝ ∞ (fun x : ℝ => (Real.log x : ℂ)) t :=
        Complex.ofRealCLM.contDiff.contDiffAt.comp t (Real.contDiffAt_log.mpr ht.ne')
      have hexp : ContDiffAt ℝ ∞ (fun x : ℝ => Complex.exp ((Real.log x : ℂ) * (ρ - 1))) t :=
        (hlog.mul contDiffAt_const).cexp
      apply hexp.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds ht] with x hx
      change 0 < x at hx
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), Complex.ofReal_log hx.le]
    exact (mainInput_smooth w Y).contDiffAt.mul hpow
  · have hnear : t < Y / 2 := by linarith
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hnear] with x hx
    apply zeroInput_zero_off w hY ρ
    intro hx'
    exact (not_lt_of_ge hx'.1) hx

/-- The positive-sign kernel matches Mathlib's inverse Fourier integral, pointwise. -/
theorem plusFourier_eq_fourierInv (f : ℝ → ℂ) : plusFourier f = 𝓕⁻ f := by
  funext β
  rw [plusFourier, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  simp only [E5.ee, smul_eq_mul]
  push_cast
  rw [mul_comm (f t)]
  congr 2
  ring

/-- Convert a smooth compactly supported kernel to a Schwartz map, use the
pointwise Fourier integral identity and Plancherel, then return to ordinary
Lebesgue integrals. No abstract Fourier-representative hypothesis is needed. -/
theorem plusFourier_plancherel {f : ℝ → ℂ} (hs : HasCompactSupport f) (hd : ContDiff ℝ ∞ f) :
    Continuous (plusFourier f) ∧ Integrable (fun β => ‖plusFourier f β‖ ^ 2) volume ∧
      (∫ β : ℝ, ‖plusFourier f β‖ ^ 2) = ∫ t : ℝ, ‖f t‖ ^ 2 := by
  let s := hs.toSchwartzMap hd
  have heq : plusFourier f = ((𝓕⁻ s : 𝓢(ℝ, ℂ)) : ℝ → ℂ) := by
    rw [plusFourier_eq_fourierInv, SchwartzMap.fourierInv_coe]
    rfl
  rw [heq]
  refine ⟨(𝓕⁻ s).continuous, ?_, ?_⟩
  · exact (memLp_two_iff_integrable_sq_norm (𝓕⁻ s).continuous.aestronglyMeasurable).mp ((𝓕⁻ s).memLp 2 volume)
  · have h := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ s)
    rw [fourier_fourierInv_eq] at h
    exact h.symm

private theorem integral_sq_le_of_input_support {f : ℝ → ℂ} {Y B : ℝ} (hY : 0 < Y)
    (hf : Continuous f) (hout : ∀ t, t ∉ inputWindow Y → f t = 0)
    (hb : ∀ t ∈ inputWindow Y, ‖f t‖ ≤ B) :
    (∫ t : ℝ, ‖f t‖ ^ 2) ≤ (5 / 2) * Y * B ^ 2 := by
  have hmeasure : volume (inputWindow Y) ≠ ⊤ := isCompact_Icc.measure_lt_top.ne
  have hEq : (inputWindow Y).indicator (fun t => ‖f t‖ ^ 2) = fun t => ‖f t‖ ^ 2 := by
    funext t
    by_cases ht : t ∈ inputWindow Y
    · simp [ht]
    · simp [ht, hout _ ht]
  rw [← hEq, integral_indicator (show MeasurableSet (inputWindow Y) from measurableSet_Icc)]
  calc
    _ ≤ ∫ _t in inputWindow Y, B ^ 2 := by
      apply integral_mono_ae
      · exact (hf.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
      · exact integrableOn_const hmeasure
      · filter_upwards [ae_restrict_mem (μ := volume) (s := inputWindow Y) measurableSet_Icc] with t ht
        exact pow_le_pow_left₀ (norm_nonneg _) (hb t ht) _
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, inputWindow, Real.volume_real_Icc_of_le (by linarith)]
      ring

theorem mainInput_integral_sq_le (w : Cutoff) {Y : ℝ} (hY : 0 < Y) :
    (∫ t : ℝ, ‖mainInput w Y t‖ ^ 2) ≤ (5 / 2) * Y := by
  have h := integral_sq_le_of_input_support (B := 1) hY
    (mainInput_smooth w Y).continuous (fun _ ht => mainInput_zero_off w hY ht) (fun t _ => ?_)
  · simpa using h
  · simpa [mainInput, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)] using w.le_one (t / Y)

theorem zeroInput_integral_sq_le (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ)
    (hσ0 : 0 ≤ ρ.re) (hσ1 : ρ.re ≤ 1) :
    (∫ t : ℝ, ‖zeroInput w Y ρ t‖ ^ 2) ≤ 10 * Y ^ (2 * ρ.re - 1) := by
  have hb (t : ℝ) (ht : t ∈ inputWindow Y) : ‖zeroInput w Y ρ t‖ ≤ 2 * Y ^ (ρ.re - 1) := by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht.1
    unfold zeroInput mainInput
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (w.nonneg _),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0, Complex.sub_re, Complex.one_re]
    have hlower : Y ^ (ρ.re - 1) / (2 : ℝ) ^ (ρ.re - 1) ≤ 2 * Y ^ (ρ.re - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hpow : (2 : ℝ) ^ (-(ρ.re - 1)) ≤ 2 := by
        calc
          _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = _ := Real.rpow_one _
      calc
        _ ≤ Y ^ (ρ.re - 1) * 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = _ := mul_comm _ _
    calc
      _ ≤ t ^ (ρ.re - 1) := by simpa using mul_le_mul_of_nonneg_right (w.le_one (t / Y)) (by positivity : 0 ≤ t ^ (ρ.re - 1))
      _ ≤ (Y / 2) ^ (ρ.re - 1) := Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
      _ ≤ _ := by rw [Real.div_rpow hY.le (by norm_num)]; exact hlower
  refine (integral_sq_le_of_input_support hY (zeroInput_smooth w hY ρ).continuous
    (fun _ ht => zeroInput_zero_off w hY ρ ht) hb).trans_eq ?_
  rw [mul_pow, ← Real.rpow_mul_natCast hY.le]
  have hpow : Y * Y ^ ((ρ.re - 1) * (2 : ℕ) : ℝ) = Y ^ (2 * ρ.re - 1) := by
    calc
      _ = Y ^ (1 : ℝ) * Y ^ ((ρ.re - 1) * (2 : ℕ) : ℝ) := by rw [Real.rpow_one]
      _ = Y ^ (1 + (ρ.re - 1) * (2 : ℕ) : ℝ) := (Real.rpow_add hY _ _).symm
      _ = _ := by congr 1; norm_num; ring
  rw [show (5 / 2 : ℝ) * Y * (2 ^ (2 : ℕ) * Y ^ ((ρ.re - 1) * (2 : ℕ) : ℝ)) =
    10 * (Y * Y ^ ((ρ.re - 1) * (2 : ℕ) : ℝ)) by ring, hpow]

/-- The paper's main-kernel Plancherel bound, in the conductor-energy interface. -/
theorem I_kernelL2 (w : Cutoff) {Y : ℝ} (hY : 0 < Y) :
    ConductorEnergy.KernelL2 (I w Y) ((5 / 2) * Y) := by
  obtain ⟨hc, hi, he⟩ := plusFourier_plancherel (mainInput_compactSupport w hY) (mainInput_smooth w Y)
  exact ⟨hc.aestronglyMeasurable, hi, he.le.trans (mainInput_integral_sq_le w hY)⟩

/-- The paper's zero-kernel Plancherel bound, uniform in the zero's height. -/
theorem Fρ_kernelL2 (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) (hσ0 : 0 ≤ ρ.re) (hσ1 : ρ.re ≤ 1) :
    ConductorEnergy.KernelL2 (Fρ w Y ρ) (10 * Y ^ (2 * ρ.re - 1)) := by
  obtain ⟨hc, hi, he⟩ := plusFourier_plancherel (zeroInput_compactSupport w hY ρ) (zeroInput_smooth w hY ρ)
  exact ⟨hc.aestronglyMeasurable, hi, he.le.trans (zeroInput_integral_sq_le w hY ρ hσ0 hσ1)⟩

/-- The actual Fourier integral is unchanged on restricting to the physical support. -/
theorem plusFourier_eq_integral_window {f : ℝ → ℂ} {Y : ℝ}
    (hout : ∀ t, t ∉ inputWindow Y → f t = 0) (β : ℝ) :
    plusFourier f β = ∫ t in inputWindow Y, f t * E5.ee (β * t) := by
  unfold plusFourier
  rw [← integral_indicator (show MeasurableSet (inputWindow Y) from measurableSet_Icc)]
  apply integral_congr_ae
  apply ae_of_all
  intro t
  by_cases ht : t ∈ inputWindow Y
  · simp [ht]
  · simp [ht, hout _ ht]

/-- The two formulas in the paper as integrals over their common compact support. -/
theorem I_eq_integral_window (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (β : ℝ) :
    I w Y β = ∫ t in inputWindow Y, mainInput w Y t * E5.ee (β * t) :=
  plusFourier_eq_integral_window (fun _ ht => mainInput_zero_off w hY ht) β

theorem Fρ_eq_integral_window (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) (β : ℝ) :
    Fρ w Y ρ β = ∫ t in inputWindow Y, zeroInput w Y ρ t * E5.ee (β * t) :=
  plusFourier_eq_integral_window (fun _ ht => zeroInput_zero_off w hY ρ ht) β

end E8.Archimedes
