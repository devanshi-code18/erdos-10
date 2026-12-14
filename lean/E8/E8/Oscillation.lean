import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-! # Oscillation of the scaled phase in the growing-budget argument

The carrier is exactly `exp(i(γ log t + B t))`, where the paper takes `B = 2πYβ`.
All amplitude regularity and endpoint hypotheses are parameters of the theorems.
-/

namespace E8.Oscillation

open Set MeasureTheory
open scoped Interval

noncomputable def phase (γ B t : ℝ) : ℝ := γ * Real.log t + B * t
noncomputable def slope (γ B t : ℝ) : ℝ := B + γ / t
noncomputable def slope₁ (γ t : ℝ) : ℝ := -(γ / t ^ 2)
noncomputable def slope₂ (γ t : ℝ) : ℝ := (2 * γ) / t ^ 3
noncomputable def carrier (γ B t : ℝ) : ℂ := Complex.exp ((phase γ B t : ℂ) * Complex.I)
noncomputable def inverseSlope (γ B t : ℝ) : ℝ := (slope γ B t)⁻¹
noncomputable def inverseSlope₁ (γ B t : ℝ) : ℝ := -slope₁ γ t * inverseSlope γ B t ^ 2
noncomputable def inverseSlope₂ (γ B t : ℝ) : ℝ :=
  -slope₂ γ t * inverseSlope γ B t ^ 2 + 2 * (slope₁ γ t) ^ 2 * inverseSlope γ B t ^ 3

/-- The actual scaled interval integral, with a general real amplitude. -/
noncomputable def phaseIntegral (γ B : ℝ) (A : ℝ → ℝ) (a b : ℝ) : ℂ :=
  ∫ t : ℝ in a..b, (A t : ℂ) * carrier γ B t

lemma phase_hasDerivAt (γ B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (phase γ B) (slope γ B t) t := by
  change HasDerivAt (fun x : ℝ => γ * Real.log x + B * x) (B + γ / t) t
  convert ((Real.hasDerivAt_log ht).const_mul γ).add ((hasDerivAt_id t).const_mul B) using 1 <;>
    first | rfl | simp [div_eq_mul_inv, add_comm]

lemma slope_hasDerivAt (γ B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (slope γ B) (slope₁ γ t) t := by
  unfold slope slope₁
  convert (((hasDerivAt_id t).inv ht).const_mul γ).const_add B using 1
  · ext x; simp [div_eq_mul_inv]
  · simp [div_eq_mul_inv]

lemma slope₁_hasDerivAt (γ : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (slope₁ γ) (slope₂ γ t) t := by
  unfold slope₁ slope₂
  convert (((hasDerivAt_id t).pow 2).inv (pow_ne_zero 2 ht)).const_mul (-γ) using 1
  · ext x; simp [div_eq_mul_inv]
  · simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp [ht]

lemma carrier_hasDerivAt (γ B : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (carrier γ B) (carrier γ B t * ((slope γ B t : ℂ) * Complex.I)) t :=
  (((phase_hasDerivAt γ B ht).ofReal_comp).mul_const Complex.I).cexp

lemma norm_carrier (γ B t : ℝ) : ‖carrier γ B t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

lemma inverseSlope_hasDerivAt (γ B : ℝ) {t : ℝ} (ht : t ≠ 0) (hg : slope γ B t ≠ 0) :
    HasDerivAt (inverseSlope γ B) (inverseSlope₁ γ B t) t := by
  change HasDerivAt ((slope γ B)⁻¹) (-slope₁ γ t * ((slope γ B t)⁻¹)^2) t
  simpa only [div_eq_mul_inv, inv_pow, neg_mul] using (slope_hasDerivAt γ B ht).inv hg

lemma inverseSlope₁_hasDerivAt (γ B : ℝ) {t : ℝ} (ht : t ≠ 0) (hg : slope γ B t ≠ 0) :
    HasDerivAt (inverseSlope₁ γ B) (inverseSlope₂ γ B t) t := by
  unfold inverseSlope₁ inverseSlope₂
  convert (slope₁_hasDerivAt γ ht).neg.mul ((inverseSlope_hasDerivAt γ B ht hg).pow 2) using 1
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, inverseSlope₁, Pi.pow_apply, Pi.neg_apply]
  ring

lemma slope_continuousOn (γ B : ℝ) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (slope γ B) (Icc a b) :=
  fun _ ht => (slope_hasDerivAt γ B (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt

lemma inverseSlope₂_continuousOn (γ B : ℝ) {a b : ℝ} (ha : 0 < a)
    (hg : ∀ t ∈ Icc a b, slope γ B t ≠ 0) : ContinuousOn (inverseSlope₂ γ B) (Icc a b) := by
  have hr : ContinuousOn (inverseSlope γ B) (Icc a b) := fun t ht =>
    (inverseSlope_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht)).continuousAt.continuousWithinAt
  have hg₁ : ContinuousOn (slope₁ γ) (Icc a b) := fun t ht =>
    (slope₁_hasDerivAt γ (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt
  have hg₂ : ContinuousOn (slope₂ γ) (Icc a b) := by
    unfold slope₂
    exact continuousOn_const.div ((continuous_id.pow 3).continuousOn)
      (fun t ht => show t ^ 3 ≠ 0 from pow_ne_zero _ (ha.trans_le ht.1).ne')
  exact (hg₂.neg.mul (hr.pow 2)).add ((continuousOn_const.mul (hg₁.pow 2)).mul (hr.pow 3))

/-- Integration by parts for the actual nonstationary phase, including both endpoint terms. -/
theorem phase_integral_ibp (γ B : ℝ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {A D : ℝ → ℝ} (hA : ∀ t ∈ Icc a b, HasDerivAt A (D t) t)
    (hD : ContinuousOn D (Icc a b)) (hg : ∀ t ∈ Icc a b, slope γ B t ≠ 0) :
    phaseIntegral γ B A a b =
      ((A b * inverseSlope γ B b : ℝ) : ℂ) * (-Complex.I) * carrier γ B b -
      ((A a * inverseSlope γ B a : ℝ) : ℂ) * (-Complex.I) * carrier γ B a -
      (-Complex.I) * phaseIntegral γ B
        (fun t => D t * inverseSlope γ B t + A t * inverseSlope₁ γ B t) a b := by
  let r := inverseSlope γ B
  let r₁ := inverseSlope₁ γ B
  let U : ℝ → ℂ := fun t => ((A t * r t : ℝ) : ℂ) * (-Complex.I)
  let U₁ : ℝ → ℂ := fun t => ((D t * r t + A t * r₁ t : ℝ) : ℂ) * (-Complex.I)
  let E := carrier γ B
  let E₁ : ℝ → ℂ := fun t => E t * ((slope γ B t : ℂ) * Complex.I)
  have hr : ContinuousOn r (Icc a b) := fun t ht =>
    (inverseSlope_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht)).continuousAt.continuousWithinAt
  have hr₁ : ContinuousOn r₁ (Icc a b) := fun t ht =>
    (inverseSlope₁_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht)).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc a b) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hEc : ContinuousOn E (Icc a b) := fun t ht =>
    (carrier_hasDerivAt γ B (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt
  have hUc : ContinuousOn U₁ (Icc a b) := by
    exact (Complex.continuous_ofReal.comp_continuousOn ((hD.mul hr).add (hAc.mul hr₁))).mul continuousOn_const
  have hE₁c : ContinuousOn E₁ (Icc a b) :=
    hEc.mul ((Complex.continuous_ofReal.comp_continuousOn (slope_continuousOn γ B ha)).mul continuousOn_const)
  have hU (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt U (U₁ t) t :=
    (((hA t ht).mul (inverseSlope_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht))).ofReal_comp).mul_const _
  have hE (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt E (E₁ t) t :=
    carrier_hasDerivAt γ B (ha.trans_le ht.1).ne'
  have hh := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := a) (b := b)
    (by rwa [uIcc_of_le hab]) (by rwa [uIcc_of_le hab])
    ((show ContinuousOn U₁ (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
    ((show ContinuousOn E₁ (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable)
  have hLeft : (∫ t : ℝ in a..b, U t * E₁ t) = phaseIntegral γ B A a b := by
    unfold phaseIntegral
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hab]
    intro t ht
    dsimp [U, E₁, r, E]
    unfold inverseSlope
    push_cast
    have hz : (slope γ B t : ℂ) ≠ 0 := by exact_mod_cast hg t ht
    calc
      (A t : ℂ) * (↑(slope γ B t))⁻¹ * (-Complex.I) *
          (carrier γ B t * (↑(slope γ B t) * Complex.I)) =
          ((A t : ℂ) * carrier γ B t) * ((↑(slope γ B t))⁻¹ * ↑(slope γ B t)) *
            ((-Complex.I) * Complex.I) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hz, show (-Complex.I) * Complex.I = 1 by simp [Complex.I_mul_I] ]; ring
  have hRight : (∫ t : ℝ in a..b, U₁ t * E t) = (-Complex.I) *
      phaseIntegral γ B (fun t => D t * r t + A t * r₁ t) a b := by
    unfold phaseIntegral
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp [U₁, E]
    ring
  rw [hLeft, hRight] at hh
  exact hh

lemma norm_phaseIntegral_le (γ B : ℝ) {a b M : ℝ} (hab : a ≤ b) {A : ℝ → ℝ}
    (hA : ∀ t ∈ Icc a b, |A t| ≤ M) : ‖phaseIntegral γ B A a b‖ ≤ M * (b - a) := by
  unfold phaseIntegral
  rw [← abs_of_nonneg (sub_nonneg.mpr hab)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  have ht' : t ∈ Icc a b := by
    rw [← uIcc_of_le hab]
    exact uIoc_subset_uIcc ht
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_carrier, mul_one] using hA t ht'

/-- Uniform phase-derivative estimates on the support, when the linear term dominates. -/
lemma nonstationary_slopes {γ B t : ℝ} (ht : 1 / 2 ≤ t) (hγ : 4 * |γ| ≤ |B|) :
    |B| / 2 ≤ |slope γ B t| ∧ |slope₁ γ t| ≤ |B| ∧ |slope₂ γ t| ≤ 4 * |B| := by
  have ht0 : 0 < t := by linarith
  have h1 : |γ / t| ≤ 2 * |γ| := by
    rw [abs_div, abs_of_pos ht0, div_le_iff₀ ht0]
    nlinarith only [mul_le_mul_of_nonneg_left ht (abs_nonneg γ)]
  have h2 : |B| ≤ |slope γ B t| + |γ / t| := by
    simpa only [slope, add_sub_cancel_right] using abs_sub (slope γ B t) (γ / t)
  refine ⟨by linarith, ?_, ?_⟩
  · have ht2 : (1 / 4 : ℝ) ≤ t ^ 2 := by
      norm_num at *
      nlinarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 2]
    rw [slope₁, abs_neg, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity : 0 < t ^ 2)]
    nlinarith only [hγ, mul_le_mul_of_nonneg_left ht2 (abs_nonneg B)]
  · have ht3 : (1 / 8 : ℝ) ≤ t ^ 3 := by
      have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht 3
      norm_num at hp
      exact hp
    rw [slope₂, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < t ^ 3), div_le_iff₀ (by positivity : 0 < t ^ 3)]
    nlinarith only [hγ, mul_le_mul_of_nonneg_left ht3 (abs_nonneg B)]

lemma nonstationary_inverse_bounds {γ B t : ℝ} (ht : 1 / 2 ≤ t) (hγ : 4 * |γ| ≤ |B|) (hB : B ≠ 0) :
    |inverseSlope γ B t| ≤ 2 / |B| ∧ |inverseSlope₁ γ B t| ≤ 4 / |B| ∧
      |inverseSlope₂ γ B t| ≤ 32 / |B| := by
  obtain ⟨hg, hg1, hg2⟩ := nonstationary_slopes ht hγ
  have hB0 := abs_pos.mpr hB
  have h2 : 0 < 2 / |B| := by positivity
  have hr : |inverseSlope γ B t| ≤ 2 / |B| := by
    rw [inverseSlope, abs_inv, ← one_div]
    have h := one_div_le_one_div_of_le (show 0 < |B| / 2 by positivity) hg
    convert h using 1
    field_simp
  have hr1 : |inverseSlope₁ γ B t| ≤ 4 / |B| := by
    rw [inverseSlope₁, abs_mul, abs_neg, abs_pow]
    calc
      |slope₁ γ t| * |inverseSlope γ B t| ^ 2 ≤ |B| * (2 / |B|) ^ 2 := by
        exact mul_le_mul hg1 (pow_le_pow_left₀ (abs_nonneg _) hr _) (by positivity) hB0.le
      _ = _ := by field_simp; norm_num
  refine ⟨hr, hr1, ?_⟩
  calc
    |inverseSlope₂ γ B t| ≤ |slope₂ γ t| * |inverseSlope γ B t| ^ 2 +
        2 * |slope₁ γ t| ^ 2 * |inverseSlope γ B t| ^ 3 := by
      rw [inverseSlope₂]
      refine (abs_add_le _ _).trans_eq ?_
      simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ (4 * |B|) * (2 / |B|) ^ 2 + 2 * |B| ^ 2 * (2 / |B|) ^ 3 := by
      gcongr
    _ = _ := by field_simp; norm_num

/-- Amplitude regularity, endpoint vanishing, and a common sup norm on the bump support. -/
structure BumpJet (A D DD : ℝ → ℝ) (M : ℝ) : Prop where
  first : ∀ t ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt A (D t) t
  second : ∀ t ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt D (DD t) t
  secondContinuous : ContinuousOn DD (Icc (1 / 2 : ℝ) 3)
  endpoint : A (1 / 2) = 0 ∧ A 3 = 0 ∧ D (1 / 2) = 0 ∧ D 3 = 0
  bounded : ∀ t ∈ Icc (1 / 2 : ℝ) 3, |A t| ≤ M ∧ |D t| ≤ M ∧ |DD t| ≤ M

/-- Two integrations by parts with a generic nonstationary scale. The same identity
covers either the linear or the logarithmic term dominating the derivative. -/
theorem phase_integral_nonstationary_of_inverse (γ B : ℝ) {Q k₀ k₁ k₂ : ℝ}
    (hQ : 0 < Q) (_hk₀ : 0 ≤ k₀) (_hk₁ : 0 ≤ k₁) (_hk₂ : 0 ≤ k₂)
    (hg : ∀ t ∈ Icc (1 / 2 : ℝ) 3, slope γ B t ≠ 0)
    (hInv : ∀ t ∈ Icc (1 / 2 : ℝ) 3, |inverseSlope γ B t| ≤ k₀ / Q ∧
      |inverseSlope₁ γ B t| ≤ k₁ / Q ∧ |inverseSlope₂ γ B t| ≤ k₂ / Q)
    {A D DD : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hJ : BumpJet A D DD M) :
    ‖phaseIntegral γ B A (1 / 2) 3‖ ≤
      (5 / 2) * M * (k₀ ^ 2 + 3 * k₀ * k₁ + k₀ * k₂ + k₁ ^ 2) / Q ^ 2 := by
  let r := inverseSlope γ B
  let r₁ := inverseSlope₁ γ B
  let r₂ := inverseSlope₂ γ B
  let L : ℝ → ℝ := fun t => D t * r t + A t * r₁ t
  let L₁ : ℝ → ℝ := fun t => DD t * r t + 2 * D t * r₁ t + A t * r₂ t
  have h0 : ∀ t ∈ Icc (1 / 2 : ℝ) 3, t ≠ 0 := fun t ht => by linarith [ht.1]
  have hr : ∀ t ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt r (r₁ t) t := fun t ht =>
    inverseSlope_hasDerivAt γ B (h0 t ht) (hg t ht)
  have hr₁ : ∀ t ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt r₁ (r₂ t) t := fun t ht =>
    inverseSlope₁_hasDerivAt γ B (h0 t ht) (hg t ht)
  have hr₂c : ContinuousOn r₂ (Icc (1 / 2 : ℝ) 3) := inverseSlope₂_continuousOn γ B (by norm_num) hg
  have hrc : ContinuousOn r (Icc (1 / 2 : ℝ) 3) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hr₁c : ContinuousOn r₁ (Icc (1 / 2 : ℝ) 3) := fun t ht => (hr₁ t ht).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc (1 / 2 : ℝ) 3) := fun t ht => (hJ.first t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc (1 / 2 : ℝ) 3) := fun t ht => (hJ.second t ht).continuousAt.continuousWithinAt
  have hL : ∀ t ∈ Icc (1 / 2 : ℝ) 3, HasDerivAt L (L₁ t) t := by
    intro t ht
    convert ((hJ.second t ht).mul (hr t ht)).add ((hJ.first t ht).mul (hr₁ t ht)) using 1
    dsimp [L₁]
    ring
  have hL₁c : ContinuousOn L₁ (Icc (1 / 2 : ℝ) 3) :=
    ((hJ.secondContinuous.mul hrc).add ((continuousOn_const.mul hDc).mul hr₁c)).add (hAc.mul hr₂c)
  obtain ⟨e1, e2, e3, e4⟩ := hJ.endpoint
  have hL1 : L (1 / 2) = 0 := by dsimp only [L]; rw [e1, e3]; ring
  have hL3 : L 3 = 0 := by simp [L, e2, e4]
  have hfirst := phase_integral_ibp γ B (by norm_num) (by norm_num) hJ.first hDc hg
  have hsecond := phase_integral_ibp γ B (by norm_num) (by norm_num) hL hL₁c hg
  simp only [e1, e2, zero_mul, Complex.ofReal_zero, sub_self, zero_sub] at hfirst
  simp only [hL1, hL3, zero_mul, Complex.ofReal_zero, sub_self, zero_sub] at hsecond
  change phaseIntegral γ B A (1 / 2) 3 = -((-Complex.I) * phaseIntegral γ B L (1 / 2) 3) at hfirst
  rw [hfirst, hsecond]
  simp only [norm_neg, norm_mul, Complex.norm_I, one_mul]
  refine (norm_phaseIntegral_le γ B (by norm_num) (M := M * (k₀ ^ 2 + 3 * k₀ * k₁ + k₀ * k₂ + k₁ ^ 2) / Q ^ 2) ?_).trans_eq ?_
  · intro t ht
    obtain ⟨hA, hD, hDD⟩ := hJ.bounded t ht
    obtain ⟨hrb, hr₁b, hr₂b⟩ := hInv t ht
    have hLbound : |L t| ≤ (k₀ + k₁) * M / Q := by
      calc
        |L t| ≤ |D t| * |r t| + |A t| * |r₁ t| := by simpa only [L, abs_mul] using abs_add_le (D t * r t) (A t * r₁ t)
        _ ≤ M * (k₀ / Q) + M * (k₁ / Q) := by gcongr
        _ = _ := by ring
    have hL₁bound : |L₁ t| ≤ (k₀ + 2 * k₁ + k₂) * M / Q := by
      calc
        |L₁ t| ≤ (|DD t| * |r t| + 2 * |D t| * |r₁ t|) + |A t| * |r₂ t| := by
          dsimp [L₁]
          exact (abs_add_le _ _).trans (add_le_add
            (by simpa only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] using
              abs_add_le (DD t * r t) (2 * D t * r₁ t)) (by rw [abs_mul]))
        _ ≤ (M * (k₀ / Q) + 2 * M * (k₁ / Q)) + M * (k₂ / Q) := by gcongr
        _ = _ := by ring
    change |L₁ t * r t + L t * r₁ t| ≤ _
    calc
      |L₁ t * r t + L t * r₁ t| ≤ |L₁ t| * |r t| + |L t| * |r₁ t| := by
        simpa only [abs_mul] using abs_add_le (L₁ t * r t) (L t * r₁ t)
      _ ≤ ((k₀ + 2 * k₁ + k₂) * M / Q) * (k₀ / Q) + ((k₀ + k₁) * M / Q) * (k₁ / Q) := by gcongr
      _ = _ := by field_simp; ring
  · ring

lemma inverseSlope_abs_le {γ B t δ : ℝ} (hδ : 0 < δ) (hg : δ ≤ |slope γ B t|) :
    |inverseSlope γ B t| ≤ 1 / δ := by
  rw [inverseSlope, abs_inv, ← one_div]
  exact one_div_le_one_div_of_le hδ hg

set_option maxHeartbeats 1000000 in
/-- First-derivative bound on a lobe. The reciprocal derivative has one sign, so its
integral is controlled by two endpoint values rather than the size of `γ`. -/
theorem phase_integral_first_derivative (γ B : ℝ) (hγ : 0 ≤ γ)
    {a b δ M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hδ : 0 < δ) (hM : 0 ≤ M)
    {A D : ℝ → ℝ} (hA : ∀ t ∈ Icc a b, HasDerivAt A (D t) t)
    (hDc : ContinuousOn D (Icc a b))
    (hMbound : ∀ t ∈ Icc a b, |A t| ≤ M ∧ |D t| ≤ M)
    (hgδ : ∀ t ∈ Icc a b, δ ≤ |slope γ B t|) :
    ‖phaseIntegral γ B A a b‖ ≤ (M / δ) * (4 + (b - a)) := by
  let r := inverseSlope γ B
  let r₁ := inverseSlope₁ γ B
  let L : ℝ → ℝ := fun t => D t * r t + A t * r₁ t
  have hg : ∀ t ∈ Icc a b, slope γ B t ≠ 0 := by
    intro t ht he
    have hh := hgδ t ht
    rw [he, abs_zero] at hh
    linarith
  have hr (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt r (r₁ t) t :=
    inverseSlope_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht)
  have hrc : ContinuousOn r (Icc a b) := fun t ht => (hr t ht).continuousAt.continuousWithinAt
  have hr₁c : ContinuousOn r₁ (Icc a b) := fun t ht =>
    (inverseSlope₁_hasDerivAt γ B (ha.trans_le ht.1).ne' (hg t ht)).continuousAt.continuousWithinAt
  have hAc : ContinuousOn A (Icc a b) := fun t ht => (hA t ht).continuousAt.continuousWithinAt
  have hLc : ContinuousOn L (Icc a b) := (hDc.mul hrc).add (hAc.mul hr₁c)
  have hLAbs : ContinuousOn (fun t => |L t|) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact continuous_abs.comp_continuousOn hLc
  have hrI : IntervalIntegrable r₁ volume a b :=
    (show ContinuousOn r₁ (uIcc a b) by rwa [uIcc_of_le hab]).intervalIntegrable
  have hrPos (t : ℝ) (_ht : t ∈ Icc a b) : 0 ≤ r₁ t := by
    dsimp [r₁, inverseSlope₁, slope₁]
    rw [neg_neg]
    exact mul_nonneg (div_nonneg hγ (sq_nonneg t)) (sq_nonneg _)
  have hR (t : ℝ) (ht : t ∈ Icc a b) : |r t| ≤ 1 / δ := inverseSlope_abs_le hδ (hgδ t ht)
  have hVar : (∫ t in a..b, r₁ t) ≤ 2 / δ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hab]) hrI]
    calc
      r b - r a ≤ |r b| + |r a| := (le_abs_self _).trans (abs_sub _ _)
      _ ≤ 1 / δ + 1 / δ := add_le_add (hR b ⟨hab, le_rfl⟩) (hR a ⟨le_rfl, hab⟩)
      _ = _ := by ring
  have hRest : ‖phaseIntegral γ B L a b‖ ≤ M / δ * (b - a) + M * (2 / δ) := by
    unfold phaseIntegral
    refine (intervalIntegral.norm_integral_le_integral_norm hab).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_carrier, mul_one]
    have hK : ContinuousOn (fun t => M / δ + M * r₁ t) (uIcc a b) := by
      rw [uIcc_of_le hab]
      exact continuousOn_const.add (continuousOn_const.mul hr₁c)
    calc
      (∫ t in a..b, |L t|) ≤ ∫ t in a..b, M / δ + M * r₁ t := by
        apply intervalIntegral.integral_mono_on hab hLAbs.intervalIntegrable hK.intervalIntegrable
        intro t ht
        calc
          |L t| ≤ |D t| * |r t| + |A t| * r₁ t := by
            dsimp [L]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg (hrPos t ht)])
          _ ≤ M * (1 / δ) + M * r₁ t := add_le_add
            (mul_le_mul (hMbound t ht).2 (hR t ht) (abs_nonneg _) hM)
            (mul_le_mul_of_nonneg_right (hMbound t ht).1 (hrPos t ht))
          _ = _ := by ring
      _ ≤ M / δ * (b - a) + M * (2 / δ) := by
        rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable _ _) (hrI.const_mul M),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
        nlinarith only [mul_le_mul_of_nonneg_left hVar hM]
  have hEnd (t : ℝ) (ht : t ∈ Icc a b) :
      ‖((A t * r t : ℝ) : ℂ) * (-Complex.I) * carrier γ B t‖ ≤ M / δ := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_neg, Complex.norm_I,
      norm_carrier, mul_one]
    exact (mul_le_mul (hMbound t ht).1 (hR t ht) (abs_nonneg _) hM).trans_eq (by ring)
  rw [phase_integral_ibp γ B ha hab hA hDc hg]
  calc
    _ ≤ ‖((A b * r b : ℝ) : ℂ) * (-Complex.I) * carrier γ B b‖ +
        ‖((A a * r a : ℝ) : ℂ) * (-Complex.I) * carrier γ B a‖ +
          ‖(-Complex.I) * phaseIntegral γ B L a b‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (M / δ) + (M / δ) + (M / δ * (b - a) + M * (2 / δ)) := by
      refine add_le_add (add_le_add (hEnd b ⟨hab, le_rfl⟩) (hEnd a ⟨le_rfl, hab⟩)) ?_
      simpa only [norm_mul, norm_neg, Complex.norm_I, one_mul] using hRest
    _ = _ := by ring

private lemma phaseIntegral_add (γ B : ℝ) {a b c : ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hbc : b ≤ c) {A : ℝ → ℝ} (hA : ContinuousOn A (Icc a c)) :
    phaseIntegral γ B A a b + phaseIntegral γ B A b c = phaseIntegral γ B A a c := by
  unfold phaseIntegral
  have hE : ContinuousOn (carrier γ B) (Icc a c) := fun t ht =>
    (carrier_hasDerivAt γ B (ha.trans_le ht.1).ne').continuousAt.continuousWithinAt
  have hf := (Complex.continuous_ofReal.comp_continuousOn hA).mul hE
  apply intervalIntegral.integral_add_adjacent_intervals
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact hf.mono (Icc_subset_Icc le_rfl hbc)
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hbc]
    exact hf.mono (Icc_subset_Icc hab le_rfl)

set_option maxHeartbeats 2000000 in
/-- The stationary-phase interval costs `18 M δ/γ`; the two nonstationary lobes
cost at most `13 M/δ` together. This is the second-derivative argument for `γ > 0`. -/
theorem phase_integral_split (γ B : ℝ) (hγ : 0 < γ) {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    {A D DD : ℝ → ℝ} (hJ : BumpJet A D DD M) :
    ‖phaseIntegral γ B A (1 / 2) 3‖ ≤ 13 * (M / δ) + 18 * M * δ / γ := by
  let g := slope γ B
  let a : ℝ := 1 / 2
  let b : ℝ := 3
  have ha : 0 < a := by norm_num [a]
  have hab : a ≤ b := by norm_num [a, b]
  have hAc : ContinuousOn A (Icc a b) := fun t ht => (hJ.first t ht).continuousAt.continuousWithinAt
  have hDc : ContinuousOn D (Icc a b) := fun t ht => (hJ.second t ht).continuousAt.continuousWithinAt
  have hanti : AntitoneOn g (Icc a b) := by
    intro x hx y _hy hxy
    exact add_le_add (le_refl B) (div_le_div_of_nonneg_left hγ.le (ha.trans_le hx.1) hxy)
  have hIV := intermediate_value_Icc' hab (slope_continuousOn γ B ha)
  have hLobe (u v : ℝ) (hu : a ≤ u) (huv : u ≤ v) (hv : v ≤ b)
      (hgap : ∀ t ∈ Icc u v, δ ≤ |g t|) : ‖phaseIntegral γ B A u v‖ ≤ (13 / 2) * (M / δ) := by
    have hsub := Icc_subset_Icc hu hv
    have hf := phase_integral_first_derivative γ B hγ.le (ha.trans_le hu) huv hδ hM
      (fun t ht => hJ.first t (hsub ht)) (hDc.mono hsub)
      (fun t ht => ⟨(hJ.bounded t (hsub ht)).1, (hJ.bounded t (hsub ht)).2.1⟩) hgap
    apply hf.trans
    have hlen : v - u ≤ 5 / 2 := by dsimp [a, b] at hu hv; linarith
    nlinarith only [mul_le_mul_of_nonneg_left hlen (div_nonneg hM hδ.le)]
  have hbudget : (13 / 2 : ℝ) * (M / δ) ≤ 13 * (M / δ) + 18 * M * δ / γ := by
    have h₁ : 0 ≤ M / δ := by positivity
    have h₂ : 0 ≤ 18 * M * δ / γ := by positivity
    linarith
  change ‖phaseIntegral γ B A a b‖ ≤ _
  by_cases hbpos : δ ≤ g b
  · apply (hLobe a b le_rfl hab le_rfl ?_).trans hbudget
    intro t ht
    exact hbpos.trans ((hanti ht ⟨hab, le_rfl⟩ ht.2).trans (le_abs_self _))
  by_cases haneg : g a ≤ -δ
  · apply (hLobe a b le_rfl hab le_rfl ?_).trans hbudget
    intro t ht
    have htneg := (hanti ⟨le_rfl, hab⟩ ht ht.1).trans haneg
    exact (by linarith : δ ≤ -g t).trans (neg_le_abs _)
  have hgb : g b < δ := lt_of_not_ge hbpos
  have hga : -δ < g a := lt_of_not_ge haneg
  obtain ⟨c, hc, hcTop, hcSplit⟩ : ∃ c ∈ Icc a b, g c ≤ δ ∧ (c = a ∨ g c = δ) := by
    by_cases h : g a ≤ δ
    · exact ⟨a, ⟨le_rfl, hab⟩, h, .inl rfl⟩
    · obtain ⟨c, hc, hc'⟩ := hIV (show δ ∈ Icc (g b) (g a) from ⟨hgb.le, (lt_of_not_ge h).le⟩)
      exact ⟨c, hc, hc'.le, .inr hc'⟩
  obtain ⟨d, hd, hdBot, hdSplit⟩ : ∃ d ∈ Icc a b, -δ ≤ g d ∧ (d = b ∨ g d = -δ) := by
    by_cases h : -δ ≤ g b
    · exact ⟨b, ⟨hab, le_rfl⟩, h, .inl rfl⟩
    · obtain ⟨d, hd, hd'⟩ := hIV (show -δ ∈ Icc (g b) (g a) from ⟨(lt_of_not_ge h).le, hga.le⟩)
      exact ⟨d, hd, hd'.ge, .inr hd'⟩
  have hcd : c ≤ d := by
    rcases hcSplit with hca | hgc
    · simpa [hca] using hd.1
    rcases hdSplit with hdb | hgd
    · simpa [hdb] using hc.2
    · by_contra! hdc
      have hh := hanti hd hc hdc.le
      linarith
  have hLeft : ‖phaseIntegral γ B A a c‖ ≤ (13 / 2) * (M / δ) := by
    rcases hcSplit with rfl | hgc
    · simp only [phaseIntegral, intervalIntegral.integral_same, norm_zero]
      positivity
    apply hLobe a c le_rfl hc.1 hc.2
    intro t ht
    have h := hanti ⟨ht.1, ht.2.trans hc.2⟩ hc ht.2
    rw [hgc] at h
    exact h.trans (le_abs_self _)
  have hRight : ‖phaseIntegral γ B A d b‖ ≤ (13 / 2) * (M / δ) := by
    rcases hdSplit with rfl | hgd
    · simp only [phaseIntegral, intervalIntegral.integral_same, norm_zero]
      positivity
    apply hLobe d b hd.1 hd.2 le_rfl
    intro t ht
    have h := hanti hd ⟨hd.1.trans ht.1, ht.2⟩ ht.1
    rw [hgd] at h
    exact (by linarith : δ ≤ -g t).trans (neg_le_abs _)
  have hlen : d - c ≤ 18 * δ / γ := by
    have hc0 := ha.trans_le hc.1
    have hd0 := ha.trans_le hd.1
    have hprod : c * d ≤ 9 := by
      have h := mul_le_mul hc.2 hd.2 hd0.le (by norm_num [b] : 0 ≤ b)
      norm_num [b] at h
      exact h
    have he : (g c - g d) * (c * d) = γ * (d - c) := by
      dsimp [g, slope]
      field_simp [hc0.ne', hd0.ne']
      ring
    have hs : g c - g d ≤ 2 * δ := by linarith
    have hh := mul_le_mul hs hprod (mul_nonneg hc0.le hd0.le) (by positivity : 0 ≤ 2 * δ)
    rw [he] at hh
    exact (le_div_iff₀ hγ).2 (by linarith only [hh, mul_comm γ (d - c)])
  have hMiddle : ‖phaseIntegral γ B A c d‖ ≤ 18 * M * δ / γ := by
    refine (norm_phaseIntegral_le γ B hcd (M := M) (fun t ht => ?_)).trans ?_
    · exact (hJ.bounded t ⟨hc.1.trans ht.1, ht.2.trans hd.2⟩).1
    · exact (mul_le_mul_of_nonneg_left hlen hM).trans_eq (by ring)
  have hcdI := phaseIntegral_add γ B ha hc.1 hcd (hAc.mono (Icc_subset_Icc le_rfl hd.2))
  have hdbI := phaseIntegral_add γ B ha hd.1 hd.2 hAc
  rw [← hdbI, ← hcdI]
  calc
    _ ≤ (‖phaseIntegral γ B A a c‖ + ‖phaseIntegral γ B A c d‖) + ‖phaseIntegral γ B A d b‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ((13 / 2) * (M / δ) + 18 * M * δ / γ) + (13 / 2) * (M / δ) :=
      add_le_add (add_le_add hLeft hMiddle) hRight
    _ = _ := by ring

lemma carrier_neg (γ B t : ℝ) :
    carrier (-γ) (-B) t = (starRingEnd ℂ) (carrier γ B t) := by
  unfold carrier
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
  unfold phase
  push_cast
  congr 1
  ring

lemma phaseIntegral_neg (γ B : ℝ) (A : ℝ → ℝ) (a b : ℝ) :
    ‖phaseIntegral (-γ) (-B) A a b‖ = ‖phaseIntegral γ B A a b‖ := by
  have he : phaseIntegral (-γ) (-B) A a b =
      (starRingEnd ℂ) (phaseIntegral γ B A a b) := by
    unfold phaseIntegral
    rw [← intervalIntegral.intervalIntegral_conj]
    apply intervalIntegral.integral_congr
    intro t _
    change (A t : ℂ) * carrier (-γ) (-B) t = (starRingEnd ℂ) ((A t : ℂ) * carrier γ B t)
    rw [carrier_neg, map_mul, Complex.conj_ofReal]
  rw [he, Complex.norm_conj]

/-- The paper's uniform second-derivative scale, valid for every real linear coefficient. -/
theorem phase_integral_uniform (γ B : ℝ) {A D DD : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hJ : BumpJet A D DD M) :
    ‖phaseIntegral γ B A (1 / 2) 3‖ ≤ 62 * M / Real.sqrt (1 + |γ|) := by
  have hpos (g b : ℝ) (hg : 1 ≤ g) :
      ‖phaseIntegral g b A (1 / 2) 3‖ ≤ 62 * M / Real.sqrt (1 + g) := by
    have hg0 : 0 < g := by linarith
    have hs : 0 < Real.sqrt g := Real.sqrt_pos.2 hg0
    have hv : 0 < Real.sqrt (1 + g) := Real.sqrt_pos.2 (by linarith)
    have hm := phase_integral_split g b hg0 hs hM hJ
    have he : 13 * (M / Real.sqrt g) + 18 * M * Real.sqrt g / g = 31 * M / Real.sqrt g := by
      field_simp [hs.ne', hg0.ne']
      rw [Real.sq_sqrt hg0.le]
      ring
    rw [he] at hm
    apply hm.trans
    have hgs : Real.sqrt (1 + g) ≤ 2 * Real.sqrt g := by
      have hp : 1 + g ≤ 4 * g := by linarith
      have hh := Real.sqrt_le_sqrt hp
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by norm_num] at hh
      exact hh
    rw [div_le_div_iff₀ hs hv]
    nlinarith only [mul_le_mul_of_nonneg_left hgs hM]
  by_cases h : 1 ≤ |γ|
  · rcases le_total 0 γ with hn | hn
    · simpa only [abs_of_nonneg hn] using hpos γ B (by simpa only [abs_of_nonneg hn] using h)
    · rw [← phaseIntegral_neg γ B A, abs_of_nonpos hn]
      exact hpos (-γ) (-B) (by simpa only [abs_of_nonpos hn] using h)
  · have hv : 0 < Real.sqrt (1 + |γ|) := Real.sqrt_pos.2 (by positivity)
    have hvs : Real.sqrt (1 + |γ|) ≤ 2 := by
      apply Real.sqrt_le_iff.2
      constructor
      · norm_num
      · linarith [lt_of_not_ge h]
    refine (norm_phaseIntegral_le γ B (by norm_num) (fun t ht => (hJ.bounded t ht).1)).trans ?_
    apply (le_div_iff₀ hv).2
    nlinarith only [mul_le_mul_of_nonneg_left hvs hM, hM]

/-- The reciprocal jet follows from a lower derivative bound and two upper derivative bounds. -/
lemma inverse_bounds_of_slopes {γ B t Q u v z : ℝ} (hQ : 0 < Q) (hu : 0 < u)
    (hv : 0 ≤ v) (hz : 0 ≤ z) (h0 : Q / u ≤ |slope γ B t|)
    (h1 : |slope₁ γ t| ≤ v * Q) (h2 : |slope₂ γ t| ≤ z * Q) :
    |inverseSlope γ B t| ≤ u / Q ∧ |inverseSlope₁ γ B t| ≤ v * u ^ 2 / Q ∧
      |inverseSlope₂ γ B t| ≤ (z * u ^ 2 + 2 * v ^ 2 * u ^ 3) / Q := by
  have hr : |inverseSlope γ B t| ≤ u / Q := by
    rw [inverseSlope, abs_inv, ← one_div]
    exact (one_div_le_one_div_of_le (div_pos hQ hu) h0).trans_eq (by field_simp)
  have hr₁ : |inverseSlope₁ γ B t| ≤ v * u ^ 2 / Q := by
    rw [inverseSlope₁, abs_mul, abs_neg, abs_pow]
    calc
      |slope₁ γ t| * |inverseSlope γ B t| ^ 2 ≤ (v * Q) * (u / Q) ^ 2 := by gcongr
      _ = _ := by field_simp
  refine ⟨hr, hr₁, ?_⟩
  calc
    |inverseSlope₂ γ B t| ≤ |slope₂ γ t| * |inverseSlope γ B t| ^ 2 +
        2 * |slope₁ γ t| ^ 2 * |inverseSlope γ B t| ^ 3 := by
      rw [inverseSlope₂]
      refine (abs_add_le _ _).trans_eq ?_
      simp only [abs_mul, abs_neg, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    _ ≤ (z * Q) * (u / Q) ^ 2 + 2 * (v * Q) ^ 2 * (u / Q) ^ 3 := by gcongr
    _ = _ := by field_simp

/-- Nonstationary regime with the linear term dominant. -/
theorem phase_integral_nonstationary (γ B : ℝ) (hB : B ≠ 0) (hγ : 4 * |γ| ≤ |B|)
    {A D DD : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hJ : BumpJet A D DD M) :
    ‖phaseIntegral γ B A (1 / 2) 3‖ ≤ 270 * M / |B| ^ 2 := by
  have hB0 := abs_pos.mpr hB
  have hg (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 3) : slope γ B t ≠ 0 := by
    intro hh
    have h := (nonstationary_slopes ht.1 hγ).1
    rw [hh, abs_zero] at h
    linarith
  have h := phase_integral_nonstationary_of_inverse γ B (k₀ := 2) (k₁ := 4) (k₂ := 32)
    hB0 (by norm_num) (by norm_num) (by norm_num) hg
    (fun t ht => nonstationary_inverse_bounds ht.1 hγ hB) hM hJ
  exact h.trans_eq (by ring)

lemma log_dominant_slopes {γ B t : ℝ} (ht : t ∈ Icc (1 / 2 : ℝ) 3) (hB : |B| ≤ |γ| / 6) :
    |γ| / 6 ≤ |slope γ B t| ∧ |slope₁ γ t| ≤ 4 * |γ| ∧ |slope₂ γ t| ≤ 16 * |γ| := by
  have ht0 : 0 < t := by linarith [ht.1]
  have hsub : |γ / t| ≤ |slope γ B t| + |B| := by
    simpa only [slope, add_sub_cancel_left] using abs_sub (slope γ B t) B
  have hq : |γ| / 3 ≤ |γ / t| := by
    rw [abs_div, abs_of_pos ht0]
    exact div_le_div_of_nonneg_left (abs_nonneg γ) ht0 ht.2
  have hp2 : (1 / 4 : ℝ) ≤ t ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 2
    norm_num at h
    exact h
  have hp3 : (1 / 8 : ℝ) ≤ t ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) ht.1 3
    norm_num at h
    exact h
  refine ⟨by linarith, ?_, ?_⟩
  · rw [slope₁, abs_neg, abs_div, abs_of_pos (by positivity : 0 < t ^ 2), div_le_iff₀ (by positivity : 0 < t ^ 2)]
    nlinarith only [mul_le_mul_of_nonneg_left hp2 (abs_nonneg γ)]
  · rw [slope₂, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos (by positivity : 0 < t ^ 3), div_le_iff₀ (by positivity : 0 < t ^ 3)]
    nlinarith only [mul_le_mul_of_nonneg_left hp3 (abs_nonneg γ)]

/-- Nonstationary regime with the logarithmic term dominant. -/
theorem phase_integral_log_dominant (γ B : ℝ) (hγ : γ ≠ 0) (hB : |B| ≤ |γ| / 6)
    {A D DD : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hJ : BumpJet A D DD M) :
    ‖phaseIntegral γ B A (1 / 2) 3‖ ≤ 170730 * M / |γ| ^ 2 := by
  have hγ0 := abs_pos.mpr hγ
  have hg (t : ℝ) (ht : t ∈ Icc (1 / 2 : ℝ) 3) : slope γ B t ≠ 0 := by
    intro hh
    have h := (log_dominant_slopes ht hB).1
    rw [hh, abs_zero] at h
    linarith
  have h := phase_integral_nonstationary_of_inverse γ B
    (k₀ := 6) (k₁ := 144) (k₂ := 7488) hγ0 (by norm_num) (by norm_num) (by norm_num) hg
    (fun t ht => by
      obtain ⟨h0, h1, h2⟩ := log_dominant_slopes ht hB
      have hh := inverse_bounds_of_slopes hγ0 (show (0 : ℝ) < 6 by norm_num)
        (show (0 : ℝ) ≤ 4 by norm_num) (show (0 : ℝ) ≤ 16 by norm_num) h0 h1 h2
      norm_num at hh
      exact hh) hM hJ
  exact h.trans_eq (by ring)

noncomputable def scaledAmplitude (w : ℝ → ℝ) (σ t : ℝ) : ℝ := w t * t ^ (σ - 1)

noncomputable def scaledAmplitude₁ (w w₁ : ℝ → ℝ) (σ t : ℝ) : ℝ :=
  w₁ t * t ^ (σ - 1) + w t * ((σ - 1) * t ^ (σ - 2))

noncomputable def scaledAmplitude₂ (w w₁ w₂ : ℝ → ℝ) (σ t : ℝ) : ℝ :=
  w₂ t * t ^ (σ - 1) + 2 * w₁ t * ((σ - 1) * t ^ (σ - 2)) +
    w t * ((σ - 1) * (σ - 2) * t ^ (σ - 3))

/-- Local analytic data of the smooth cutoff. There is no imposed oscillatory bound. -/
structure SmoothCutoff (w w₁ w₂ : ℝ → ℝ) : Prop where
  first : ∀ t, HasDerivAt w (w₁ t) t
  second : ∀ t, HasDerivAt w₁ (w₂ t) t
  secondContinuous : Continuous w₂
  outside : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0

private lemma cutoff_endpoints {w : ℝ → ℝ} (hw : Continuous w)
    (he : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) : w (1 / 2) = 0 ∧ w 3 = 0 := by
  have h₁ : EqOn w (fun _ => 0) (Iio (1 / 2 : ℝ)) := fun t ht => he t (.inl ht)
  have h₂ : EqOn w (fun _ => 0) (Ioi (3 : ℝ)) := fun t ht => he t (.inr ht)
  have h₁' := h₁.closure hw continuous_const
  have h₂' := h₂.closure hw continuous_const
  rw [closure_Iio] at h₁'
  rw [closure_Ioi] at h₂'
  exact ⟨h₁' (show (1 / 2 : ℝ) ∈ Iic (1 / 2) from self_mem_Iic),
    h₂' (show (3 : ℝ) ∈ Ici 3 from self_mem_Ici)⟩

lemma SmoothCutoff.derivative_outside {w w₁ w₂ : ℝ → ℝ} (h : SmoothCutoff w w₁ w₂) :
    ∀ t, t < 1 / 2 ∨ 3 < t → w₁ t = 0 := by
  intro t ht
  have hloc : w =ᶠ[nhds t] fun _ => (0 : ℝ) := by
    rcases ht with ht | ht
    · filter_upwards [Iio_mem_nhds ht] with x hx
      exact h.outside x (.inl hx)
    · filter_upwards [Ioi_mem_nhds ht] with x hx
      exact h.outside x (.inr hx)
  exact (h.first t).deriv.symm.trans (((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hloc).deriv)

lemma SmoothCutoff.of_contDiff {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (he : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) : SmoothCutoff w (deriv w) (deriv (deriv w)) := by
  have hd : ContDiff ℝ 1 (deriv w) := (show ContDiff ℝ (1 + 1) w from hw).deriv'
  have hdd : ContDiff ℝ 0 (deriv (deriv w)) := (show ContDiff ℝ (0 + 1) (deriv w) from hd).deriv'
  exact ⟨fun t => (hw.differentiable (by norm_num) t).hasDerivAt,
    fun t => (hd.differentiable (by norm_num) t).hasDerivAt, hdd.continuous, he⟩

lemma scaledAmplitude_hasDerivAt {w w₁ w₂ : ℝ → ℝ} (h : SmoothCutoff w w₁ w₂)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (scaledAmplitude w σ) (scaledAmplitude₁ w w₁ σ t) t := by
  have hp := Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl ht.ne')
  change HasDerivAt (w * (fun x : ℝ => x ^ (σ - 1))) (scaledAmplitude₁ w w₁ σ t) t
  have he : σ - 1 - 1 = σ - 2 := by ring
  simpa only [scaledAmplitude₁, he] using (h.first t).mul hp

lemma scaledAmplitude₁_hasDerivAt {w w₁ w₂ : ℝ → ℝ} (h : SmoothCutoff w w₁ w₂)
    (σ : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (scaledAmplitude₁ w w₁ σ) (scaledAmplitude₂ w w₁ w₂ σ t) t := by
  have h₁ := Real.hasDerivAt_rpow_const (p := σ - 1) (Or.inl ht.ne')
  have h₂ := (Real.hasDerivAt_rpow_const (p := σ - 2) (Or.inl ht.ne')).const_mul (σ - 1)
  change HasDerivAt ((w₁ * (fun x : ℝ => x ^ (σ - 1))) +
    (w * (fun x : ℝ => (σ - 1) * x ^ (σ - 2)))) (scaledAmplitude₂ w w₁ w₂ σ t) t
  have he1 : σ - 1 - 1 = σ - 2 := by ring
  have he2 : σ - 2 - 1 = σ - 3 := by ring
  have hh := ((h.second t).mul h₁).add ((h.first t).mul h₂)
  convert hh using 1
  simp only [scaledAmplitude₂, he1, he2]
  ring

set_option maxHeartbeats 600000 in
/-- The bump has a bounded twice-differentiable jet, uniformly in `0 ≤ σ ≤ 1`. -/
theorem scaledAmplitude_bumpJet {w w₁ w₂ : ℝ → ℝ} (h : SmoothCutoff w w₁ w₂) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ σ ∈ Icc (0 : ℝ) 1,
      BumpJet (scaledAmplitude w σ) (scaledAmplitude₁ w w₁ σ) (scaledAmplitude₂ w w₁ w₂ σ) M := by
  let S : Set (ℝ × ℝ) := (Icc (0 : ℝ) 1) ×ˢ (Icc (1 / 2 : ℝ) 3)
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hW : Continuous w := continuous_iff_continuousAt.mpr fun t => (h.first t).continuousAt
  have hW₁ : Continuous w₁ := continuous_iff_continuousAt.mpr fun t => (h.second t).continuousAt
  have hW₂ := h.secondContinuous
  have hp (k : ℝ) : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (p.1 - k)) S :=
    continuous_snd.continuousOn.rpow (continuous_fst.sub continuous_const).continuousOn
      (fun p hp => .inl (by have hh := hp.2.1; linarith))
  have hwc : ContinuousOn (fun p : ℝ × ℝ => w p.2) S := (hW.comp continuous_snd).continuousOn
  have hw₁c : ContinuousOn (fun p : ℝ × ℝ => w₁ p.2) S := (hW₁.comp continuous_snd).continuousOn
  have hw₂c : ContinuousOn (fun p : ℝ × ℝ => w₂ p.2) S := (hW₂.comp continuous_snd).continuousOn
  have hc (k : ℝ) : ContinuousOn (fun p : ℝ × ℝ => p.1 - k) S :=
    (continuous_fst.sub continuous_const).continuousOn
  have ha : ContinuousOn (fun p : ℝ × ℝ => scaledAmplitude w p.1 p.2) S := hwc.mul (hp 1)
  have ha₁ : ContinuousOn (fun p : ℝ × ℝ => scaledAmplitude₁ w w₁ p.1 p.2) S :=
    (hw₁c.mul (hp 1)).add (hwc.mul ((hc 1).mul (hp 2)))
  have ha₂ : ContinuousOn (fun p : ℝ × ℝ => scaledAmplitude₂ w w₁ w₂ p.1 p.2) S :=
    ((hw₂c.mul (hp 1)).add ((continuousOn_const.mul hw₁c).mul ((hc 1).mul (hp 2)))).add
      (hwc.mul (((hc 1).mul (hc 2)).mul (hp 3)))
  obtain ⟨M₀, hM₀⟩ := hS.exists_bound_of_continuousOn ha
  obtain ⟨M₁, hM₁⟩ := hS.exists_bound_of_continuousOn ha₁
  obtain ⟨M₂, hM₂⟩ := hS.exists_bound_of_continuousOn ha₂
  obtain ⟨e₁, e₂⟩ := cutoff_endpoints hW h.outside
  obtain ⟨e₃, e₄⟩ := cutoff_endpoints hW₁ h.derivative_outside
  let M := max 0 (max M₀ (max M₁ M₂))
  refine ⟨M, le_max_left _ _, fun σ hσ => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht
    have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
    exact scaledAmplitude_hasDerivAt h σ (t := t) ht0
  · intro t ht
    have ht0 : 0 < t := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1
    exact scaledAmplitude₁_hasDerivAt h σ (t := t) ht0
  · have hpow (k : ℝ) : ContinuousOn (fun t : ℝ => t ^ (σ - k)) (Icc (1 / 2 : ℝ) 3) :=
      continuousOn_id.rpow_const (fun t ht => .inl ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ht.1).ne')
    unfold scaledAmplitude₂
    exact ((hW₂.continuousOn.mul (hpow 1)).add
      ((continuousOn_const.mul hW₁.continuousOn).mul (continuousOn_const.mul (hpow 2)))).add
      (hW.continuousOn.mul (continuousOn_const.mul (hpow 3)))
  · refine ⟨?_, ?_, ?_, ?_⟩
    · unfold scaledAmplitude
      rw [e₁, zero_mul]
    · unfold scaledAmplitude
      rw [e₂, zero_mul]
    · unfold scaledAmplitude₁
      rw [e₃, e₁, zero_mul, zero_mul, add_zero]
    · unfold scaledAmplitude₁
      rw [e₄, e₂, zero_mul, zero_mul, add_zero]
  · intro t ht
    have hst : (σ, t) ∈ S := ⟨hσ, ht⟩
    have hb₀ : |scaledAmplitude w σ t| ≤ M₀ := by simpa only [Real.norm_eq_abs] using hM₀ (σ, t) hst
    have hb₁ : |scaledAmplitude₁ w w₁ σ t| ≤ M₁ := by simpa only [Real.norm_eq_abs] using hM₁ (σ, t) hst
    have hb₂ : |scaledAmplitude₂ w w₁ w₂ σ t| ≤ M₂ := by simpa only [Real.norm_eq_abs] using hM₂ (σ, t) hst
    exact ⟨hb₀.trans ((le_max_left M₀ _).trans (le_max_right 0 _)),
      hb₁.trans ((le_max_left M₁ M₂).trans ((le_max_right M₀ _).trans (le_max_right 0 _))),
      hb₂.trans ((le_max_right M₁ M₂).trans ((le_max_right M₀ _).trans (le_max_right 0 _)))⟩

/-- The literal zero integral on the support of `w(s/Y)`, before scaling. -/
noncomputable def zeroIntegral (w : ℝ → ℝ) (Y : ℝ) (ρ : ℂ) (β : ℝ) : ℂ :=
  ∫ s : ℝ in Y * (1 / 2)..Y * 3,
    (w (s / Y) : ℂ) * (s : ℂ) ^ (ρ - 1) *
      Complex.exp (((2 * Real.pi * β * s : ℝ) : ℂ) * Complex.I)

lemma zeroPower_eq (ρ : ℂ) {t : ℝ} (ht : 0 < t) :
    (t : ℂ) ^ (ρ - 1) = ((t ^ (ρ.re - 1) : ℝ) : ℂ) *
      Complex.exp (((ρ.im * Real.log t : ℝ) : ℂ) * Complex.I) := by
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  rw [Complex.ofReal_cpow ht.le, Complex.cpow_def_of_ne_zero ht', Complex.cpow_def_of_ne_zero ht',
    ← Complex.exp_add, ← Complex.ofReal_log ht.le]
  congr 1
  have hr : ρ - 1 = (((ρ.re - 1 : ℝ) : ℂ)) + (ρ.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  rw [hr]
  push_cast
  ring

/-- Exact change of variables for the zero integral and its complex-power decomposition. -/
theorem zeroIntegral_scaled (w : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) (β : ℝ) :
    zeroIntegral w Y ρ β = (Y : ℂ) ^ ρ *
      phaseIntegral ρ.im (2 * Real.pi * Y * β) (scaledAmplitude w ρ.re) (1 / 2) 3 := by
  let f : ℝ → ℂ := fun s => (w (s / Y) : ℂ) * (s : ℂ) ^ (ρ - 1) *
    Complex.exp (((2 * Real.pi * β * s : ℝ) : ℂ) * Complex.I)
  have hYc : (Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hY.ne'
  have hpow : (Y : ℂ) ^ ρ = (Y : ℂ) * (Y : ℂ) ^ (ρ - 1) := by
    conv_lhs => rw [show ρ = 1 + (ρ - 1) by ring]
    rw [Complex.cpow_add _ _ hYc, Complex.cpow_one]
  change (∫ t in Y * (1 / 2)..Y * 3, f t) = _
  rw [← intervalIntegral.smul_integral_comp_mul_left f (a := (1 / 2 : ℝ)) (b := (3 : ℝ)) Y]
  rw [Complex.real_smul, ← intervalIntegral.integral_const_mul]
  unfold phaseIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3)]
  intro t ht
  have ht0 : 0 < t := by linarith [ht.1]
  have he : Complex.exp (((ρ.im * Real.log t : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((2 * Real.pi * β * (Y * t) : ℝ) : ℂ) * Complex.I) =
      carrier ρ.im (2 * Real.pi * Y * β) t := by
    rw [← Complex.exp_add, carrier, phase]
    push_cast
    congr 1
    ring
  dsimp only [f]
  rw [mul_div_cancel_left₀ t hY.ne', Complex.ofReal_mul Y t,
    Complex.mul_cpow_ofReal_nonneg hY.le ht0.le, hpow,
    zeroPower_eq ρ ht0, scaledAmplitude]
  calc
    _ = ((Y : ℂ) * (Y : ℂ) ^ (ρ - 1)) *
        ((w t : ℂ) * ((t ^ (ρ.re - 1) : ℝ) : ℂ) *
          (Complex.exp (((ρ.im * Real.log t : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((2 * Real.pi * β * (Y * t) : ℝ) : ℂ) * Complex.I))) := by ac_rfl
    _ = _ := by rw [he, Complex.ofReal_mul (w t) (t ^ (ρ.re - 1))]

lemma abs_linearCoefficient (Y β : ℝ) (hY : 0 < Y) :
    |2 * Real.pi * Y * β| = 2 * Real.pi * (Y * |β|) := by
  rw [show 2 * Real.pi * Y * β = (2 * Real.pi) * (Y * β) by ring, abs_mul,
    abs_of_pos (show 0 < 2 * Real.pi by positivity), abs_mul, abs_of_pos hY]

/-- Both bounds in the paper, plus the logarithmic-term-dominant variant. The common
constant depends only on the fixed smooth cutoff; it is uniform in `0 ≤ Re ρ ≤ 1`. -/
theorem zeroIntegral_bounds {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (Y : ℝ) (ρ : ℂ) (β : ℝ), 0 < Y → ρ.re ∈ Icc (0 : ℝ) 1 →
      ‖zeroIntegral w Y ρ β‖ ≤ K * Y ^ ρ.re / Real.sqrt (1 + |ρ.im|) ∧
      (1 + |ρ.im| < Y * |β| → ‖zeroIntegral w Y ρ β‖ ≤ K * Y ^ ρ.re / (Y * |β|) ^ 2) ∧
      (1 ≤ |ρ.im| → 12 * Real.pi * Y * |β| ≤ |ρ.im| →
        ‖zeroIntegral w Y ρ β‖ ≤ K * Y ^ ρ.re / (1 + |ρ.im|) ^ 2) := by
  obtain ⟨M, hM, hJ⟩ := scaledAmplitude_bumpJet (SmoothCutoff.of_contDiff hw hsupp)
  refine ⟨682920 * M, by positivity, ?_⟩
  intro Y ρ β hY hσ
  let B := 2 * Real.pi * Y * β
  have hb : |B| = 2 * Real.pi * (Y * |β|) := abs_linearCoefficient Y β hY
  have hJ' := hJ ρ.re hσ
  have hYσ : 0 ≤ Y ^ ρ.re := Real.rpow_nonneg hY.le _
  have he : ‖zeroIntegral w Y ρ β‖ = Y ^ ρ.re *
      ‖phaseIntegral ρ.im B (scaledAmplitude w ρ.re) (1 / 2) 3‖ := by
    rw [zeroIntegral_scaled w hY, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY]
  rw [he]
  refine ⟨?_, ?_, ?_⟩
  · calc
      _ ≤ Y ^ ρ.re * (62 * M / Real.sqrt (1 + |ρ.im|)) :=
        mul_le_mul_of_nonneg_left (phase_integral_uniform ρ.im B hM hJ') hYσ
      _ ≤ _ := by
        rw [show (Y ^ ρ.re) * (62 * M / Real.sqrt (1 + |ρ.im|)) =
          (62 * M) * Y ^ ρ.re / Real.sqrt (1 + |ρ.im|) by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hYσ) (by positivity)
  · intro hβ
    have hβ0 : 0 < Y * |β| := by linarith [abs_nonneg ρ.im]
    have hfac : 4 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have h4 : 4 * (Y * |β|) ≤ |B| := by
      rw [hb]
      exact mul_le_mul_of_nonneg_right hfac hβ0.le
    have hle : Y * |β| ≤ |B| := by linarith
    have hB0 : 0 < |B| := hβ0.trans_le hle
    have hB : B ≠ 0 := abs_pos.mp hB0
    have hγ : 4 * |ρ.im| ≤ |B| := by linarith
    have hA := phase_integral_nonstationary ρ.im B hB hγ hM hJ'
    have hm : 270 * M / |B| ^ 2 ≤ 682920 * M / (Y * |β|) ^ 2 := by
      calc 270 * M / |B| ^ 2 ≤ 270 * M / (Y * |β|) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hβ0.le hle 2)
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_left (hA.trans hm) hYσ).trans_eq (by ring)
  · intro hγ hβ
    have hγ0 : 0 < |ρ.im| := by linarith
    have hBias : |B| ≤ |ρ.im| / 6 := by rw [hb]; nlinarith only [hβ]
    have hA := phase_integral_log_dominant ρ.im B (abs_pos.mp hγ0) hBias hM hJ'
    have hv : (1 + |ρ.im|) ^ 2 ≤ 4 * |ρ.im| ^ 2 := by
      have h := pow_le_pow_left₀ (show 0 ≤ 1 + |ρ.im| by positivity)
        (show 1 + |ρ.im| ≤ 2 * |ρ.im| by linarith) 2
      nlinarith only [h]
    have hm : 170730 * M / |ρ.im| ^ 2 ≤ 682920 * M / (1 + |ρ.im|) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 170730 * M by positivity)]
    exact (mul_le_mul_of_nonneg_left (hA.trans hm) hYσ).trans_eq (by ring)

/-- Parameter continuity of the literal integral, as required by the parity-envelope interface. -/
theorem zeroIntegral_continuous {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ}
    (hY : 0 < Y) (ρ : ℂ) : Continuous (zeroIntegral w Y ρ) := by
  let k : ℝ → ℝ := fun t => max t (1 / 2)
  let f : ℝ → ℝ → ℂ := fun β t => (scaledAmplitude w ρ.re (k t) : ℂ) *
    carrier ρ.im (2 * Real.pi * Y * β) (k t)
  have hk : Continuous (fun p : ℝ × ℝ => k p.2) := continuous_snd.max continuous_const
  have hk0 (p : ℝ × ℝ) : 0 < k p.2 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_right _ _)
  have hA : Continuous (fun p : ℝ × ℝ => scaledAmplitude w ρ.re (k p.2)) :=
    (hw.comp hk).mul (hk.rpow_const (fun p => .inl (hk0 p).ne'))
  have hφ : Continuous (fun p : ℝ × ℝ => phase ρ.im (2 * Real.pi * Y * p.1) (k p.2)) :=
    (continuous_const.mul (hk.log (fun p => (hk0 p).ne'))).add
      ((continuous_const.mul continuous_fst).mul hk)
  have hf : Continuous (Function.uncurry f) :=
    (Complex.continuous_ofReal.comp hA).mul (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hφ).mul continuous_const))
  have hI := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ := volume) hf (1 / 2) 3).const_mul ((Y : ℂ) ^ ρ)
  convert hI using 1
  funext β
  rw [zeroIntegral_scaled w hY]
  apply congrArg (fun z : ℂ => (Y : ℂ) ^ ρ * z)
  unfold phaseIntegral
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 3)]
  intro t ht
  have hh : k t = t := max_eq_left ht.1
  simp only [f, hh]

/-- The finite definition is exactly the whole-line integral from the paper for a supported cutoff. -/
theorem zeroIntegral_eq_integral {w : ℝ → ℝ} (hw : Continuous w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) {Y : ℝ} (hY : 0 < Y) (ρ : ℂ) (β : ℝ) :
    zeroIntegral w Y ρ β = ∫ s : ℝ,
      (w (s / Y) : ℂ) * (s : ℂ) ^ (ρ - 1) *
        Complex.exp (((2 * Real.pi * β * s : ℝ) : ℂ) * Complex.I) := by
  have hab : Y * (1 / 2 : ℝ) ≤ Y * 3 := mul_le_mul_of_nonneg_left (by norm_num) hY.le
  rw [zeroIntegral, intervalIntegral.integral_of_le hab]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro s hs
  have hs' : s ≤ Y * (1 / 2) ∨ Y * (3 : ℝ) < s := by simpa only [mem_Ioc, not_and_or, not_lt, not_le] using hs
  have hzero : w (s / Y) = 0 := by
    rcases hs' with hleft | hright
    · have h : s / Y ≤ 1 / 2 :=
        (div_le_iff₀ hY).2 (by simpa only [mul_comm (1 / 2 : ℝ)] using hleft)
      rcases lt_or_eq_of_le h with hlt | heq
      · exact hsupp _ (.inl hlt)
      · rw [heq]; exact (cutoff_endpoints hw hsupp).1
    · exact hsupp _ (.inr ((lt_div_iff₀ hY).2 (by simpa only [mul_comm (3 : ℝ)] using hright)))
  simp [hzero]

end E8.Oscillation
