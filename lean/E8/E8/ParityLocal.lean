import E8.ParityConcrete
import E8.HighDigits
import E8.LowBlock
import E8.Gauss
import E8.DiscardedZeros

/-! # Local high and low zeta germs at the two parity centres

The local variable is `β`, centred at `0` or `1/2`. The global circle patching
and real-period/circle transfer are deliberately separate.
-/

namespace E8.ParityLocal

open Finset MeasureTheory
open scoped Interval
open E8.Oscillation E8.ParityArc E8.ParityConcrete

noncomputable section

/-- Absolute integral, stronger than an individual coefficient bound. -/
def germL1 (w : ℝ → ℝ) (Y : ℝ) (R H : ℕ) (S : Finset Occ) (A : ArcGerm) : ℝ :=
  ∫ β : ℝ in A.left..A.right, ‖germTerm w Y R H S A β‖

lemma germTerm_measurable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) : Measurable (germTerm w Y R H S A) :=
  (((fieldSum_continuous hw hY S).mul (W_continuous R H)).measurable).mul A.measurable

lemma germTerm_intervalIntegrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) :
    IntervalIntegrable (germTerm w Y R H S A) volume A.left A.right := by
  have hf : IntervalIntegrable (fun β => fieldSum w Y S β * W R H β) volume A.left A.right :=
    ((fieldSum_continuous hw hY S).mul (W_continuous R H)).intervalIntegrable _ _
  exact ⟨hf.1.mul_bdd A.measurable.aestronglyMeasurable (ae_of_all _ A.bounded),
    hf.2.mul_bdd A.measurable.aestronglyMeasurable (ae_of_all _ A.bounded)⟩

lemma germNormPow_intervalIntegrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) (k : ℕ) :
    IntervalIntegrable (fun β => ‖germTerm w Y R H S A β‖ ^ k) volume A.left A.right := by
  let f : ℝ → ℂ := fun β => fieldSum w Y S β * W R H β
  let g : ℝ → ℝ := fun β => ‖A.multiplier β‖ ^ k
  have hf : Continuous f := (fieldSum_continuous hw hY S).mul (W_continuous R H)
  have hfi : IntervalIntegrable (fun β => ‖f β‖ ^ k) volume A.left A.right :=
    ((hf.norm).pow k).intervalIntegrable _ _
  have hg : Measurable g := A.measurable.norm.pow_const k
  have hb (β : ℝ) : ‖g β‖ ≤ 1 := by
    change ‖‖A.multiplier β‖ ^ k‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (A.bounded β) k
  have H₁ := hfi.1.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)
  have H₂ := hfi.2.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)
  simpa only [germTerm, f, g, norm_mul, mul_pow] using
    (show IntervalIntegrable (fun β => ‖f β‖ ^ k * g β) volume A.left A.right from ⟨H₁, H₂⟩)

private def phaseCancel (z : ℂ) : ℂ := (starRingEnd ℂ) z / (‖z‖ : ℂ)

private lemma phaseCancel_measurable : Measurable phaseCancel :=
  Complex.continuous_conj.measurable.div (Complex.continuous_ofReal.measurable.comp measurable_norm)

private lemma phaseCancel_norm_le (z : ℂ) : ‖phaseCancel z‖ ≤ 1 := by
  unfold phaseCancel
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z)]
  by_cases hz : ‖z‖ = 0
  · simp [hz]
  · simp [hz]

private lemma mul_phaseCancel (z : ℂ) : z * phaseCancel z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · simp [hz]
  unfold phaseCancel
  rw [← mul_div_assoc, Complex.mul_conj', sq, mul_div_cancel_right₀]
  exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)

/-- The coefficient of a suitable measurable bounded multiplier is the integral of
absolute values. Thus the uniform coefficient bound implies the stronger `L¹` bound. -/
theorem germL1_realized {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) :
    ∃ B : ArcGerm, B.left = A.left ∧ B.right = A.right ∧
      germCoefficient w Y R H S B = (germL1 w Y R H S A : ℂ) := by
  let f := germTerm w Y R H S A
  let B : ArcGerm := {
    left := A.left
    right := A.right
    ordered := A.ordered
    multiplier := fun x => A.multiplier x * phaseCancel (f x)
    measurable := A.measurable.mul (phaseCancel_measurable.comp (germTerm_measurable hw hY R H S A))
    bounded := fun x => by
      rw [norm_mul]
      exact (mul_le_mul (A.bounded x) (phaseCancel_norm_le (f x)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  }
  refine ⟨B, rfl, rfl, ?_⟩
  unfold germCoefficient germL1
  rw [← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x _
  change fieldSum w Y S x * W R H x * (A.multiplier x * phaseCancel (f x)) = (‖f x‖ : ℂ)
  rw [← mul_assoc]
  exact mul_phaseCancel (f x)

/-- Each local low-zeta branch has absolute integral at most `1/4`, with no
assumption on its measurable bounded multiplier beyond the norm bound. -/
theorem low_zeta_L1_one_arc (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ Y₀ H₀ : ℝ, ∀ {Y P T Q : ℝ} {R H : ℕ}, Y₀ ≤ Y → H₀ ≤ (H : ℝ) →
      DensityScale Y P T Q → BlockScale Y R H →
      ∀ (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T → ∀ A : ArcGerm,
        germL1 w Y R H (lowFamily S H) A ≤ 1 / 4 := by
  obtain ⟨Y₀, H₀, h⟩ := low_zeta_one_arc hI4 hI5 hw hsupp
  refine ⟨Y₀, H₀, ?_⟩
  intro Y P T Q R H hY hH d b S hS A
  obtain ⟨B, _, _, hB⟩ := germL1_realized hw.continuous (zero_lt_one.trans d.one_lt) R H (lowFamily S H) A
  have hh := h hY hH d b S hS B
  rw [hB, Complex.norm_real, Real.norm_eq_abs] at hh
  exact (le_abs_self _).trans hh

theorem low_zeta_L1_two_arcs (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ Y₀ H₀ : ℝ, ∀ {Y P T Q : ℝ} {R H : ℕ}, Y₀ ≤ Y → H₀ ≤ (H : ℝ) →
      DensityScale Y P T Q → BlockScale Y R H →
      ∀ (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T → ∀ A₀ A₁ : ArcGerm,
        germL1 w Y R H (lowFamily S H) A₀ + germL1 w Y R H (lowFamily S H) A₁ ≤ 1 / 2 := by
  obtain ⟨Y₀, H₀, h⟩ := low_zeta_L1_one_arc hI4 hI5 hw hsupp
  refine ⟨Y₀, H₀, ?_⟩
  intro Y P T Q R H hy hh d b S hS A₀ A₁
  exact (add_le_add (h hy hh d b S hS A₀) (h hy hh d b S hS A₁)).trans_eq (by norm_num)

/-- The low/high zeta families use the conductor-one filter of the global occurrence set,
retaining the same zero and multiplicity coordinates. -/
theorem retainedZeta_toFinset_eq_filter {P T : ℝ} (hglobal : (retainedZeroOccurrences P T).Finite)
    (hzeta : (retainedZeta P T).Finite) :
    hzeta.toFinset = hglobal.toFinset.filter (fun z => (z.1 : ℕ) = 1) := by
  classical
  ext z
  simp only [Set.Finite.mem_toFinset, mem_filter, retainedZeta, Set.mem_ofPred_eq]

/-- A local `β` germ's centre. Only `q=1,2` will be used. -/
def point (q : ℕ) : ℝ := if q = 1 then 0 else 1 / 2

lemma point_eq_fraction {q a : ℕ} (hq : q = 1 ∨ q = 2) (ha : a < q) (hcop : a.Coprime q) :
    point q = (a : ℝ) / q := by
  rcases hq with rfl | rfl
  · have hh : a = 0 := by omega
    subst a
    simp [point]
  · have hne : a ≠ 0 := by
      intro he
      subst a
      exact (by decide : ¬ Nat.Coprime 0 2) hcop
    have he : a = 1 := by omega
    subst a
    norm_num [point]

lemma lacunary_continuous (L : ℕ) : Continuous (fun α => E8.lacunary α L) := by
  unfold E8.lacunary E8.phase
  apply Continuous.div_const
  refine continuous_finsetSum _ (fun j _ => ?_)
  unfold E5.ee
  fun_prop

lemma Q₀_continuous (H₀ : ℕ) : Continuous (E8.LowBlock.Q₀ H₀) := by
  unfold E8.LowBlock.Q₀ E5.VN
  apply Continuous.div_const
  refine continuous_finsetSum _ (fun j _ => ?_)
  unfold E5.ee
  fun_prop

/-- The exact high-set predicate for the normalized power average in the paper. -/
def highSet (L : ℕ) (η : ℝ) : Set ℝ := {α | 1 - η ≤ ‖E8.lacunary α L‖}

def highCutoff (L : ℕ) (η α : ℝ) : ℂ := (highSet L η).indicator (fun _ => 1) α

lemma highCutoff_measurable (L : ℕ) (η : ℝ) : Measurable (highCutoff L η) :=
  measurable_const.indicator (measurableSet_le measurable_const (lacunary_continuous L).norm.measurable)

lemma highCutoff_eq_ite (L : ℕ) (η α : ℝ) :
    highCutoff L η α = if 1 - η ≤ ‖E8.lacunary α L‖ then 1 else 0 := by
  classical
  by_cases h : α ∈ highSet L η
  · have hp : 1 - η ≤ ‖E8.lacunary α L‖ := h
    rw [highCutoff, Set.indicator_of_mem h, ite_eq_left hp]
  · have hp : ¬ 1 - η ≤ ‖E8.lacunary α L‖ := h
    rw [highCutoff, Set.indicator_of_notMem h, ite_eq_right hp]

lemma norm_highCutoff_le (L : ℕ) (η α : ℝ) : ‖highCutoff L η α‖ ≤ 1 := by
  classical
  by_cases h : α ∈ highSet L η
  · simp [highCutoff, h]
  · simp [highCutoff, h]

/-- The `-Gauss` sign, high mask, `U^h`, and `Q₀` in the local variable. -/
def multiplier (q L h H₀ : ℕ) (η β : ℝ) : ℂ :=
  -parityGauss q * highCutoff L η (point q + β) *
    E8.lacunary (point q + β) L ^ h * E8.LowBlock.Q₀ H₀ (point q + β)

lemma multiplier_measurable (q L h H₀ : ℕ) (η : ℝ) : Measurable (multiplier q L h H₀ η) := by
  have ht : Continuous (fun β : ℝ => point q + β) := continuous_const.add continuous_id
  unfold multiplier
  exact ((measurable_const.mul ((highCutoff_measurable L η).comp ht.measurable)).mul
    (((lacunary_continuous L).comp ht).measurable.pow_const h)).mul
      (((Q₀_continuous H₀).comp ht).measurable)

lemma multiplier_bounded {q : ℕ} (hq : q = 1 ∨ q = 2) (L h H₀ : ℕ) (η β : ℝ) :
    ‖multiplier q L h H₀ η β‖ ≤ 1 := by
  unfold multiplier
  simp only [norm_mul, norm_neg, parityGauss_norm hq, norm_pow, one_mul]
  have hu : ‖E8.lacunary (point q + β) L‖ ^ h ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (E8.normalized_norm_le_one (point q + β) L) h
  have h₁ := mul_le_mul (norm_highCutoff_le L η (point q + β)) hu (by positivity) zero_le_one
  exact (mul_le_mul (h₁.trans_eq (one_mul 1)) (E8.LowBlock.norm_Q₀_le_one H₀ (point q + β)) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The paper's two parity windows have radii `2P/(qY)` in the local variable. -/
def localGerm (q L h H₀ : ℕ) (η P Y : ℝ) (hq : q = 1 ∨ q = 2) (hP : 0 ≤ P) (hY : 0 ≤ Y) : ArcGerm :=
  symmetricGerm (2 * P / ((q : ℝ) * Y)) (by positivity) (multiplier q L h H₀ η)
    (multiplier_measurable q L h H₀ η) (multiplier_bounded hq L h H₀ η)

/-- Local high branch, before patching onto the circle. -/
def parityHigh (w : ℝ → ℝ) (Y : ℝ) (q L h H₀ R H : ℕ) (η : ℝ) (S : Finset Occ) (β : ℝ) : ℂ :=
  fieldSum w Y (highFamily S H) β * W R H β * multiplier q L h H₀ η β

/-- Local low branch, before patching onto the circle. -/
def parityLow (w : ℝ → ℝ) (Y : ℝ) (q L h H₀ R H : ℕ) (η : ℝ) (S : Finset Occ) (β : ℝ) : ℂ :=
  fieldSum w Y (lowFamily S H) β * W R H β * multiplier q L h H₀ η β

lemma parityHigh_formula (w : ℝ → ℝ) (Y : ℝ) (q L h H₀ R H : ℕ) (η : ℝ) (S : Finset Occ) (β : ℝ) :
    parityHigh w Y q L h H₀ R H η S β = -parityGauss q * fieldSum w Y (highFamily S H) β * W R H β *
      highCutoff L η (point q + β) * E8.lacunary (point q + β) L ^ h * E8.LowBlock.Q₀ H₀ (point q + β) := by
  unfold parityHigh multiplier
  ac_rfl

lemma parityLow_formula (w : ℝ → ℝ) (Y : ℝ) (q L h H₀ R H : ℕ) (η : ℝ) (S : Finset Occ) (β : ℝ) :
    parityLow w Y q L h H₀ R H η S β = -parityGauss q * fieldSum w Y (lowFamily S H) β * W R H β *
      highCutoff L η (point q + β) * E8.lacunary (point q + β) L ^ h * E8.LowBlock.Q₀ H₀ (point q + β) := by
  unfold parityLow multiplier
  ac_rfl

/-- The Fourier basis expressed in local coordinates at the parity centre. -/
def betaFourier (n : ℤ) (q : ℕ) (β : ℝ) : ℂ := E8.circleExp (-(n : ℝ) * (point q + β))

lemma betaFourier_norm (n : ℤ) (q : ℕ) (β : ℝ) : ‖betaFourier n q β‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- The local Fourier coefficient is bounded by the branch's absolute integral, also
for a branch already truncated by a measurable mask. -/
lemma betaCoefficient_bound (f : ℝ → ℂ) (n : ℤ) (q : ℕ) {a b : ℝ} (hab : a ≤ b) :
    ‖∫ β : ℝ in a..b, f β * betaFourier n q β‖ ≤ ∫ β : ℝ in a..b, ‖f β‖ := by
  simpa only [norm_mul, betaFourier_norm, mul_one] using
    (intervalIntegral.norm_integral_le_integral_norm (f := fun β => f β * betaFourier n q β) hab)

lemma low_beta_coefficient_eq (w : ℝ → ℝ) (Y P : ℝ) (q L h H₀ R H : ℕ) (η : ℝ)
    (hq : q = 1 ∨ q = 2) (hP : 0 ≤ P) (hY : 0 ≤ Y) (S : Finset Occ) (n : ℤ) :
    germCoefficient w Y R H (lowFamily S H)
      ((localGerm q L h H₀ η P Y hq hP hY).withCoefficient n (point q) 1 (by norm_num)) =
      ∫ β : ℝ in -(2 * P / ((q : ℝ) * Y))..2 * P / ((q : ℝ) * Y),
        parityLow w Y q L h H₀ R H η S β * betaFourier n q β := by
  unfold germCoefficient
  apply intervalIntegral.integral_congr
  intro β _
  simp only [germTerm, localGerm, symmetricGerm, ArcGerm.withCoefficient, parityLow, betaFourier, mul_one]
  ac_rfl

def radius (q : ℕ) (P Y : ℝ) : ℝ := 2 * P / ((q : ℝ) * Y)

lemma parityHigh_normSq_intervalIntegrable {w : ℝ → ℝ} (hw : Continuous w) {Y P : ℝ}
    (hY : 0 < Y) (hP : 0 ≤ P) (q L h H₀ R H : ℕ) (η : ℝ) (hq : q = 1 ∨ q = 2) (S : Finset Occ) :
    IntervalIntegrable (fun β => ‖parityHigh w Y q L h H₀ R H η S β‖ ^ 2) volume
      (-radius q P Y) (radius q P Y) :=
  germNormPow_intervalIntegrable hw hY R H (highFamily S H) (localGerm q L h H₀ η P Y hq hP hY.le) 2

lemma parityLow_norm_intervalIntegrable {w : ℝ → ℝ} (hw : Continuous w) {Y P : ℝ}
    (hY : 0 < Y) (hP : 0 ≤ P) (q L h H₀ R H : ℕ) (η : ℝ) (hq : q = 1 ∨ q = 2) (S : Finset Occ) :
    IntervalIntegrable (fun β => ‖parityLow w Y q L h H₀ R H η S β‖) volume
      (-radius q P Y) (radius q P Y) := by
  exact (germTerm_intervalIntegrable hw hY R H (lowFamily S H)
    (localGerm q L h H₀ η P Y hq hP hY.le)).norm

lemma radius_one (P Y : ℝ) : radius 1 P Y = 2 * P / Y := by simp [radius]
lemma radius_two (P Y : ℝ) : radius 2 P Y = P / Y := by
  by_cases hy : Y = 0
  · simp [radius, hy]
  unfold radius
  push_cast
  field_simp [hy]

set_option maxHeartbeats 1000000 in
/-- The actual local branches at the two paper windows. The low estimate is a sum of
absolute integrals, so each branch may also be truncated pointwise before translation. -/
theorem local_two_arc_bounds (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C Y₀ Hmin : ℝ, 0 < C ∧ ∀ (Y : ℝ) (b₁ L h H₀ : ℕ), Y₀ ≤ Y → Hmin ≤ (2 : ℝ) ^ b₁ →
      32 * (2 : ℝ) ^ b₁ ≤ Y →
      let H : ℕ := 2 ^ b₁
      let R := blockStep Y H
      let P := Y ^ (3 / 50 : ℝ)
      let T := Y ^ (79 / 500 : ℝ)
      Even R ∧ ∃ hglobal : (retainedZeroOccurrences P T).Finite,
        let S := hglobal.toFinset.filter (fun z => (z.1 : ℕ) = 1)
        ((∫ β : ℝ in -radius 1 P Y..radius 1 P Y,
          ‖parityHigh w Y 1 L h H₀ R H E8.digitEta S β‖ ^ 2) +
        (∫ β : ℝ in -radius 2 P Y..radius 2 P Y,
          ‖parityHigh w Y 2 L h H₀ R H E8.digitEta S β‖ ^ 2) ≤ C * Y / Real.sqrt (H : ℝ)) ∧
        ((∫ β : ℝ in -radius 1 P Y..radius 1 P Y,
          ‖parityLow w Y 1 L h H₀ R H E8.digitEta S β‖) +
        (∫ β : ℝ in -radius 2 P Y..radius 2 P Y,
          ‖parityLow w Y 2 L h H₀ R H E8.digitEta S β‖) ≤ 1 / 2) := by
  obtain ⟨C, hC, hHigh⟩ := high_zeta_two_arcs hI4 hw hsupp
  obtain ⟨Y₁, Hmin, hLow⟩ := low_zeta_L1_two_arcs hI4 hI5 hw hsupp
  refine ⟨C, max Y₁ ((3 : ℝ) ^ (500 : ℕ)), Hmin, hC, ?_⟩
  intro Y b₁ L h H₀ hY hH hscale
  let H : ℕ := 2 ^ b₁
  let R := blockStep Y H
  let P := Y ^ (3 / 50 : ℝ)
  let T := Y ^ (79 / 500 : ℝ)
  let Q : ℝ := ⌈2 * T⌉₊
  have hcast : (H : ℝ) = (2 : ℝ) ^ b₁ := by dsimp [H]; norm_cast
  have hsize : 32 * (H : ℝ) ≤ Y := by rwa [hcast]
  have hlargeH : Hmin ≤ (H : ℝ) := by rwa [hcast]
  have d : DensityScale Y P T Q := paperDensityScale Y ((le_max_right _ _).trans hY)
  have hYpos : 0 < Y := zero_lt_one.trans d.one_lt
  have hP : 0 ≤ P := Real.rpow_nonneg hYpos.le _
  have hHpos : 0 < H := pow_pos (by norm_num) _
  obtain ⟨he, hb⟩ := blockStep_scale hHpos hsize
  have hg := retainedZeroOccurrences_finite hI4 d.one_lt d.p_le d.t_le d.q_ge d.q_le
  let S := hg.toFinset.filter (fun z => (z.1 : ℕ) = 1)
  have hS : (↑S : Set Occ) ⊆ retainedZeta P T := by
    intro z hz
    obtain ⟨hza, hzb⟩ := mem_filter.1 hz
    exact ⟨hg.mem_toFinset.1 hza, hzb⟩
  let A₀ := localGerm 1 L h H₀ E8.digitEta P Y (.inl rfl) hP hYpos.le
  let A₁ := localGerm 2 L h H₀ E8.digitEta P Y (.inr rfl) hP hYpos.le
  have hh := hHigh d hb S hS A₀ A₁
  have hl := hLow ((le_max_left _ _).trans hY) hlargeH d hb S hS A₀ A₁
  exact ⟨he, hg, hh, hl⟩

lemma circleExp_eq_ee (x : ℝ) : E8.circleExp x = E5.ee x := by
  unfold E8.circleExp E5.ee
  push_cast
  congr 1
  ring

lemma betaFourier_eq_ee (n : ℤ) (q : ℕ) (β : ℝ) :
    betaFourier n q β = E5.ee (-(n : ℝ) * (point q + β)) := circleExp_eq_ee _

/-- At a reduced parity centre the actual coefficient in `Gauss.zeroCoeff` is the
checked sign `+1` or `−1`; the conductor-one character is unique. -/
theorem zeroCoeff_eq_parityGauss {q a : ℕ} (hq : q = 1 ∨ q = 2) (ha : a.Coprime q)
    (χ : DirichletCharacter ℂ 1) : E8.Gauss.zeroCoeff χ q a = parityGauss q := by
  classical
  have hφ : Nat.totient q = 1 := by rcases hq with rfl | rfl <;> simp [Nat.totient_two]
  have hχ : (1 : DirichletCharacter ℂ q) (a : ZMod q) = 1 :=
    MulChar.one_apply ((ZMod.isUnit_iff_coprime a q).2 ha)
  have hGauss : E8.Gauss.gaussRange q (1 : DirichletCharacter ℂ q) = parityGauss q := by
    unfold E8.Gauss.gaussRange parityGauss
    apply sum_congr rfl
    intro j _
    by_cases hj : j.Coprime q
    · rw [ite_eq_left hj, MulChar.one_apply ((ZMod.isUnit_iff_coprime j q).2 hj), one_mul, circleExp_eq_ee]
    · rw [ite_eq_right hj, (1 : DirichletCharacter ℂ q).map_nonunit
        (mt (ZMod.isUnit_iff_coprime j q).1 hj), zero_mul]
  rw [DirichletCharacter.level_one χ]
  unfold E8.Gauss.zeroCoeff
  rw [dite_eq_left (one_dvd q), inv_one, DirichletCharacter.changeLevel_one, hχ, hGauss, hφ,
    Nat.cast_one, one_mul, div_one]

lemma occurrence_zeroCoeff_eq_parityGauss {z : Occ} (hz : (z.1 : ℕ) = 1)
    {q a : ℕ} (hq : q = 1 ∨ q = 2) (ha : a.Coprime q) :
    E8.Gauss.zeroCoeff z.2.1 q a = parityGauss q := by
  rcases z with ⟨r, χ, ρ, n⟩
  have hr : r = (1 : ℕ+) := by exact_mod_cast hz
  subst r
  exact zeroCoeff_eq_parityGauss hq ha χ

/-- The occurrence sum from the explicit formula, transported from `archWindowF`
to the actual oscillatory field used in the local estimates. -/
theorem weighted_archWindow_sum_eq {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) {q a : ℕ} (hq : q = 1 ∨ q = 2)
    (ha : a.Coprime q) (S : Finset Occ) (hS : ∀ z ∈ S, (z.1 : ℕ) = 1) (β : ℝ) :
    ∑ z ∈ S, E8.Gauss.zeroCoeff z.2.1 q a * E8.archWindowF w Y β (location z) =
      parityGauss q * fieldSum w Y S β := by
  rw [fieldSum, mul_sum]
  apply sum_congr rfl
  intro z hz
  rw [occurrence_zeroCoeff_eq_parityGauss (hS z hz) hq ha, archWindowF_eq_oscillation_zeroIntegral hY hsupp]

/-- The common translated weight used by the global gluer, with its exact arguments. -/
def paperWeight (L h H₀ R H₁ : ℕ) (α : ℝ) : ℂ :=
  (E8.lacunary α L) ^ h * E8.LowBlock.Q₀ H₀ α * W R H₁ α

/-- High branch in terms of the explicit-formula occurrence sum and translated full weight. -/
theorem parityHigh_eq_archWindow {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) {q a : ℕ} (hq : q = 1 ∨ q = 2)
    (ha : a.Coprime q) (L h H₀ R H₁ : ℕ) (hR : Even R) (η : ℝ)
    (S : Finset Occ) (hS : ∀ z ∈ S, (z.1 : ℕ) = 1) (β : ℝ) :
    parityHigh w Y q L h H₀ R H₁ η S β =
      -(∑ z ∈ highFamily S H₁, E8.Gauss.zeroCoeff z.2.1 q a * E8.archWindowF w Y β (location z)) *
        highCutoff L η (point q + β) * paperWeight L h H₀ R H₁ (point q + β) := by
  have hsub : ∀ z ∈ highFamily S H₁, (z.1 : ℕ) = 1 := fun z hz => hS z (highFamily_subset S H₁ hz)
  have hpt : point q = 0 ∨ point q = 1 / 2 := by rcases hq with rfl | rfl <;> simp [point]
  rw [parityHigh_formula, weighted_archWindow_sum_eq hY hsupp hq ha _ hsub, paperWeight, W_at_parity R H₁ hR hpt]
  rw [← neg_mul]
  ac_rfl

/-- Low branch in terms of the explicit-formula occurrence sum and translated full weight. -/
theorem parityLow_eq_archWindow {w : ℝ → ℝ} {Y : ℝ} (hY : 0 < Y)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) {q a : ℕ} (hq : q = 1 ∨ q = 2)
    (ha : a.Coprime q) (L h H₀ R H₁ : ℕ) (hR : Even R) (η : ℝ)
    (S : Finset Occ) (hS : ∀ z ∈ S, (z.1 : ℕ) = 1) (β : ℝ) :
    parityLow w Y q L h H₀ R H₁ η S β =
      -(∑ z ∈ lowFamily S H₁, E8.Gauss.zeroCoeff z.2.1 q a * E8.archWindowF w Y β (location z)) *
        highCutoff L η (point q + β) * paperWeight L h H₀ R H₁ (point q + β) := by
  have hsub : ∀ z ∈ lowFamily S H₁, (z.1 : ℕ) = 1 := fun z hz => hS z (lowFamily_subset S H₁ hz)
  have hpt : point q = 0 ∨ point q = 1 / 2 := by rcases hq with rfl | rfl <;> simp [point]
  rw [parityLow_formula, weighted_archWindow_sum_eq hY hsupp hq ha _ hsub, paperWeight, W_at_parity R H₁ hR hpt]
  rw [← neg_mul]
  ac_rfl

end
end E8.ParityLocal
