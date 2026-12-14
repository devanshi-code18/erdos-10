import E8.Oscillation
import E8.ParityArc
import E8.ZeroMass

/-! # Concrete Step 5 on the two parity arcs

The integrals use local `β` coordinates. Each arc carries a measurable multiplier
of norm at most one (mask, remaining blocks, Gauss sign, and coefficient phase).
The partition and translation back to the circle are separate from this module.
-/

namespace E8.ParityConcrete

open Finset MeasureTheory Filter
open scoped Interval
open E8.Oscillation E8.ParityArc

noncomputable section

abbrev Occ := DirichletZeroOccurrence

def location (z : Occ) : ℂ := z.2.2.1

def height (z : Occ) : ℝ := 1 + |(location z).im|

def weight (Y : ℝ) (z : Occ) : ℝ := Y ^ (occurrenceRealPart z - 1)

def retainedZeta (P T : ℝ) : Set Occ :=
  {z | z ∈ retainedZeroOccurrences P T ∧ (z.1 : ℕ) = 1}

def highFamily (S : Finset Occ) (H : ℕ) : Finset Occ := S.filter (fun z => Real.sqrt (H : ℝ) < height z)

def lowFamily (S : Finset Occ) (H : ℕ) : Finset Occ := S.filter (fun z => height z ≤ Real.sqrt (H : ℝ))

def smallFamily (S : Finset Occ) (V₀ : ℝ) : Finset Occ := S.filter (fun z => height z < V₀)

def middleFamily (S : Finset Occ) (V₀ : ℝ) : Finset Occ := S.filter (fun z => V₀ ≤ height z)

structure DensityScale (Y P T Q : ℝ) : Prop where
  one_lt : 1 < Y
  p_le : P ≤ Q
  t_le : T ≤ Q
  q_ge : 3 ≤ Q
  q_le : Q ≤ Y ^ (4 / 25 : ℝ)

structure BlockScale (Y : ℝ) (R H : ℕ) : Prop where
  r_pos : 0 < R
  h_pos : 0 < H
  lower : Y ≤ 32 * (R : ℝ) * H
  upper : 16 * (R : ℝ) * H ≤ Y

/-- Remaining factors on one of the two translated parity arcs. -/
structure ArcGerm where
  left : ℝ
  right : ℝ
  ordered : left ≤ right
  multiplier : ℝ → ℂ
  measurable : Measurable multiplier
  bounded : ∀ x, ‖multiplier x‖ ≤ 1

def fieldSum (w : ℝ → ℝ) (Y : ℝ) (S : Finset Occ) (x : ℝ) : ℂ :=
  ∑ z ∈ S, zeroIntegral w Y (location z) x

def germTerm (w : ℝ → ℝ) (Y : ℝ) (R H : ℕ) (S : Finset Occ) (A : ArcGerm) (x : ℝ) : ℂ :=
  fieldSum w Y S x * W R H x * A.multiplier x

def germEnergy (w : ℝ → ℝ) (Y : ℝ) (R H : ℕ) (S : Finset Occ) (A : ArcGerm) : ℝ :=
  ∫ x : ℝ in A.left..A.right, ‖germTerm w Y R H S A x‖ ^ 2

def germCoefficient (w : ℝ → ℝ) (Y : ℝ) (R H : ℕ) (S : Finset Occ) (A : ArcGerm) : ℂ :=
  ∫ x : ℝ in A.left..A.right, germTerm w Y R H S A x

def singleCoefficient (w : ℝ → ℝ) (Y : ℝ) (R H : ℕ) (A : ArcGerm) (z : Occ) : ℂ :=
  ∫ x : ℝ in A.left..A.right, zeroIntegral w Y (location z) x * W R H x * A.multiplier x

def lowShape (V : ℝ) : ℝ := (1 + 16 * Real.log V) / Real.sqrt V + 16 / V ^ 2

lemma height_ge_one (z : Occ) : 1 ≤ height z := by unfold height; linarith [abs_nonneg (location z).im]

lemma weight_pos {Y : ℝ} (hY : 0 < Y) (z : Occ) : 0 < weight Y z := Real.rpow_pos_of_pos hY _

lemma amplitude_eq (K Y : ℝ) (hY : 0 < Y) (z : Occ) :
    K * Y ^ (location z).re = Y * (K * weight Y z) := by
  have hh : Y ^ (location z).re = Y ^ ((location z).re - 1) * Y := by
    calc
      Y ^ (location z).re = Y ^ ((location z).re - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add hY, Real.rpow_one]
  rw [hh]
  change K * (Y ^ ((location z).re - 1) * Y) = Y * (K * Y ^ ((location z).re - 1))
  ring

lemma retained_real_mem {P T : ℝ} {z : Occ} (hz : z ∈ retainedZeta P T) :
    (location z).re ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hz.1.2.2.1.1.le, hz.1.2.2.1.2.1.le⟩

lemma retained_location_ne_one {P T : ℝ} {z : Occ} (hz : z ∈ retainedZeta P T) : location z ≠ 1 := by
  intro h
  have hh : (location z).re < 1 := hz.1.2.2.1.2.1
  rw [h] at hh
  norm_num at hh

lemma retained_is_zetaZero {P T : ℝ} {z : Occ} (hz : z ∈ retainedZeta P T) :
    riemannZeta (location z) = 0 := by
  rcases z with ⟨r, χ, ρ, n⟩
  have hr : r = (1 : ℕ+) := by exact_mod_cast hz.2
  subst r
  have hz' : χ.LFunction ρ = 0 := hz.1.2.2.1.2.2
  have he : χ.LFunction = riemannZeta := DirichletCharacter.LFunction_modOne_eq
  rw [he] at hz'
  exact hz'

lemma retainedZeta_finite (hI4 : I4) {Y P T Q : ℝ} (d : DensityScale Y P T Q) :
    (retainedZeta P T).Finite :=
  (retainedZeroOccurrences_finite hI4 d.one_lt d.p_le d.t_le d.q_ge d.q_le).subset (fun _ hz => hz.1)

lemma fieldSum_continuous {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y) (S : Finset Occ) :
    Continuous (fieldSum w Y S) :=
  continuous_finsetSum _ (fun z _ => zeroIntegral_continuous hw hY (location z))

private lemma intervalIntegrable_mul_germ {𝕜 : Type*} [RCLike 𝕜] {f g : ℝ → 𝕜} {a b : ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : Measurable g) (hb : ∀ x, ‖g x‖ ≤ 1) :
    IntervalIntegrable (fun x => f x * g x) volume a b :=
  ⟨hf.1.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb),
    hf.2.mul_bdd hg.aestronglyMeasurable (ae_of_all _ hb)⟩

lemma singleCoefficient_integrable {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (A : ArcGerm) (z : Occ) : IntervalIntegrable
      (fun x => zeroIntegral w Y (location z) x * W R H x * A.multiplier x) volume A.left A.right :=
  intervalIntegrable_mul_germ
    (((zeroIntegral_continuous hw hY (location z)).mul (W_continuous R H)).intervalIntegrable A.left A.right)
    A.measurable A.bounded

lemma germCoefficient_eq_sum {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) :
    germCoefficient w Y R H S A = ∑ z ∈ S, singleCoefficient w Y R H A z := by
  unfold germCoefficient germTerm fieldSum singleCoefficient
  simp_rw [Finset.sum_mul]
  exact intervalIntegral.integral_finsetSum (fun z _ => singleCoefficient_integrable hw hY R H A z)

lemma germEnergy_le_unmasked {w : ℝ → ℝ} (hw : Continuous w) {Y : ℝ} (hY : 0 < Y)
    (R H : ℕ) (S : Finset Occ) (A : ArcGerm) :
    germEnergy w Y R H S A ≤ ∫ x : ℝ in A.left..A.right,
      ‖∑ z ∈ S, zeroIntegral w Y (location z) x * W R H x‖ ^ 2 := by
  let f : ℝ → ℂ := fun x => fieldSum w Y S x * W R H x
  have hfc : Continuous f := (fieldSum_continuous hw hY S).mul (W_continuous R H)
  have hG : Measurable (fun x => ‖A.multiplier x‖ ^ 2) := A.measurable.norm.pow_const 2
  have hG1 (x : ℝ) : ‖‖A.multiplier x‖ ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simpa using pow_le_pow_left₀ (norm_nonneg _) (A.bounded x) 2
  have hfI : IntervalIntegrable (fun x => ‖f x‖ ^ 2) volume A.left A.right := hfc.norm.pow 2 |>.intervalIntegrable _ _
  unfold germEnergy germTerm
  change (∫ x : ℝ in A.left..A.right, ‖f x * A.multiplier x‖ ^ 2) ≤ _
  simp_rw [norm_mul, mul_pow]
  have hI := intervalIntegrable_mul_germ hfI hG hG1
  have hle : (∫ x : ℝ in A.left..A.right, ‖f x‖ ^ 2 * ‖A.multiplier x‖ ^ 2) ≤
      ∫ x : ℝ in A.left..A.right, ‖f x‖ ^ 2 := by
    apply intervalIntegral.integral_mono_on A.ordered hI hfI
    intro x _
    have hpow : ‖A.multiplier x‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (A.bounded x) 2
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hpow (sq_nonneg ‖f x‖)
  refine hle.trans_eq ?_
  apply intervalIntegral.integral_congr
  intro x _
  change ‖f x‖ ^ 2 = ‖∑ z ∈ S, zeroIntegral w Y (location z) x * W R H x‖ ^ 2
  rw [← Finset.sum_mul (s := S)]
  rfl

def UniformZeroBounds (w : ℝ → ℝ) (K : ℝ) : Prop :=
  ∀ (Y : ℝ) (ρ : ℂ) (β : ℝ), 0 < Y → ρ.re ∈ Set.Icc (0 : ℝ) 1 →
    ‖zeroIntegral w Y ρ β‖ ≤ K * Y ^ ρ.re / Real.sqrt (1 + |ρ.im|) ∧
    (1 + |ρ.im| < Y * |β| → ‖zeroIntegral w Y ρ β‖ ≤ K * Y ^ ρ.re / (Y * |β|) ^ 2)

lemma exists_positive_zeroBounds {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) : ∃ K : ℝ, 0 < K ∧ UniformZeroBounds w K := by
  obtain ⟨K, hK, hh⟩ := zeroIntegral_bounds hw hsupp
  refine ⟨K + 1, by positivity, ?_⟩
  intro Y ρ β hY hρ
  have hmono := mul_le_mul_of_nonneg_right (show K ≤ K + 1 by linarith) (Real.rpow_nonneg hY.le ρ.re)
  refine ⟨(hh Y ρ β hY hρ).1.trans (div_le_div_of_nonneg_right hmono (Real.sqrt_nonneg _)), ?_⟩
  intro hβ
  exact ((hh Y ρ β hY hρ).2.1 hβ).trans (div_le_div_of_nonneg_right hmono (sq_nonneg _))

lemma retained_envelope {w : ℝ → ℝ} {K Y P T : ℝ} (hw : Continuous w)
    (hB : UniformZeroBounds w K) (hY : 0 < Y) {z : Occ} (hz : z ∈ retainedZeta P T) :
    OscillatoryEnvelope Y (Y * (K * weight Y z)) (height z) 1 (zeroIntegral w Y (location z)) := by
  rw [← amplitude_eq K Y hY z]
  refine ⟨zeroIntegral_continuous hw hY _, fun x => (hB Y _ x hY (retained_real_mem hz)).1, ?_⟩
  intro x hx
  have hlt : height z < Y * |x| := by
    have h := (div_lt_iff₀ hY).1 hx
    simpa only [one_mul, mul_comm |x| Y] using h
  exact (hB Y _ x hY (retained_real_mem hz)).2 hlt

lemma highFamily_subset (S : Finset Occ) (H : ℕ) : highFamily S H ⊆ S := filter_subset _ _
lemma lowFamily_subset (S : Finset Occ) (H : ℕ) : lowFamily S H ⊆ S := filter_subset _ _
lemma smallFamily_subset (S : Finset Occ) (V₀ : ℝ) : smallFamily S V₀ ⊆ S := filter_subset _ _
lemma middleFamily_subset (S : Finset Occ) (V₀ : ℝ) : middleFamily S V₀ ⊆ S := filter_subset _ _

/-- Single parity-arc high energy with the actual `Y^(Re ρ−1)` weights. -/
theorem highEnergy_of_mass {w : ℝ → ℝ} {K Y P T M : ℝ} (hw : Continuous w)
    (hK : 0 < K) (hB : UniformZeroBounds w K) (hY : 0 < Y) {R H : ℕ} (b : BlockScale Y R H)
    (S : Finset Occ) (hS : (↑S : Set Occ) ⊆ retainedZeta P T)
    (hM : ∑ z ∈ S, weight Y z ≤ M) (A : ArcGerm) :
    germEnergy w Y R H (highFamily S H) A ≤ 36 * (K * M) ^ 2 * Y / Real.sqrt (H : ℝ) := by
  let U := highFamily S H
  have hs (z : Occ) (hz : z ∈ U) : z ∈ retainedZeta P T := hS (highFamily_subset S H hz)
  let p (z : Occ) := K * weight Y z
  have hp (z : Occ) (_hz : z ∈ U) : 0 < p z := mul_pos hK (weight_pos hY z)
  have htotal : ∑ z ∈ U, p z ≤ K * M := by
    change (∑ z ∈ U, K * weight Y z) ≤ _
    rw [← mul_sum]
    apply mul_le_mul_of_nonneg_left _ hK.le
    exact (sum_le_sum_of_subset_of_nonneg (highFamily_subset S H) (fun z _ _ => (weight_pos hY z).le)).trans hM
  have hV (z : Occ) (hz : z ∈ U) : 1 ≤ height z ∧ Real.sqrt (H : ℝ) ≤ height z :=
    ⟨height_ge_one z, ((mem_filter.1 hz).2).le⟩
  have hmain := high_zeros_square_on U R H b.r_pos b.h_pos hY (by norm_num : (1 : ℝ) ≤ 1) A.ordered b.lower
    p height (fun z => zeroIntegral w Y (location z)) hp htotal hV (fun z hz => retained_envelope hw hB hY (hs z hz))
  exact (germEnergy_le_unmasked hw hY R H U A).trans (hmain.trans_eq (by ring))

/-- Total high-zero energy in exactly the two local parity windows. No extra factor for
zero count is introduced; the square of the weighted I4 mass controls the sum. -/
theorem high_zeta_two_arcs (hI4 : I4) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Y P T Q : ℝ} {R H : ℕ}, DensityScale Y P T Q → BlockScale Y R H →
      ∀ (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T → ∀ A₀ A₁ : ArcGerm,
        germEnergy w Y R H (highFamily S H) A₀ + germEnergy w Y R H (highFamily S H) A₁ ≤
          C * Y / Real.sqrt (H : ℝ) := by
  obtain ⟨K, hK, hB⟩ := exists_positive_zeroBounds hw hsupp
  obtain ⟨M, hM, hm⟩ := retainedZero_weighted hI4
  refine ⟨72 * (K * M) ^ 2, by positivity, ?_⟩
  intro Y P T Q R H d b S hS A₀ A₁
  have hmass : ∑ z ∈ S, weight Y z ≤ M :=
    hm d.one_lt d.p_le d.t_le d.q_ge d.q_le S (fun z hz => (hS hz).1)
  have hY : 0 < Y := zero_lt_one.trans d.one_lt
  have he₀ := highEnergy_of_mass hw.continuous hK hB hY b S hS hmass A₀
  have he₁ := highEnergy_of_mass hw.continuous hK hB hY b S hS hmass A₁
  exact (add_le_add he₀ he₁).trans_eq (by ring)

/-- A low zero's coefficient, with `K * Y^(Re ρ−1)` as the individual amplitude weight. -/
lemma low_single_coefficient {w : ℝ → ℝ} {K Y P T : ℝ} (hw : Continuous w) (hK : 0 < K)
    (hB : UniformZeroBounds w K) (hY : 0 < Y) {R H : ℕ} (b : BlockScale Y R H)
    (A : ArcGerm) {z : Occ} (hz : z ∈ retainedZeta P T) (hV : height z ≤ Real.sqrt (H : ℝ)) :
    ‖singleCoefficient w Y R H A z‖ ≤
      2 * (K * weight Y z) * (lowShape (height z) + 1 / (H : ℝ)) := by
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast b.h_pos
  have hSq : (1 : ℝ) ≤ Real.sqrt (H : ℝ) := by simpa using Real.sqrt_le_sqrt hH1
  have hA : 0 ≤ Y * (K * weight Y z) := mul_nonneg hY.le (mul_nonneg hK.le (weight_pos hY _).le)
  have hh := low_zero_coefficient_on R H b.r_pos b.h_pos hY (height_ge_one z) (by norm_num : (1 : ℝ) ≤ 1)
    hA hV hSq A.ordered b.lower b.upper (retained_envelope hw hB hY hz) A.bounded
    (singleCoefficient_integrable hw hY R H A z)
  change ‖singleCoefficient w Y R H A z‖ ≤ _ at hh
  rw [mul_div_cancel_left₀ _ hY.ne'] at hh
  simpa only [lowShape, one_mul, add_assoc] using hh

/-- A uniform count for the bounded-height subfamily, independent of `Y,P,T`.
Only conductor one remains, so a fixed I4 size parameter is enough. -/
lemma boundedHeight_count (hI4 : I4) (V₀ : ℝ) :
    ∃ N : ℕ, ∀ {P T : ℝ} (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T →
      (∀ z ∈ S, height z ≤ V₀) → S.card ≤ N := by
  obtain ⟨C, _hC, hden⟩ := hI4 (1 / 10) (by norm_num)
  let Q := max 3 V₀
  let N := ⌊C * Q ^ ((6 + (1 / 10 : ℝ)) * (1 - (4 / 5 : ℝ)))⌋₊
  have hQ : 3 ≤ Q := le_max_left _ _
  refine ⟨N, ?_⟩
  intro P T S hS hV
  by_cases hne : S.Nonempty
  · obtain ⟨z₀, hz₀, hmin⟩ := S.exists_min_image occurrenceRealPart hne
    let σ := occurrenceRealPart z₀
    have hσ : (4 / 5 : ℝ) < σ := (hS hz₀).1.2.2.2.1
    have hs : (↑S : Set Occ) ⊆ densityZeroOccurrences σ Q := by
      intro z hmem
      have hz := hS hmem
      obtain ⟨_, hprim, hzero, _, _, hmult⟩ := hz.1
      refine ⟨?_, hprim, hzero, hmin z hmem, ?_, hmult⟩
      · rw [hz.2, Nat.cast_one]
        linarith
      · change |(location z).im| ≤ Q
        have hheight := hV z hmem
        have hh : |(location z).im| ≤ V₀ := le_trans (by unfold height; linarith) hheight
        exact hh.trans (le_max_right _ _)
    have hh := (Set.encard_mono hs).trans (hden σ Q hσ hQ)
    rw [Set.encard_coe_eq_coe_finsetCard] at hh
    have hpow : Q ^ ((6 + (1 / 10 : ℝ)) * (1 - σ)) ≤
        Q ^ ((6 + (1 / 10 : ℝ)) * (1 - (4 / 5 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (ENat.natCast_le_natCast.mp hh).trans (Nat.floor_mono (mul_le_mul_of_nonneg_left hpow _hC.le))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

lemma retained_small_weight {Y P T V₀ δ : ℝ} (hY : 1 ≤ Y) {z : Occ}
    (hz : z ∈ retainedZeta P T) (hV : height z ≤ V₀)
    (hgap : ∀ ρ : ℂ, ρ ≠ 1 → |ρ.im| ≤ V₀ → riemannZeta ρ = 0 → ρ.re ≤ 1 - δ) :
    weight Y z ≤ Y ^ (-δ) := by
  have hγ : |(location z).im| ≤ V₀ := le_trans (by unfold height; linarith) hV
  have hs := hgap (location z) (retained_location_ne_one hz) hγ (retained_is_zetaZero hz)
  apply Real.rpow_le_rpow_of_exponent_le hY
  change (location z).re - 1 ≤ -δ
  linarith

lemma lowShape_le {V V₀ H : ℝ} (hV : 1 ≤ V) (hVV : V ≤ V₀) (hH : 1 ≤ H) :
    lowShape V + 1 / H ≤ 18 + 16 * Real.log V₀ := by
  have hV0 : 0 < V := zero_lt_one.trans_le hV
  have hSq : (1 : ℝ) ≤ Real.sqrt V := by simpa using Real.sqrt_le_sqrt hV
  have hV2 : (1 : ℝ) ≤ V ^ 2 := one_le_pow₀ hV
  have hlog : Real.log V ≤ Real.log V₀ := Real.log_le_log hV0 hVV
  have hlog0 : 0 ≤ Real.log V := Real.log_nonneg hV
  have hA : (1 + 16 * Real.log V) / Real.sqrt V ≤ 1 + 16 * Real.log V :=
    div_le_self (by positivity) hSq
  have hB : (16 : ℝ) / V ^ 2 ≤ 16 := div_le_self (by norm_num) hV2
  have hC : (1 : ℝ) / H ≤ 1 := div_le_self zero_le_one hH
  unfold lowShape
  linarith

private lemma norm_two_mul (z : ℂ) : ‖(2 : ℂ) * z‖ = 2 * ‖z‖ := by
  rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]

private lemma norm_sum_le_eighth {S : Finset Occ} {c : Occ → ℂ}
    (h : ‖∑ z ∈ S, (2 : ℂ) * c z‖ ≤ 1 / 4) : ‖∑ z ∈ S, c z‖ ≤ 1 / 8 := by
  rw [← mul_sum, norm_two_mul] at h
  linarith

set_option maxHeartbeats 1000000 in
/-- Each arc contributes at most `1/4` to every low-zero coefficient: `1/8` from
intermediate heights by log-free weighted mass, and `1/8` from bounded heights by I5. -/
theorem low_zeta_one_arc (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ Y₀ H₀ : ℝ, ∀ {Y P T Q : ℝ} {R H : ℕ}, Y₀ ≤ Y → H₀ ≤ (H : ℝ) →
      DensityScale Y P T Q → BlockScale Y R H →
      ∀ (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T → ∀ A : ArcGerm,
        ‖germCoefficient w Y R H (lowFamily S H) A‖ ≤ 1 / 4 := by
  obtain ⟨K, hK, hB⟩ := exists_positive_zeroBounds hw hsupp
  obtain ⟨M, hM, hm⟩ := retainedZero_weighted hI4
  obtain ⟨V₁, H₀, hmid⟩ := intermediate_zero_coefficients_small (ι := Occ) 1 (2 * K * M)
    (by norm_num) (by positivity)
  let V₀ := max 1 V₁
  have hV₀ : 1 ≤ V₀ := le_max_left _ _
  have hV₁ : V₁ ≤ V₀ := le_max_right _ _
  obtain ⟨N, hcnt⟩ := boundedHeight_count hI4 V₀
  obtain ⟨δ, hδ, hgap⟩ := hI5.1 V₀ (by linarith)
  let C := 18 + 16 * Real.log V₀
  have hC : 0 ≤ C := by dsimp [C]; positivity [Real.log_nonneg hV₀]
  obtain ⟨Y₀, hsmall⟩ := eventually_atTop.1
    (bounded_zero_coefficients_small (ι := Occ) δ (4 * K * C) hδ N)
  refine ⟨Y₀, H₀, ?_⟩
  intro Y P T Q R H hYlarge hHlarge d b S hS A
  have hY : 0 < Y := zero_lt_one.trans d.one_lt
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast b.h_pos
  let L := lowFamily S H
  let S₀ := smallFamily L V₀
  let S₁ := middleFamily L V₀
  let c (z : Occ) := singleCoefficient w Y R H A z
  have hLS : L ⊆ S := lowFamily_subset S H
  have hs₀ : S₀ ⊆ L := smallFamily_subset L V₀
  have hs₁ : S₁ ⊆ L := middleFamily_subset L V₀
  have hbnd (z : Occ) (hz : z ∈ L) :
      ‖c z‖ ≤ 2 * (K * weight Y z) * (lowShape (height z) + 1 / (H : ℝ)) :=
    low_single_coefficient hw.continuous hK hB hY b A (hS (hLS hz)) (mem_filter.1 hz).2
  have hVsmall (z : Occ) (hz : z ∈ S₀) : height z ≤ V₀ := (mem_filter.1 hz).2.le
  have hmass : ∑ z ∈ S₁, weight Y z ≤ M := hm d.one_lt d.p_le d.t_le d.q_ge d.q_le S₁
    (fun z hz => (hS (hLS (hs₁ hz))).1)
  have hMmid : ∑ z ∈ S₁, 2 * K * weight Y z ≤ 2 * K * M := by
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left hmass (by positivity)
  have hmid' : ‖∑ z ∈ S₁, c z‖ ≤ 1 / 8 := by
    apply norm_sum_le_eighth
    refine hmid (H : ℝ) hHlarge S₁ (fun z => 2 * K * weight Y z) height (fun z => (2 : ℂ) * c z)
      (fun z hz => by positivity [weight_pos hY z]) hMmid (fun z hz => hV₁.trans (mem_filter.1 hz).2) ?_
    intro z hz
    rw [norm_two_mul]
    have hh := mul_le_mul_of_nonneg_left (hbnd z (hs₁ hz)) (by norm_num : (0 : ℝ) ≤ 2)
    exact hh.trans_eq (by simp only [lowShape, one_mul]; ring)
  have hsmall' : ‖∑ z ∈ S₀, c z‖ ≤ 1 / 8 := by
    apply norm_sum_le_eighth
    refine hsmall Y hYlarge S₀ (fun z => (2 : ℂ) * c z)
      (hcnt S₀ (fun z hz => hS (hLS (hs₀ hz))) hVsmall) ?_
    intro z hz
    have hwgt := retained_small_weight d.one_lt.le (hS (hLS (hs₀ hz))) (hVsmall z hz) hgap
    have hform : lowShape (height z) + 1 / (H : ℝ) ≤ C := lowShape_le (height_ge_one z) (hVsmall z hz) hH
    rw [norm_two_mul]
    calc
      _ ≤ 2 * (2 * (K * weight Y z) * (lowShape (height z) + 1 / (H : ℝ))) :=
        mul_le_mul_of_nonneg_left (hbnd z (hs₀ hz)) (by norm_num)
      _ = (4 * K * weight Y z) * (lowShape (height z) + 1 / (H : ℝ)) := by ring
      _ ≤ (4 * K * weight Y z) * C := mul_le_mul_of_nonneg_left hform (by positivity [weight_pos hY z])
      _ ≤ (4 * K * Y ^ (-δ)) * C :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwgt (by positivity)) hC
      _ = (4 * K * C) * Y ^ (-δ) := by ring
  rw [germCoefficient_eq_sum hw.continuous hY]
  change ‖∑ z ∈ L, c z‖ ≤ _
  have hsplit : (∑ z ∈ S₀, c z) + (∑ z ∈ S₁, c z) = ∑ z ∈ L, c z := by
    simpa only [S₀, S₁, smallFamily, middleFamily, not_lt] using
      sum_filter_add_sum_filter_not L (fun z => height z < V₀) c
  rw [← hsplit]
  exact (norm_add_le _ _).trans ((add_le_add hsmall' hmid').trans_eq (by norm_num))

/-- The low-zero coefficient after combining the two parity arcs has norm at most `1/2`.
The two local multipliers may differ, allowing the parity Gauss signs and Fourier phases. -/
theorem low_zeta_two_arcs (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ Y₀ H₀ : ℝ, ∀ {Y P T Q : ℝ} {R H : ℕ}, Y₀ ≤ Y → H₀ ≤ (H : ℝ) →
      DensityScale Y P T Q → BlockScale Y R H →
      ∀ (S : Finset Occ), (↑S : Set Occ) ⊆ retainedZeta P T → ∀ A₀ A₁ : ArcGerm,
        ‖germCoefficient w Y R H (lowFamily S H) A₀ + germCoefficient w Y R H (lowFamily S H) A₁‖ ≤ 1 / 2 := by
  obtain ⟨Y₀, H₀, h⟩ := low_zeta_one_arc hI4 hI5 hw hsupp
  refine ⟨Y₀, H₀, ?_⟩
  intro Y P T Q R H hy hh d b S hS A₀ A₁
  exact (norm_add_le _ _).trans ((add_le_add (h hy hh d b S hS A₀) (h hy hh d b S hS A₁)).trans_eq (by norm_num))

lemma character_modTwo_eq_one (χ : DirichletCharacter ℂ 2) : χ = 1 := by
  have hcard : Fintype.card (ZMod 2)ˣ = 1 := by rw [ZMod.card_units_eq_totient, Nat.totient_two]
  have hsub : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.1 hcard.le
  ext u
  have hu : u = 1 := @Subsingleton.elim _ hsub u 1
  rw [hu]
  simp

lemma primitive_conductor_of_dvd_two {r : ℕ} (hr : r ∣ 2) {χ : DirichletCharacter ℂ r}
    (hχ : χ.IsPrimitive) : r = 1 := by
  obtain h | h := (Nat.dvd_prime Nat.prime_two).1 hr
  · exact h
  · subst r
    have he : χ = 1 := character_modTwo_eq_one χ
    rw [he, DirichletCharacter.isPrimitive_def, DirichletCharacter.conductor_one] at hχ
    norm_num at hχ

def retainedAtDenominator (P T : ℝ) (q : ℕ) : Set Occ :=
  {z | z ∈ retainedZeroOccurrences P T ∧ (z.1 : ℕ) ∣ q}

/-- For either parity denominator, the retained Dirichlet family is exactly the zeta family. -/
theorem retainedAt_parity_eq (P T : ℝ) {q : ℕ} (hq : q = 1 ∨ q = 2) :
    retainedAtDenominator P T q = retainedZeta P T := by
  ext z
  constructor
  · intro hz
    refine ⟨hz.1, ?_⟩
    rcases hq with rfl | rfl
    · exact Nat.dvd_one.mp hz.2
    · exact primitive_conductor_of_dvd_two hz.2 hz.1.2.1
  · intro hz
    exact ⟨hz.1, by rw [hz.2]; exact one_dvd _⟩

/-- The Gauss factors of the induced trivial characters at the parity denominators. -/
def parityGauss (q : ℕ) : ℂ :=
  ∑ j ∈ range q, if Nat.Coprime j q then E8.circleExp ((j : ℝ) / q) else 0

lemma parityGauss_one : parityGauss 1 = 1 := by simp [parityGauss, E8.circleExp]

lemma parityGauss_two : parityGauss 2 = -1 := by
  have h0 : ¬ Nat.Coprime 0 2 := by decide
  have h1 : Nat.Coprime 1 2 := Nat.coprime_one_left _
  simp only [parityGauss, sum_range_succ, range_zero, sum_empty, h0, ite_false, zero_add]
  unfold E8.circleExp
  have hπ : (2 : ℝ) * Real.pi * ((1 : ℕ) / ((2 : ℕ) : ℝ)) = Real.pi := by push_cast; ring
  rw [hπ, Complex.exp_pi_mul_I, ite_eq_left h1]

lemma parityGauss_norm {q : ℕ} (hq : q = 1 ∨ q = 2) : ‖parityGauss q‖ = 1 := by
  rcases hq with rfl | rfl <;> simp [parityGauss_one, parityGauss_two]

/-- Translating either parity germ leaves the high block unchanged. -/
theorem W_at_parity (R H : ℕ) (hR : Even R) {a : ℝ} (ha : a = 0 ∨ a = 1 / 2) (β : ℝ) :
    W R H (a + β) = W R H β := by
  rcases ha with rfl | rfl
  · simp
  · rw [add_comm, W_parity R H hR]

/-- The joint statement for the full retained zeta family, not an arbitrary sampled subfamily. -/
theorem parity_step5 (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C Y₀ H₀ : ℝ, 0 < C ∧ ∀ {Y P T Q : ℝ} {R H : ℕ},
      Y₀ ≤ Y → H₀ ≤ (H : ℝ) → DensityScale Y P T Q → BlockScale Y R H →
      ∃ hz : (retainedZeta P T).Finite, ∀ A₀ A₁ : ArcGerm,
        germEnergy w Y R H (highFamily hz.toFinset H) A₀ +
          germEnergy w Y R H (highFamily hz.toFinset H) A₁ ≤ C * Y / Real.sqrt (H : ℝ) ∧
        ‖germCoefficient w Y R H (lowFamily hz.toFinset H) A₀ +
          germCoefficient w Y R H (lowFamily hz.toFinset H) A₁‖ ≤ 1 / 2 := by
  obtain ⟨C, hC, high⟩ := high_zeta_two_arcs hI4 hw hsupp
  obtain ⟨Y₀, H₀, low⟩ := low_zeta_two_arcs hI4 hI5 hw hsupp
  refine ⟨C, Y₀, H₀, hC, ?_⟩
  intro Y P T Q R H hY hH d b
  let hz := retainedZeta_finite hI4 d
  let S := hz.toFinset
  have hS : (↑S : Set Occ) ⊆ retainedZeta P T := fun z hm => hz.mem_toFinset.1 hm
  exact ⟨hz, fun A₀ A₁ => ⟨high d b S hS A₀ A₁, low hY hH d b S hS A₀ A₁⟩⟩

/-- The actual high-block spacing, `2^floor(log₂(Y/(16H)))`. -/
def blockStep (Y : ℝ) (H : ℕ) : ℕ := 2 ^ E8.Romanoff.paperLength Y H

/-- The floor spacing is even and has the two-sided `RH` scale from Step 5. -/
theorem blockStep_scale {Y : ℝ} {H : ℕ} (hH : 0 < H) (hY : 32 * (H : ℝ) ≤ Y) :
    Even (blockStep Y H) ∧ BlockScale Y (blockStep Y H) H := by
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have hD : 0 < 16 * (H : ℝ) := by positivity
  let Z := Y / (16 * (H : ℝ))
  have hZ : 2 ≤ Z := (le_div_iff₀ hD).2 (by linarith)
  have hZ0 : 0 < Z := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let u := Real.log Z / Real.log 2
  have hu : 1 ≤ u := (le_div_iff₀ hlog2).2 (by simpa using Real.log_le_log (by norm_num) hZ)
  let L := E8.Romanoff.paperLength Y H
  have hLdef : L = ⌊u⌋₊ := rfl
  have hL : 1 ≤ L := by
    rw [hLdef, Nat.le_floor_iff (by linarith : 0 ≤ u)]
    exact_mod_cast hu
  have hLo : (L : ℝ) ≤ u := by rw [hLdef]; exact Nat.floor_le (by linarith)
  have hHi : u < (L : ℝ) + 1 := by rw [hLdef]; exact Nat.lt_floor_add_one u
  have hPowLo : (2 : ℝ) ^ L ≤ Z := by
    apply (Real.log_le_log_iff (by positivity) hZ0).1
    rw [Real.log_pow]
    exact (le_div_iff₀ hlog2).1 hLo
  have hPowHi : Z < (2 : ℝ) ^ (L + 1) := by
    apply (Real.log_lt_log_iff hZ0 (by positivity)).1
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hlog2).1 hHi
  have hYlo : (2 : ℝ) ^ L * (16 * (H : ℝ)) ≤ Y := (le_div_iff₀ hD).1 hPowLo
  have hYhi : Y < (2 : ℝ) ^ (L + 1) * (16 * (H : ℝ)) := (div_lt_iff₀ hD).1 hPowHi
  rw [pow_succ] at hYhi
  have hcast : (blockStep Y H : ℝ) = (2 : ℝ) ^ L := by unfold blockStep; push_cast; rfl
  refine ⟨Nat.even_pow.2 ⟨even_two, by omega⟩, ⟨by unfold blockStep; exact pow_pos (by norm_num) _, hH, ?_, ?_⟩⟩
  · rw [hcast]; linarith only [hYhi]
  · rw [hcast]; linarith only [hYlo]

/-- The Step 3 size inequalities for the paper's exact `P,T,Q`. -/
theorem paperDensityScale (Y : ℝ) (hYbig : (3 : ℝ) ^ (500 : ℕ) ≤ Y) :
    DensityScale Y (Y ^ (3 / 50 : ℝ)) (Y ^ (79 / 500 : ℝ))
      (⌈2 * Y ^ (79 / 500 : ℝ)⌉₊ : ℝ) := by
  have hY : 1 < Y := lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by decide)) hYbig
  have hYpos : 0 < Y := zero_lt_one.trans hY
  let P := Y ^ (3 / 50 : ℝ)
  let T := Y ^ (79 / 500 : ℝ)
  let Q : ℝ := ⌈2 * T⌉₊
  have hPT : P ≤ T := Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num)
  have hroot : 3 ≤ Y ^ (1 / 500 : ℝ) := by
    calc
      (3 : ℝ) = ((3 : ℝ) ^ (500 : ℕ)) ^ (1 / 500 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show ((500 : ℕ) : ℝ) * (1 / 500) = 1 by norm_num, Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hYbig (by norm_num)
  have hT3 : 3 ≤ T := hroot.trans (Real.rpow_le_rpow_of_exponent_le hY.le (by norm_num))
  have hTQ : T ≤ Q := le_trans (by linarith) (Nat.le_ceil (2 * T))
  have hQY : Q ≤ Y ^ (4 / 25 : ℝ) := by
    calc
      Q ≤ 2 * T + 1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * T)).le
      _ ≤ T * 3 := by linarith
      _ ≤ T * Y ^ (1 / 500 : ℝ) := mul_le_mul_of_nonneg_left hroot (by linarith)
      _ = Y ^ (4 / 25 : ℝ) := by
        dsimp [T]
        rw [← Real.rpow_add hYpos]
        congr 1
        norm_num
  exact ⟨hY, hPT.trans hTQ, hTQ, hT3.trans hTQ, hQY⟩

/-- A symmetric interval in the local `β` coordinate. -/
def symmetricGerm (radius : ℝ) (hr : 0 ≤ radius) (G : ℝ → ℂ) (hG : Measurable G)
    (hb : ∀ x, ‖G x‖ ≤ 1) : ArcGerm := ⟨-radius, radius, by linarith, G, hG, hb⟩

/-- Attach the Fourier character and Gauss sign to a local multiplier without changing
its bound by one. The centre enters only through the phase, not through the zero integral. -/
def ArcGerm.withCoefficient (A : ArcGerm) (n : ℤ) (centre : ℝ) (sign : ℂ)
    (hsign : ‖sign‖ ≤ 1) : ArcGerm where
  left := A.left
  right := A.right
  ordered := A.ordered
  multiplier := fun β => A.multiplier β * sign * E8.circleExp (-(n : ℝ) * (centre + β))
  measurable := by
    have he : Continuous E8.circleExp := by unfold E8.circleExp; fun_prop
    apply (A.measurable.mul measurable_const).mul
    exact (he.comp (by fun_prop)).measurable
  bounded := by
    intro β
    have hphase : ‖E8.circleExp (-(n : ℝ) * (centre + β))‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    rw [norm_mul, norm_mul, hphase, mul_one]
    exact (mul_le_mul (A.bounded β) hsign (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- Concrete instantiation at the paper's `P,T,Q`, `H=2^b`, and floor spacing `R`.
The caller can take the two windows to be `symmetricGerm (2*P/Y)` and
`symmetricGerm (P/Y)`, with any admissible multipliers. -/
theorem parity_step5_paper (hI4 : I4) (hI5 : I5) {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w)
    (hsupp : ∀ t, t < 1 / 2 ∨ 3 < t → w t = 0) :
    ∃ C Y₀ H₀ : ℝ, 0 < C ∧ ∀ (Y : ℝ) (b : ℕ), Y₀ ≤ Y → H₀ ≤ (2 : ℝ) ^ b →
      32 * (2 : ℝ) ^ b ≤ Y →
      let H : ℕ := 2 ^ b
      let R := blockStep Y H
      let P := Y ^ (3 / 50 : ℝ)
      let T := Y ^ (79 / 500 : ℝ)
      Even R ∧ ∃ hz : (retainedZeta P T).Finite, ∀ A₀ A₁ : ArcGerm,
        germEnergy w Y R H (highFamily hz.toFinset H) A₀ +
          germEnergy w Y R H (highFamily hz.toFinset H) A₁ ≤ C * Y / Real.sqrt (H : ℝ) ∧
        ‖germCoefficient w Y R H (lowFamily hz.toFinset H) A₀ +
          germCoefficient w Y R H (lowFamily hz.toFinset H) A₁‖ ≤ 1 / 2 := by
  obtain ⟨C, Y₀, H₀, hC, hstep⟩ := parity_step5 hI4 hI5 hw hsupp
  refine ⟨C, max Y₀ ((3 : ℝ) ^ (500 : ℕ)), H₀, hC, ?_⟩
  intro Y b hY hH hy
  dsimp only
  have hB : 0 < (2 : ℕ) ^ b := pow_pos (by norm_num) _
  have hcast : ((2 ^ b : ℕ) : ℝ) = (2 : ℝ) ^ b := by norm_cast
  have hsize : 32 * ((2 ^ b : ℕ) : ℝ) ≤ Y := by rwa [hcast]
  obtain ⟨hEven, hScale⟩ := blockStep_scale hB hsize
  have hD := paperDensityScale Y ((le_max_right _ _).trans hY)
  exact ⟨hEven, hstep ((le_max_left _ _).trans hY) (by rwa [hcast]) hD hScale⟩

end
end E8.ParityConcrete
