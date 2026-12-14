import E8.ArcPartition
import E8.CircleTransport
import E8.MinorBand

/-! # Finite assembly of functions specified in local arc coordinates -/
namespace E8
open Finset Set Filter MeasureTheory

lemma center_plus_window {Y P : ℝ} (j : ArcIndex) (β : ℝ) :
    E5.pt j+β ∈ rationalArc Y P j.1 j.2 ↔ β ∈ Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1) := by
  simp only [E5.pt,rationalArc,Set.mem_Icc]
  constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- A branch of a piece, translated from `β` coordinates and zero outside its arc. -/
noncomputable def arcLocal (Y P : ℝ) (j : ArcIndex) (F : ℝ→ℂ) : ℝ→ℂ :=
  (rationalArc Y P j.1 j.2).indicator (fun x => F (x-E5.pt j))

/-- A finite family of disjoint arc branches, with no artificial values away from its support. -/
noncomputable def arcPatch (Y P : ℝ) (s : Finset ArcIndex) (F : ArcIndex → ℝ→ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ s, arcLocal Y P j (F j) x

lemma arcPatch_eq_at {Y P x : ℝ} {s : Finset ArcIndex} (F : ArcIndex→ℝ→ℂ)
    (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y) (hs : s ⊆ paperArcs P)
    {j : ArcIndex} (hj : j∈s) (hx : x∈rationalArc Y P j.1 j.2) :
    arcPatch Y P s F x = F j (x-E5.pt j) := by
  rw [arcPatch,sum_eq_single_of_mem j hj,arcLocal,indicator_of_mem hx]
  intro k hk hne
  apply indicator_of_notMem
  exact fun h => Set.disjoint_left.mp (paperArcs_disjoint hY hP hsize (hs hk) (hs hj) hne) h hx

lemma arcPatch_eq_zero {Y P x : ℝ} {s : Finset ArcIndex} (F : ArcIndex→ℝ→ℂ)
    (hx : ∀ j ∈ s, x∉rationalArc Y P j.1 j.2) : arcPatch Y P s F x = 0 :=
  sum_eq_zero fun j hj => indicator_of_notMem (hx j hj) _

lemma arcPatch_norm_pow {Y P x : ℝ} {s : Finset ArcIndex} (F : ArcIndex→ℝ→ℂ)
    (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y) (hs : s ⊆ paperArcs P) (e : ℕ) (he : e≠0) :
    ‖arcPatch Y P s F x‖^e = ∑ j ∈ s, ‖arcLocal Y P j (F j) x‖^e := by
  classical
  by_cases hx : ∃ j∈s, x∈rationalArc Y P j.1 j.2
  · obtain ⟨j,hj,hx⟩ := hx
    rw [arcPatch_eq_at F hY hP hsize hs hj hx,sum_eq_single_of_mem j hj,arcLocal,indicator_of_mem hx]
    intro k hk hne
    have h : x∉rationalArc Y P k.1 k.2 := fun h =>
      Set.disjoint_left.mp (paperArcs_disjoint hY hP hsize (hs hk) (hs hj) hne) h hx
    simp [arcLocal,indicator_of_notMem h,zero_pow he]
  · push_neg at hx
    rw [arcPatch_eq_zero F hx]
    rw [norm_zero,zero_pow he]
    symm
    apply sum_eq_zero
    intro j hj
    rw [arcLocal,indicator_of_notMem (hx j hj),norm_zero,zero_pow he]

lemma arcLocal_norm_pow {Y P x : ℝ} {j : ArcIndex} {F : ℝ→ℂ} {e : ℕ} (he : e≠0) :
    ‖arcLocal Y P j F x‖^e = (rationalArc Y P j.1 j.2).indicator
      (fun x => ‖F (x-E5.pt j)‖^e) x := by
  by_cases h : x∈rationalArc Y P j.1 j.2 <;> simp [arcLocal,Set.indicator_apply,h,zero_pow he]

lemma integral_arcLocal_norm_pow (Y P : ℝ) (j : ArcIndex) (F : ℝ→ℂ) (e : ℕ) (he : e≠0)
    (hR : 0≤arcRadius Y P j.1) :
    (∫ x : ℝ, ‖arcLocal Y P j F x‖^e) =
    ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖F β‖^e := by
  let c := E5.pt j
  let r := arcRadius Y P j.1
  simp_rw [arcLocal_norm_pow he]
  rw [integral_indicator (by exact measurableSet_Icc)]
  change (∫ x in Set.Icc (c-r) (c+r), ‖F (x-c)‖^e) = _
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by dsimp [r]; linarith),
    intervalIntegral.integral_comp_sub_right (f := fun z : ℝ => ‖F z‖^e)]
  have h₀ : c-r-c = -r := by ring
  have h₁ : c+r-c = r := by ring
  rw [h₀,h₁,intervalIntegral.integral_of_le (by dsimp [r]; linarith),integral_Icc_eq_integral_Ioc]

lemma integrable_arcLocal_norm_pow (Y P : ℝ) (j : ArcIndex) (F : ℝ→ℂ) (e : ℕ) (he : e≠0)
    (hf : IntegrableOn (fun x => ‖F (x-E5.pt j)‖^e) (rationalArc Y P j.1 j.2)) :
    Integrable (fun x => ‖arcLocal Y P j F x‖^e) := by
  simp_rw [arcLocal_norm_pow he]
  exact hf.integrable_indicator measurableSet_Icc

/-- Bound a piece on the real period by the sum of its translated branch
norms; disjointness prevents any factor proportional to the arc count. -/
theorem arcPatch_integral_pow_le {Y P a : ℝ} {s : Finset ArcIndex} (F : ArcIndex→ℝ→ℂ)
    (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y) (hs : s ⊆ paperArcs P) (e : ℕ) (he : e≠0)
    (hF : ∀ j∈s, IntegrableOn (fun x => ‖F j (x-E5.pt j)‖^e) (rationalArc Y P j.1 j.2)) :
    (∫ x in Set.Ioc a (a+1), ‖arcPatch Y P s F x‖^e) ≤
      ∑ j ∈ s, ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖F j β‖^e := by
  have hh (j : ArcIndex) (hj : j∈s) := integrable_arcLocal_norm_pow Y P j (F j) e he (hF j hj)
  simp_rw [arcPatch_norm_pow F hY hP hsize hs e he]
  rw [integral_finsetSum s (fun j hj => (hh j hj).restrict)]
  apply sum_le_sum
  intro j hj
  have hR : 0≤arcRadius Y P j.1 := by
    have := (arcIndex_bounds hP (hs hj)).1
    unfold arcRadius
    positivity
  exact (setIntegral_le_integral (hh j hj) (ae_of_all _ (fun _ => pow_nonneg (norm_nonneg _) _))).trans_eq
    (integral_arcLocal_norm_pow Y P j (F j) e he hR)

/-- Compact-period L² for a measurable function with a pointwise bound. -/
theorem periodL2_of_bound {a : ℝ} {f : ℝ→ℂ} (hf : Measurable f)
    (C : ℝ) (hC : ∀ x ∈ Set.Ioc a (a+1), ‖f x‖≤C) : Assembly.PeriodL2 a f := by
  letI : IsFiniteMeasure (volume.restrict (Set.Ioc a (a+1))) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    exact ENNReal.ofReal_lt_top⟩
  exact MemLp.of_bound hf.aestronglyMeasurable C
    (ae_restrict_mem (μ:=volume) measurableSet_Ioc |>.mono hC)

end E8
