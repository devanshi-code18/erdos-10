import E8.ArcPatch

/-! # From a uniform local arc error to the major-arc energy error -/
namespace E8
open Finset Set Filter MeasureTheory

/-- One interval's contribution when its local error is uniformly bounded. -/
theorem local_arc_error_le (Y P : ℝ) (j : ArcIndex) (M : ℝ) (F : ℝ→ℂ)
    (hY : 0<Y) (hP : 0<P) (hj : j∈paperArcs P) (hM : 0≤M)
    (hb : ∀ β ∈ Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖F β‖≤M) :
    (∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖F β‖^2) ≤
      M^2 * (4*P/((j.1:ℝ)*Y)) := by
  have hq := (arcIndex_bounds hP hj).1
  have hr : 0≤arcRadius Y P j.1 := by unfold arcRadius; positivity
  have H : IntegrableOn (fun _ : ℝ => M^2) (Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1)) :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) H ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc : MeasurableSet
      (Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1)))] with β hβ
    exact pow_le_pow_left₀ (norm_nonneg _) (hb β hβ) 2
  · simp only [integral_const,Measure.real,Measure.restrict_apply_univ,Real.volume_Icc,
      ENNReal.toReal_ofReal (show 0≤arcRadius Y P j.1 - -arcRadius Y P j.1 by linarith),smul_eq_mul]
    unfold arcRadius
    ring

lemma all_arc_lengths_le {Y P : ℝ} (hY : 0<Y) (hP : 0<P) :
    (∑ j ∈ paperArcs P, 4*P/((j.1:ℝ)*Y)) ≤ 4*P^2/Y := by
  rw [paperArcs,E5.Pairs,Finset.sum_sigma]
  change (∑ q ∈ Finset.Icc 1 ⌊P⌋₊, ∑ a ∈ (range q).filter (fun a => a.Coprime q), 4*P/((q:ℝ)*Y)) ≤ _
  have H (q : ℕ) (hq : q∈Finset.Icc 1 ⌊P⌋₊) :
      (∑ _a ∈ (range q).filter (fun a => a.Coprime q), 4*P/((q:ℝ)*Y)) ≤ 4*P/Y := by
    have hqpos : 0<(q:ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hq).1
    rw [sum_const,nsmul_eq_mul]
    have hc : (((range q).filter (fun a => a.Coprime q)).card:ℝ)≤q := by
      exact_mod_cast (Finset.card_le_card (Finset.filter_subset (fun a => a.Coprime q) (Finset.range q))).trans_eq (Finset.card_range q)
    exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)
  refine (sum_le_sum H).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.card_Icc]
  simp only [add_tsub_cancel_right]
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le hP.le) (by positivity)).trans_eq ?_
  ring

/-- No logarithmic losses are incurred by the geometry. -/
theorem arcPatch_uniform_error_le {Y P a : ℝ} (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y)
    (F : ArcIndex→ℝ→ℂ) (M : ℝ) (hM : 0≤M)
    (hF : ∀ j ∈ paperArcs P, IntegrableOn (fun x => ‖F j (x-E5.pt j)‖^2)
      (rationalArc Y P j.1 j.2))
    (hB : ∀ j ∈ paperArcs P, ∀ β ∈ Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖F j β‖≤M) :
    (∫ x in Set.Ioc a (a+1), ‖arcPatch Y P (paperArcs P) F x‖^2) ≤ M^2 * (4*P^2/Y) := by
  refine (arcPatch_integral_pow_le F hY hP hsize (subset_refl _) 2 (by decide) hF).trans ?_
  refine (sum_le_sum (fun j hj => local_arc_error_le Y P j M (F j) hY hP hj hM (hB j hj))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (all_arc_lengths_le hY hP) (sq_nonneg _)

/-- Saturation of the available exponent slack, uniform in the local remainder. -/
theorem major_error_absorb_log : ∀ᶠ Y : ℝ in atTop,
    0<Y ∧ ∀ C : ℝ,
    (C*Y^(233/250:ℝ)*Real.log Y^2)^2 * (4*(Y^(3/50:ℝ))^2/Y) ≤
      (4*C^2)*Y^(1-7/1000:ℝ) := by
  have hLog := (isLittleO_log_rpow_rpow_atTop (s := (9/1000:ℝ)) 4 (by norm_num)).bound
    (show (0:ℝ)<1 by norm_num)
  filter_upwards [eventually_ge_atTop (2:ℝ),hLog] with Y hY hLog
  have hY' : 0<Y := by linarith
  refine ⟨hY',?_⟩
  intro C
  have hlog : Real.log Y ^ (4:ℕ) ≤ Y^(9/1000:ℝ) := by
    simpa [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (show 0≤Real.log Y by
      exact Real.log_nonneg (by linarith)), abs_of_nonneg (show 0≤Y^(9/1000:ℝ) by positivity)] using hLog
  have he := explicit_remainder_power Y hY'
  norm_num at he
  calc
    _ = (4*C^2)*((Y^(233/250:ℝ))^2*(Y^(3/50:ℝ))^2/Y)*Real.log Y^4 := by ring
    _ = _ := by rw [he]; norm_num
    _ ≤ (4*C^2)*Y^(1-2/125:ℝ)*Y^(9/1000:ℝ) := mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = _ := by rw [mul_assoc,← Real.rpow_add hY']; congr 1; norm_num

end E8
