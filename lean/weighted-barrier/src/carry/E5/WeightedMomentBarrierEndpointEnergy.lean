import E5.WeightedMomentBarrierWindows

/-! # Integrating endpoint errors from short and long compensation cells -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

lemma integrableOn_Icc_of_bdd_measurable {f : ℝ→ℝ} {a b C : ℝ} (hf : Measurable f)
    (h : ∀ x∈Set.Icc a b, ‖f x‖ ≤ C) : IntegrableOn f (Set.Icc a b) := by
  have hc : IntegrableOn (fun _ : ℝ => C) (Set.Icc a b) := integrableOn_const measure_Icc_lt_top.ne
  refine hc.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact h x hx

namespace Cell

def shiftedSpan (J : Cell) (d : ℝ) : Set ℝ := Set.Ico ((J.lo:ℝ)-d) ((J.hi:ℝ)-d)

lemma mem_shiftedSpan (J : Cell) (d x : ℝ) : x∈J.shiftedSpan d ↔ x+d∈J.span := by
  simp only [shiftedSpan, span, Set.mem_Ico, sub_le_iff_le_add, lt_sub_iff_add_lt]

lemma shiftedSpan_volume (J : Cell) (d : ℝ) : volume.real (J.shiftedSpan d)=(J.len:ℝ) := by
  rw [shiftedSpan, Real.volume_real_Ico,sub_sub_sub_cancel_right]
  have h : (J.lo:ℝ) ≤ J.hi := by exact_mod_cast J.lo_lt_hi.le
  rw [max_eq_left (sub_nonneg.mpr h),J.hi_eq,Nat.cast_add,add_sub_cancel_left]

lemma shiftedSpan_finite (J : Cell) (d : ℝ) : volume (J.shiftedSpan d)≠⊤ := measure_Ico_lt_top.ne

lemma mass_unit_nonneg (J : Cell) : 0 ≤ J.mass unitWeights := by
  simp only [J.mass_eq_prime_sum,unitWeights,one_mul]
  exact sum_nonneg (fun p _ => Real.log_natCast_nonneg p)

lemma integral_prefixErr_sq_le (J : Cell) {w : Weights} (hw : BoundedWeights w)
    (hJ : J.mass w=J.mass unitWeights) (d a b : ℝ) :
    ∫ x in Set.Icc a b, (J.prefixErr w (x+d))^2 ≤ (J.len:ℝ)*(J.mass unitWeights)^2 := by
  let U := J.shiftedSpan d
  let B := (J.mass unitWeights)^2
  let f (x : ℝ) := (J.prefixErr w (x+d))^2
  let g := U.indicator (fun _ : ℝ => B)
  have hUm : MeasurableSet U := measurableSet_Ico
  have hf : Measurable f := ((J.prefixErr_measurable w).comp (measurable_id.add measurable_const)).pow_const _
  have hBc : IntegrableOn (fun _ : ℝ => B) U := integrableOn_const (J.shiftedSpan_finite d)
  have hg : Integrable g := hBc.integrable_indicator hUm
  have hB : 0 ≤ B := sq_nonneg _
  have hfB (x : ℝ) : f x≤B := by
    dsimp [f,B]
    rw [← sq_abs (J.prefixErr w (x+d))]
    exact pow_le_pow_left₀ (abs_nonneg _) (J.abs_prefixErr_le hw _) 2
  have hf' : IntegrableOn f (Set.Icc a b) :=
    integrableOn_Icc_of_bdd_measurable (C := B) hf (fun x _ => by
      change ‖f x‖ ≤ B
      rw [Real.norm_of_nonneg (show 0 ≤ f x from sq_nonneg _)]
      exact hfB x)
  calc
    _ ≤ ∫ x in Set.Icc a b,g x := by
      apply setIntegral_mono_on hf' hg.integrableOn measurableSet_Icc
      intro x hx
      by_cases hm : x∈U
      · simpa only [g,Set.indicator_of_mem hm] using hfB x
      · have he : x+d∉J.span := fun h => hm ((J.mem_shiftedSpan d x).2 h)
        simp [f,g,hm,J.prefixErr_eq_zero_of_outside w hJ he]
    _ = volume.real (Set.Icc a b∩U)*B := by simp [g,setIntegral_indicator hUm,setIntegral_const,smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((measureReal_mono Set.inter_subset_right (J.shiftedSpan_finite d)).trans_eq (J.shiftedSpan_volume d)) hB

end Cell

lemma sum_prefixErr_sq_eq (S : Finset Cell) {w : Weights}
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hcon : ∀ J∈S,J.mass w=J.mass unitWeights) (x : ℝ) :
    (∑ J∈S,J.prefixErr w x)^2=∑ J∈S,(J.prefixErr w x)^2 := by
  by_cases hx : ∃ J∈S,x∈J.span
  · obtain ⟨J,hJ,hm⟩ := hx
    have hz (K : Cell) (hK : K∈S) (hne : K≠J) : K.prefixErr w x=0 := by
      apply K.prefixErr_eq_zero_of_outside w (hcon K hK)
      intro hk
      exact Set.disjoint_left.mp (hS hK hJ hne) hk hm
    rw [sum_eq_single_of_mem J hJ (fun K hK hne => hz K hK hne),
      sum_eq_single_of_mem J hJ (fun K hK hne => by simp [hz K hK hne])]
  · have hz (K : Cell) (hK : K∈S) : K.prefixErr w x=0 :=
      K.prefixErr_eq_zero_of_outside w (hcon K hK) (fun h=>hx ⟨K,hK,h⟩)
    rw [sum_eq_zero hz, sum_eq_zero (fun K hK => by simp [hz K hK])]
    simp

lemma integral_sum_prefixErr_sq_le (S : Finset Cell) {w : Weights} (hw : BoundedWeights w)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hcon : ∀ J∈S,J.mass w=J.mass unitWeights) (d a b : ℝ) :
    ∫ x in Set.Icc a b,(∑ J∈S,J.prefixErr w (x+d))^2 ≤ ∑ J∈S,(J.len:ℝ)*(J.mass unitWeights)^2 := by
  simp_rw [sum_prefixErr_sq_eq S hS hcon]
  rw [integral_finsetSum S]
  · exact sum_le_sum (fun J hJ => J.integral_prefixErr_sq_le hw (hcon J hJ) d a b)
  · intro J hJ
    apply integrableOn_Icc_of_bdd_measurable ((J.prefixErr_measurable w).comp (measurable_id.add measurable_const) |>.pow_const _)
    intro x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (J.abs_prefixErr_le hw _) 2

lemma sum_windowErr_measurable (S : Finset Cell) (w : Weights) (h : ℝ) :
    Measurable (fun x => ∑ J∈S,J.windowErr w x (x+h)) :=
  Finset.measurable_sum _ (fun J _ => J.windowErr_measurable w h)

/-- A short family is charged its endpoint-energy budget, without a factor for the number of scales. -/
lemma integral_sum_windowErr_sq_le (S : Finset Cell) {w : Weights} (hw : BoundedWeights w)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hcon : ∀ J∈S,J.mass w=J.mass unitWeights)
    {h a b : ℝ} (hh : 0 ≤ h) :
    ∫ x in Set.Icc a b,(∑ J∈S,J.windowErr w x (x+h))^2 ≤
      4*(∑ J∈S,(J.len:ℝ)*(J.mass unitWeights)^2) := by
  let F (x : ℝ) := ∑ J∈S,J.prefixErr w x
  let B := ∑ J∈S,J.mass unitWeights
  have hB : 0 ≤ B := sum_nonneg (fun J _ => J.mass_unit_nonneg)
  have hF (x : ℝ) : |F x| ≤ B :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun J _ => J.abs_prefixErr_le hw x))
  have hFm : Measurable F := Finset.measurable_sum _ (fun J _ => J.prefixErr_measurable w)
  have hW (x : ℝ) : (∑ J∈S,J.windowErr w x (x+h))=F (x+h)-F x := by
    dsimp [F]
    simp_rw [Cell.windowErr_eq_prefix_sub _ _ (le_add_of_nonneg_right hh),sum_sub_distrib]
  have hI (d : ℝ) : IntegrableOn (fun x => F (x+d)^2) (Set.Icc a b) := by
    apply integrableOn_Icc_of_bdd_measurable ((hFm.comp (measurable_id.add measurable_const)).pow_const _) (C := B^2)
    intro x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hF _) 2
  have hW' : IntegrableOn (fun x => (∑ J∈S,J.windowErr w x (x+h))^2) (Set.Icc a b) := by
    apply integrableOn_Icc_of_bdd_measurable ((sum_windowErr_measurable S w h).pow_const _) (C := (2*B)^2)
    intro x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs,hW]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    have he := (abs_sub (F (x+h)) (F x)).trans (add_le_add (hF (x+h)) (hF x))
    linarith
  have h₁ := integral_sum_prefixErr_sq_le S hw hS hcon h a b
  have h₂ := integral_sum_prefixErr_sq_le S hw hS hcon 0 a b
  simp only [add_zero] at h₂
  have hI₀ : IntegrableOn (fun x => F x^2) (Set.Icc a b) := by simpa only [add_zero] using hI 0
  calc
    _ ≤ ∫ x in Set.Icc a b, 2*(F (x+h)^2+F x^2) := by
      apply setIntegral_mono_on hW' (((hI h).add hI₀).const_mul _) measurableSet_Icc
      intro x hx
      rw [hW]
      change (F (x+h)-F x)^2 ≤ 2*(F (x+h)^2+F x^2)
      nlinarith only [sq_nonneg (F (x+h)+F x)]
    _ = 2*((∫ x in Set.Icc a b,F (x+h)^2)+(∫ x in Set.Icc a b,F x^2)) := by
      rw [integral_const_mul,integral_add (hI h) hI₀]
    _ ≤ _ := by linarith only [h₁,h₂]

end
end Erdos10.WeightedBarrier
