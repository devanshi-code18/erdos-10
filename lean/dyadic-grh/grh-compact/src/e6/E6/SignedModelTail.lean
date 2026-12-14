import E6.SignedModelGeometry

/-! # Uniform integral tail for the integer-interval spectrum -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

lemma invsq_integral_Ioi (a : ℝ) (ha : 0<a) :
    (∫ x in Set.Ioi a, (1:ℝ)/x^2)=1/a := by
  have h := integral_Ioi_rpow_of_lt (a := (-2:ℝ)) (c := a) (by norm_num) ha
  have he : ∀ x ∈ Set.Ioi a, x ^ (-2:ℝ) = 1/x^2 := by
    intro x hx
    rw [Real.rpow_neg (ha.trans hx).le, show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_div]
  rw [setIntegral_congr_fun measurableSet_Ioi he] at h
  rw [h]
  have hb : (-2:ℝ)+1 = -1 := by norm_num
  rw [hb,Real.rpow_neg ha.le,Real.rpow_one]
  ring

lemma invsq_integrable_Ioi (a : ℝ) (ha : 0<a) :
    IntegrableOn (fun x : ℝ => (1:ℝ)/x^2) (Set.Ioi a) := by
  apply (integrableOn_Ioi_rpow_of_lt (a := (-2:ℝ)) (c := a) (by norm_num) ha).congr_fun _ measurableSet_Ioi
  intro x hx
  change (x^(-2:ℝ))=1/x^2
  rw [Real.rpow_neg (ha.trans hx).le, show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast,one_div]

lemma model_energy_upper_pos_tail (w : Layout) (X η : ℝ) (hη : 0<η) (U : Set ℝ)
    (hU : MeasurableSet U) (hUl : U⊆Set.Ioi η) (hUh : U⊆Set.Iic (1/2)) :
    (∫ β in U,‖V w X β‖^2)≤1/(4*η) := by
  let f (x : ℝ) := (1:ℝ)/x^2
  have hf : IntegrableOn f (Set.Ioi η) := invsq_integrable_Ioi η hη
  have hi : IntegrableOn (fun β => ‖V w X β‖^2) U :=
    ((cont_V w X).norm.pow 2).integrableOn_Icc.mono_set
      (fun _ h => ⟨(hη.trans (hUl h)).le,hUh h⟩ : U⊆Set.Icc 0 (1/2))
  calc
    _ ≤ ∫ β in U,(1/4:ℝ)*f β := by
      apply setIntegral_mono_on hi ((hf.mono_set hUl).const_mul _) hU
      intro β hb
      have hβ : 0<β := hη.trans (hUl hb)
      have hbound := norm_model_v_le_abs w X β (by simpa [abs_of_pos hβ] using hβ)
        (by simpa [abs_of_pos hβ] using hUh hb)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hbound 2
      refine hsq.trans_eq ?_
      dsimp [f]
      rw [abs_of_pos hβ]
      ring
    _ = (1/4:ℝ)*(∫ β in U,f β) := integral_const_mul _ _
    _ ≤ (1/4:ℝ)*(∫ β in Set.Ioi η,f β) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact setIntegral_mono_set hf (Eventually.of_forall (fun _ => by dsimp [f]; positivity))
        (Eventually.of_forall hUl)
    _ = _ := by dsimp [f]; rw [invsq_integral_Ioi η hη]; ring

lemma model_energy_upper_neg_tail (w : Layout) (X η : ℝ) (hη : 0<η) (U : Set ℝ)
    (hU : MeasurableSet U) (hUl : U⊆Set.Ici (-(1/2))) (hUh : U⊆Set.Iio (-η)) :
    (∫ β in U,‖V w X β‖^2)≤1/(4*η) := by
  have hm : MeasurePreserving (fun x : ℝ => -x) (volume : Measure ℝ) volume :=
    ⟨measurable_neg, Measure.map_neg_eq_self _⟩
  let U' := (fun x : ℝ => -x) ⁻¹' U
  have hμ := hm.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
    (fun β => ‖V w X β‖^2) U
  simp_rw [norm_model_v_even w X] at hμ
  rw [← hμ]
  exact model_energy_upper_pos_tail w X η hη U' (hU.preimage measurable_neg)
    (fun x hx => by have h : -x < -η := hUh hx; exact neg_lt_neg_iff.mp h)
    (fun x hx => by have h : -(1/2:ℝ) ≤ -x := hUl hx; exact neg_le_neg_iff.mp h)

/-- For any measurable subset of `[-1/2,1/2]` with `|β|>η`, its model energy is at most `1/(2η)`. -/
lemma model_energy_upper_tail (w : Layout) (X η : ℝ) (hη : 0<η) (U : Set ℝ)
    (hU : MeasurableSet U) (hI : U⊆Set.Icc (-(1/2):ℝ) (1/2)) (hT : ∀ β∈U, η < |β|) :
    (∫ β in U,‖V w X β‖^2)≤1/(2*η) := by
  have hi : IntegrableOn (fun β => ‖V w X β‖^2) U :=
    ((cont_V w X).norm.pow 2).integrableOn_Icc.mono_set hI
  have hs := integral_inter_add_sdiff (t := Set.Ioi (0:ℝ)) measurableSet_Ioi hi
  have hi₁ : U∩Set.Ioi (0:ℝ)⊆Set.Ioi η := by
    intro β hβ
    have hb := hT β hβ.1
    rw [abs_of_pos hβ.2] at hb
    exact hb
  have hi₂ : U\Set.Ioi (0:ℝ)⊆Set.Iio (-η) := by
    intro β hβ
    have hb := hT β hβ.1
    have h : β≤0 := le_of_not_gt hβ.2
    rw [abs_of_nonpos h] at hb
    exact lt_neg.mp hb
  have h₁ := model_energy_upper_pos_tail w X η hη _ (hU.inter measurableSet_Ioi) hi₁
    (fun _ h => (hI h.1).2)
  have h₂ := model_energy_upper_neg_tail w X η hη _ (hU.diff measurableSet_Ioi)
    (fun _ h => (hI h.1).1) hi₂
  rw [← hs]
  have he : 1/(4*η)+1/(4*η)=1/(2*η) := by ring
  rw [← he]
  exact add_le_add h₁ h₂

end
end Erdos10.Explicit.Signed
