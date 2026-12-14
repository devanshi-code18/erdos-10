import E6.SignedArcIntegrals
import E6.SignedMajorError
import E6.SignedModelGeometry
import E6.SignedPrimePNT

/-! # Principal prime-spectrum mass and tightness from the explicit model -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

lemma principalCells_subset_three (X : ℝ) :
    (arcCenters X).filter (fun u => u.1≤2) ⊆ ({(1,0),(1,1),(2,1)}:Finset (ℕ×ℕ)) := by
  rintro ⟨q,b⟩ hm
  obtain ⟨ha,h₂⟩ := mem_filter.mp hm
  obtain ⟨hq,_,hb,hc⟩ := mem_arcCenters.mp ha
  interval_cases q <;> interval_cases b <;> norm_num [Nat.Coprime] at *

lemma norm_arcCoeff_two : ‖arcCoeff 2‖=1 := by
  have hm := ArithmeticFunction.moebius_apply_prime Nat.prime_two
  have ht : Nat.totient 2=1 := by decide
  simp [arcCoeff,hm,ht]

lemma principal_model_mass (w : Layout) {X : ℝ} (hX : 9≤X) :
    modelArcMoment w X 0 ((arcCenters X).filter (fun u => u.1≤2)) ≤ 2*((modelRange w X).card:ℝ) := by
  have htot := model_half_energy w X
  let c : ℝ := (modelRange w X).card
  have hε : cutoff X/X≤1/2 := by
    have hq := cutoff_le_sqrt (by linarith : 3≤X)
    have hs : Real.sqrt X≤X/2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith [sq_nonneg (X-4)]
    exact (div_le_iff₀ (by linarith)).2 (by linarith)
  let g (β : ℝ) := ‖V w X β‖^2
  have hg : Continuous g := (cont_V w X).norm.pow 2
  have h₀ : arcBeta X (1,0) ⊆ Set.Icc (0:ℝ) (1/2) := by
    intro β hb
    have hb₀ : β ∈ Set.Icc (0:ℝ) 1 := by simpa [center,unitInterval] using hb.1
    have hb₁ : β ∈ arc X 1 0 := by simpa [center] using hb.2
    exact ⟨hb₀.1,(by simpa [arc] using hb₁.2 : β≤cutoff X/X).trans hε⟩
  have h₁ : arcBeta X (1,1) ⊆ Set.Icc (-(1/2):ℝ) 0 := by
    intro β hb
    have hb₀ : 1+β∈Set.Icc (0:ℝ) 1 := by simpa [center,unitInterval] using hb.1
    have hb₁ : 1+β∈arc X 1 1 := by simpa [center] using hb.2
    have hb' : 1-cutoff X/X≤1+β := by simpa [arc] using hb₁.1
    exact ⟨by linarith,by linarith [hb₀.2]⟩
  have h₂ : arcBeta X (2,1)⊆Set.Icc (-(1/2):ℝ) (1/2) := by
    intro β hb
    have h := arcBeta_subset_shifted_unit X (2,1) hb
    have he : center (2,1)=1/2 := by norm_num [center]
    rw [he] at h
    exact ⟨h.1,by linarith [h.2]⟩
  have hnorm (u : ℕ×ℕ) (h : u∈({(1,0),(1,1),(2,1)}:Finset (ℕ×ℕ))) : ‖arcCoeff u.1‖=1 := by
    simp only [mem_insert,mem_singleton] at h
    rcases h with rfl|rfl|rfl
    · simp [arcCoeff_one]
    · simp [arcCoeff_one]
    · exact norm_arcCoeff_two
  have hsub {a b : ℝ} {U : Set ℝ} (hU : U⊆Set.Icc a b) : (∫ β in U,g β)≤∫ β in Set.Icc a b,g β := by
    exact setIntegral_mono_set hg.integrableOn_Icc (Eventually.of_forall (fun _ => sq_nonneg _))
      (Eventually.of_forall hU)
  have hcenter : (∫ β in Set.Icc (-(1/2):ℝ) (1/2),g β)=c := by
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable (μ := volume) (-(1/2):ℝ) 0) (hg.intervalIntegrable (μ := volume) 0 (1/2))
    rw [intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤0),
      intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1/2),
      intervalIntegral.integral_of_le (by norm_num : (-(1/2):ℝ)≤1/2),
      ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hi
    rw [← hi]
    change (∫ β in Set.Icc (-(1/2):ℝ) 0,‖V w X β‖^2)+
      (∫ β in Set.Icc (0:ℝ) (1/2),‖V w X β‖^2)=c
    rw [htot.1,htot.2]
    dsimp [c]
    ring
  calc
    _ ≤ modelArcMoment w X 0 ({(1,0),(1,1),(2,1)}:Finset (ℕ×ℕ)) := by
      unfold modelArcMoment
      apply sum_le_sum_of_subset_of_nonneg (principalCells_subset_three X)
      exact fun _ _ _ => integral_nonneg (fun _ => by positivity)
    _ = ∑ u∈({(1,0),(1,1),(2,1)}:Finset (ℕ×ℕ)), ∫ β in arcBeta X u,g β := by
      apply sum_congr rfl
      intro u hu
      apply integral_congr_ae
      filter_upwards [] with β
      simp [g,norm_mul,hnorm u hu]
    _ ≤ _ := by
      rw [sum_insert (by decide),sum_insert (by decide),sum_singleton]
      linarith only [hsub h₀,hsub h₁,hsub h₂,htot.1,htot.2,hcenter]

lemma actual_principal_eq (w : Layout) (X : ℝ)
    (hd : (↑(arcCenters X):Set (ℕ×ℕ)).PairwiseDisjoint (arcCell X)) :
    (∫ α in principal X,‖S w X α‖^2)=actualArcMoment w X 0 ((arcCenters X).filter (fun u => u.1≤2)) := by
  have hsub : (arcCenters X).filter (fun u => u.1≤2)⊆arcCenters X := filter_subset _ _
  have hd' : (↑((arcCenters X).filter (fun u => u.1≤2)):Set (ℕ×ℕ)).PairwiseDisjoint (arcCell X) :=
    fun _ hu _ hv hne => hd (hsub hu) (hsub hv) hne
  have h := integral_translate_arcs w X 0 _ hd'
  rw [← principal_eq_iUnion X] at h
  simpa only [monomialDensity,Nat.mul_zero,pow_zero,mul_one] using h

lemma principal_mass_of_error (w : Layout) (hE : MajorErrorBound w) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∫ α in principal X, ‖S w X α‖^2 ≤ (2+ε)*X := by
  intro ε he
  let t : ℝ := min 1 (ε/16)
  have ht : 0<t := lt_min one_pos (by positivity)
  have htc : 0<1+1/t := by positivity
  have ht1 : t≤1 := min_le_left _ _
  have hte : t≤ε/16 := min_le_right _ _
  have hcoeff : (1+t)*(2+ε/4)+ε/4≤2+ε := by
    nlinarith only [hte,mul_nonneg he.le (sub_nonneg.mpr ht1)]
  filter_upwards [arcCell_pairwiseDisjoint,hE (ε/(4*(1+1/t))) (by positivity),
    model_length_bound w (ε/8) (by positivity),eventually_ge_atTop (9:ℝ)] with X hD hE hL hX
  have hsub : (arcCenters X).filter (fun u => u.1≤2)⊆arcCenters X := filter_subset _ _
  rw [actual_principal_eq w X hD]
  have hB := (arc_moments_compare w X 0 hsub t ht).1
  have hm := (principal_model_mass w hX).trans (show 2*((modelRange w X).card:ℝ)≤(2+ε/4)*X by
    linarith [(abs_le.mp hL).2])
  have hz : (1+1/t)*modelError w X≤(ε/4)*X := by
    have h := mul_le_mul_of_nonneg_left hE htc.le
    convert h using 1
    field_simp [htc.ne'] <;> ring
  nlinarith only [hB,hz,mul_le_mul_of_nonneg_left hm (show 0≤1+t by positivity),
    mul_le_mul_of_nonneg_right hcoeff (show 0≤X by linarith)]

end
end Erdos10.Explicit.Signed
