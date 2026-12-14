import E6.SignedFrozenCenters

/-! # Summing the freezing error and fitting the inner arcs -/

namespace Erdos10.Explicit.Signed
open Finset Filter MeasureTheory
open scoped Topology Classical
noncomputable section

def freezeError (w : Layout) (X : ℝ) (j : ℕ) : ℝ :=
  (((2*j:ℕ):ℝ)*(4*Real.pi*((2^bitLength X:ℕ):ℝ)*betaWidth X))*
    ((modelRange w X).card:ℝ)+1/(2*betaWidth X)

lemma eventually_finite_center_error (w : Layout) (j : ℕ) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    (∑ u∈arcCenters X,cellWeight u)*freezeError w X j≤ε*X := by
  intro ε he
  let A : ℝ := ((2*j:ℕ):ℝ)*4*Real.pi
  have hA : 0≤A := by dsimp [A]; positivity
  let d := ε/(8*(A+1))
  have hd : 0<d := by dsimp [d]; positivity
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (max 1 (2/ε))
  filter_upwards [eventually_weight_sum_le, log_weighted_shift_small 4 d hd,
    model_length_bound w 1 (by norm_num),hlog,eventually_ge_atTop (1:ℝ)] with X hs hsmall hlen hlog hX
  have h₁ : 1≤Real.log X := (le_max_left _ _).trans hlog
  have h₂ : 2/ε≤Real.log X := (le_max_right _ _).trans hlog
  have hεx : 2≤ε*Real.log X := by simpa only [mul_comm] using (div_le_iff₀ he).mp h₂
  have hx : 0<X := by linarith
  have hl : 0<Real.log X := by linarith
  have hlen' : ((modelRange w X).card:ℝ)≤2*X := by linarith [(abs_le.mp hlen).2]
  have hN : 0≤freezeError w X j := by unfold freezeError betaWidth; positivity
  have hdelta : 4*A*d≤ε/2 := by
    dsimp [d]
    -- Clear the single positive constant denominator.
    field_simp [show A+1≠0 by positivity] <;> nlinarith only [he,mul_nonneg he.le hA]
  calc
    _ ≤ (2*Real.log X)*freezeError w X j := mul_le_mul_of_nonneg_right hs hN
    _ ≤ (2*Real.log X)*((A*((2^bitLength X:ℕ):ℝ)*betaWidth X)*(2*X)+1/(2*betaWidth X)) := by
      unfold freezeError
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [show ((2*j:ℕ):ℝ)*(4*Real.pi*((2^bitLength X:ℕ):ℝ)*betaWidth X)=
        A*((2^bitLength X:ℕ):ℝ)*betaWidth X by dsimp [A]; ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_left hlen'
        (show 0≤A*((2^bitLength X:ℕ):ℝ)*betaWidth X by unfold betaWidth; positivity)) _
    _ = 4*A*((Real.log X)^4*((2^bitLength X:ℕ):ℝ))+X/(Real.log X)^2 := by
      unfold betaWidth
      field_simp [hx.ne',hl.ne'] <;> ring
    _ ≤ 4*A*(d*X)+(ε/2)*X := by
      apply add_le_add (mul_le_mul_of_nonneg_left hsmall (by positivity))
      have hsq : Real.log X ≤ (Real.log X)^2 := by nlinarith [sq_nonneg (Real.log X-1)]
      apply (div_le_iff₀ (pow_pos hl 2)).2
      nlinarith only [mul_le_mul_of_nonneg_left hsq he.le,
        mul_le_mul_of_nonneg_right hεx hx.le,
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq he.le) hx.le]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hdelta hx.le
      nlinarith only [h]

/-- Freeze across any subcollection of the major cells. -/
lemma summation_freeze (w : Layout) (j : ℕ) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    ∀ U⊆arcCenters X,
      |modelArcMoment w X j U-(∑ u∈U,cellFrozen w X j u (arcBeta X u))|≤ε*X := by
  intro ε he
  filter_upwards [eventually_finite_center_error w j ε he,eventually_ge_atTop (9:ℝ)] with X hE hX
  have hlog : 0<Real.log X := Real.log_pos (by linarith)
  have hx : 0<X := by linarith
  have hwidth : 0<betaWidth X := by unfold betaWidth; positivity
  intro U hU
  unfold modelArcMoment
  change |(∑ u∈U,cellModel w X j u (arcBeta X u))-(∑ u∈U,cellFrozen w X j u (arcBeta X u))|≤_
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ u∈U, |cellModel w X j u (arcBeta X u)-cellFrozen w X j u (arcBeta X u)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ u∈U, cellWeight u*freezeError w X j :=
      sum_le_sum (fun u hu => cell_freeze w X j u _ hwidth _ (arcBeta_measurable _ _) (arcBeta_in_half hX (hU hu)))
    _ ≤ ∑ u∈arcCenters X,cellWeight u*freezeError w X j :=
      sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => by unfold cellWeight freezeError; positivity)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact hE

lemma denEnergy_upper (w : Layout) {X : ℝ} (hX : 9≤X) {u : ℕ×ℕ} (hu : u∈arcCenters X) :
    (∫ β in arcBeta X u,‖V w X β‖^2) ≤ denSize u*((modelRange w X).card:ℝ) := by
  have hf : Continuous (fun β => ‖V w X β‖^2) := (cont_V w X).norm.pow 2
  have hi := arcBeta_in_half hX hu
  by_cases h : u.1=1
  · obtain ⟨q,b⟩ := u
    dsimp at h
    subst q
    have hb := (mem_arcCenters.mp hu).2.2.1
    interval_cases b
    · have hsub : arcBeta X (1,0)⊆Set.Icc (0:ℝ) (1/2) := by
        intro β hb
        have hc : β∈unitInterval := by simpa [center] using hb.1
        exact ⟨hc.1,(hi hb).2⟩
      calc
        _ ≤ ∫ β in Set.Icc (0:ℝ) (1/2),‖V w X β‖^2 := setIntegral_mono_set hf.integrableOn_Icc
          (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall hsub)
        _ = _ := by rw [(model_half_energy w X).1]; simp [denSize]; ring
    · have hsub : arcBeta X (1,1)⊆Set.Icc (-(1/2):ℝ) 0 := by
        intro β hb
        have hc : 1+β∈unitInterval := by simpa [center] using hb.1
        exact ⟨(hi hb).1,by linarith [hc.2]⟩
      calc
        _ ≤ ∫ β in Set.Icc (-(1/2):ℝ) 0,‖V w X β‖^2 := setIntegral_mono_set hf.integrableOn_Icc
          (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall hsub)
        _ = _ := by rw [(model_half_energy w X).2]; simp [denSize]; ring
  · calc
      _ ≤ ∫ β in Set.Icc (-(1/2):ℝ) (1/2),‖V w X β‖^2 := setIntegral_mono_set hf.integrableOn_Icc
        (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall hi)
      _ = _ := by rw [half_energy]; simp [denSize,h]

lemma denEnergy_lower (w : Layout) {X : ℝ} (hX : 9≤X) {u : ℕ×ℕ}
    (hu : u∈centersAt ⌊innerCutoff X⌋₊) :
    denSize u*((modelRange w X).card:ℝ)-1/(2*betaWidth X) ≤
      ∫ β in arcBeta X u,‖V w X β‖^2 := by
  let t := betaWidth X
  let f (β : ℝ) := ‖V w X β‖^2
  have hf : Continuous f := (cont_V w X).norm.pow 2
  have hXp : 0<X := by linarith
  have hlog : 0<Real.log X := Real.log_pos (by linarith)
  have ht : 0<t := by dsimp [t,betaWidth]; positivity
  obtain ⟨hq,hq',hb,hc⟩ := mem_centersAt.mp hu
  have hqr : 0<(u.1:ℝ) := by exact_mod_cast hq
  have hin : 0 ≤ innerCutoff X := by unfold innerCutoff cutoff; positivity
  have hq₁ : (u.1:ℝ) ≤ innerCutoff X := (by exact_mod_cast hq' : (u.1:ℝ)≤⌊innerCutoff X⌋₊).trans (Nat.floor_le hin)
  have hQT : t≤cutoff X/((u.1:ℝ)*X) := by
    have h := (le_div_iff₀ (pow_pos hlog 3)).mp hq₁
    apply (le_div_iff₀ (by positivity)).2
    dsimp [t,betaWidth]
    convert h using 1
    field_simp [hXp.ne'] <;> ring
  have hP : cutoff X≤X/2 := by
    apply (cutoff_le_sqrt (by linarith : 3≤X)).trans
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg (X-4)]
  have hQT' : t≤1/(2*(u.1:ℝ)) := hQT.trans (by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_le_mul_of_nonneg_left hP (show 0≤2*(u.1:ℝ) by positivity)])
  have hAux (A : Set ℝ) (hA : MeasurableSet A) (hAi : A⊆Set.Icc (-(1/2):ℝ) (1/2))
      (hAs : A∩Set.Icc (-t) t⊆arcBeta X u) (hfA : (∫ β in A,f β)=denSize u*((modelRange w X).card:ℝ)) :
      denSize u*((modelRange w X).card:ℝ)-1/(2*t) ≤ ∫ β in arcBeta X u,f β := by
    have hf' : IntegrableOn f A := hf.integrableOn_Icc.mono_set hAi
    have hs := integral_inter_add_sdiff (t := Set.Icc (-t) t) measurableSet_Icc hf'
    rw [hfA] at hs
    have hB := model_energy_upper_tail w X t ht _ (hA.diff measurableSet_Icc) (Set.sdiff_subset.trans hAi)
      (fun β hb => lt_of_not_ge (fun h => hb.2 (abs_le.mp h)))
    have hJ := setIntegral_mono_set (integrable_arcBeta hf X u)
      (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall hAs)
    linarith only [hs,hB,hJ]
  have hβ (β : ℝ) (hβ : β∈Set.Icc (-t) t) : center u+β∈arc X u.1 u.2 := by
    exact ⟨by dsimp [arc,center]; linarith [hβ.1],by dsimp [arc,center]; linarith [hβ.2]⟩
  by_cases h : u.1=1
  · obtain ⟨q,b⟩ := u
    dsimp at h hb
    subst q
    have hsmall : t≤1/2 := by simpa using hQT'
    interval_cases b
    · apply hAux (Set.Icc (0:ℝ) (1/2)) measurableSet_Icc (fun _ h=>⟨by linarith [h.1],h.2⟩)
      · intro β hh
        refine ⟨?_,hβ _ hh.2⟩
        change center (1,0)+β∈Set.Icc (0:ℝ) 1
        simp only [center,Nat.cast_zero,zero_div,zero_add,Set.mem_Icc]
        exact ⟨hh.1.1,by linarith [hh.1.2]⟩
      · change (∫ β in Set.Icc (0:ℝ) (1/2),‖V w X β‖^2)=_
        rw [(model_half_energy w X).1]
        simp [denSize]
        ring
    · apply hAux (Set.Icc (-(1/2):ℝ) 0) measurableSet_Icc (fun _ h=>⟨h.1,by linarith [h.2]⟩)
      · intro β hh
        refine ⟨?_,hβ _ hh.2⟩
        change center (1,1)+β∈Set.Icc (0:ℝ) 1
        simp only [center,Nat.cast_one,div_one,Set.mem_Icc]
        exact ⟨by linarith [hh.1.1],by linarith [hh.1.2]⟩
      · change (∫ β in Set.Icc (-(1/2):ℝ) 0,‖V w X β‖^2)=_
        rw [(model_half_energy w X).2]
        simp [denSize]
        ring
  · apply hAux (Set.Icc (-(1/2):ℝ) (1/2)) measurableSet_Icc subset_rfl
    · intro β hh
      have hbn : 1≤u.2 ∧ u.2+1≤u.1 := by
        constructor
        · by_contra h'; have : u.2=0 := by omega
          simp [this] at hc
          exact h hc
        · by_contra h'; have : u.2=u.1 := by omega
          rw [this] at hc
          have : u.1=1 := by simpa using hc
          exact h this
      have ha₁ : 1/(u.1:ℝ)≤center u := div_le_div_of_nonneg_right (by exact_mod_cast hbn.1) hqr.le
      have ha₂ : center u≤1-1/(u.1:ℝ) := by
        apply (div_le_iff₀ hqr).2
        have he : (1-1/(u.1:ℝ))*(u.1:ℝ)=(u.1:ℝ)-1 := by field_simp [hqr.ne']
        rw [he]
        have hh : (u.2:ℝ)+1≤(u.1:ℝ) := by exact_mod_cast hbn.2
        linarith
      have ha₃ : t≤1/(u.1:ℝ) := hQT'.trans (by
        apply one_div_le_one_div_of_le hqr
        linarith)
      exact ⟨⟨by linarith [hh.2.1],by linarith [hh.2.2]⟩,hβ _ hh.2⟩
    · exact (half_energy w X).trans (by simp [denSize,h])

end
end Erdos10.Explicit.Signed
