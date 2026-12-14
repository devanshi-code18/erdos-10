import E6.SignedFrozenMass
import E6.SignedDiscreteLimits

/-! # Recovering the remote and one-power major moments from frozen centers -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma norm_dyadic_zero {L : ℕ} (hL : 0<L) : ‖dyadic L 0‖=1 := by
  unfold dyadic
  have h : (L:ℂ)≠0 := by exact_mod_cast hL.ne'
  simp [phase,nsmul_eq_mul,h]

lemma dyadic_half_eq_zero (L : ℕ) : dyadic L (1/2)=dyadic L 0 := by
  unfold dyadic
  apply congrArg (fun x : ℂ => x/(L:ℂ))
  exact sum_congr rfl fun i _ => by simpa using (phase_at_halfInteger i 1 (1/2))

lemma principalCenters_eq_three {X : ℝ} (hQ : 2≤⌊cutoff X⌋₊) :
    (arcCenters X).filter (fun u=>u.1≤2)=({(1,0),(1,1),(2,1)}:Finset (ℕ×ℕ)) := by
  apply le_antisymm (principalCells_subset_three X)
  intro u hu
  simp only [mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl
  · exact mem_filter.mpr ⟨mem_arcCenters.mpr ⟨by decide,by dsimp; omega,by decide,by decide⟩,by decide⟩
  · exact mem_filter.mpr ⟨mem_arcCenters.mpr ⟨by decide,by dsimp; omega,by decide,by decide⟩,by decide⟩
  · exact mem_filter.mpr ⟨mem_arcCenters.mpr ⟨by decide,hQ,by decide,by decide⟩,by decide⟩

lemma frozen_principal_eq_two {X : ℝ} {L : ℕ} (hL : 0<L) (j : ℕ) (hQ : 2≤⌊cutoff X⌋₊) :
    (∑ u∈(arcCenters X).filter (fun u=>u.1≤2),cellWeight u*denSize u*centerPower L j u)=2 := by
  rw [principalCenters_eq_three hQ,sum_insert (by decide),sum_insert (by decide),sum_singleton]
  have h₂ : centerPower L j (2,1)=1 := by
    unfold centerPower
    rw [show center (2,1)=(1/2:ℝ) by norm_num [center],dyadic_half_eq_zero,norm_dyadic_zero hL,one_pow]
  rw [h₂]
  norm_num [cellWeight,denSize,centerPower,center,arcCoeff_one,norm_arcCoeff_two,← dyadic_at_zero_one,
    norm_dyadic_zero hL]

lemma frozen_remote_eq {X : ℝ} {L : ℕ} (hL : 0<L) (j : ℕ) (hQ : 2≤⌊cutoff X⌋₊) :
    (∑ u∈remoteCenters X, cellWeight u*denSize u*centerPower L j u)=
      discreteMoment ⌊cutoff X⌋₊ L j-2 := by
  have hsum := Finset.sum_filter_add_sum_filter_not (s := arcCenters X) (p := fun u=>u.1≤2)
    (f := fun u => cellWeight u*denSize u*centerPower L j u)
  have ht : (arcCenters X).filter (fun u=>¬u.1≤2)=remoteCenters X := by ext u; simp [remoteCenters]
  rw [frozen_principal_eq_two hL j hQ,ht,arcCenters_eq_centersAt] at hsum
  change 2+(∑ u∈remoteCenters X,cellWeight u*denSize u*centerPower L j u)=frozenMoment ⌊cutoff X⌋₊ L j at hsum
  rw [frozenMoment_eq] at hsum
  linarith only [hsum]

lemma model_remote_le_frozen (w : Layout) (j : ℕ) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    modelArcMoment w X j (remoteCenters X)≤
      ((modelRange w X).card:ℝ)*(discreteMoment ⌊cutoff X⌋₊ (bitLength X) j-2)+ε*X := by
  intro ε he
  have hQ := cutoff_tendsto.eventually_ge_atTop 2
  filter_upwards [summation_freeze w j ε he,eventually_ge_atTop (9:ℝ),eventually_bitLength_pos,hQ] with X hE hX hL hQ
  have hQ' : 2≤⌊cutoff X⌋₊ := Nat.le_floor (by exact_mod_cast hQ)
  have hU : remoteCenters X⊆arcCenters X := filter_subset _ _
  have h := (abs_le.mp (hE _ hU)).2
  have hm : (∑ u∈remoteCenters X,cellFrozen w X j u (arcBeta X u)) ≤
      (∑ u∈remoteCenters X,(cellWeight u*denSize u*centerPower (bitLength X) j u)*((modelRange w X).card:ℝ)) := by
    apply sum_le_sum
    intro u hu
    unfold cellFrozen
    have hp := (centerPower_bounds (bitLength X) j u).1
    have h := mul_le_mul_of_nonneg_left (denEnergy_upper w hX (hU hu))
      (show 0≤cellWeight u*centerPower (bitLength X) j u from mul_nonneg (sq_nonneg _) hp)
    convert h using 1 <;> ring
  rw [← Finset.sum_mul,frozen_remote_eq hL j hQ',mul_comm] at hm
  linarith only [h,hm]

lemma model_inner_ge_frozen (w : Layout) (j : ℕ) : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    ((modelRange w X).card:ℝ)*discreteMoment ⌊innerCutoff X⌋₊ (bitLength X) j-ε*X≤
      modelArcMoment w X j (arcCenters X) := by
  intro ε he
  have hp : 0<ε/2 := by positivity
  filter_upwards [summation_freeze w j (ε/2) hp,eventually_finite_center_error w j (ε/2) hp,
    eventually_ge_atTop (9:ℝ)] with X hE hE₂ hX
  let U := centersAt ⌊innerCutoff X⌋₊
  have hU : U⊆arcCenters X := innerCenters_subset (by linarith)
  have hmodel : modelArcMoment w X j U ≤ modelArcMoment w X j (arcCenters X) := by
    unfold modelArcMoment
    exact sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => integral_nonneg (fun _ => by positivity))
  have hm : (∑ u∈U, (cellWeight u*denSize u*centerPower (bitLength X) j u)*((modelRange w X).card:ℝ)) ≤
      (∑ u∈U,(cellFrozen w X j u (arcBeta X u)+cellWeight u*freezeError w X j)) := by
    apply sum_le_sum
    intro u hu
    have hp := centerPower_bounds (bitLength X) j u
    have hlog : 0<Real.log X := Real.log_pos (by linarith)
    have ht : 0<betaWidth X := by unfold betaWidth; positivity
    have hd := mul_le_mul_of_nonneg_left (denEnergy_lower w hX hu)
      (show 0≤cellWeight u*centerPower (bitLength X) j u from mul_nonneg (sq_nonneg _) hp.1)
    have hl : centerPower (bitLength X) j u*(1/(2*betaWidth X))≤1/(2*betaWidth X) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hp.2 (show 0≤1/(2*betaWidth X) by positivity)
    have hb : 1/(2*betaWidth X)≤freezeError w X j := by
      unfold freezeError
      apply le_add_of_nonneg_left
      positivity
    have hscale := mul_le_mul_of_nonneg_left (hl.trans hb) (show 0≤cellWeight u by unfold cellWeight; positivity)
    unfold cellFrozen
    nlinarith only [hd,hscale]
  rw [← Finset.sum_mul,Finset.sum_add_distrib] at hm
  change frozenMoment ⌊innerCutoff X⌋₊ (bitLength X) j*((modelRange w X).card:ℝ) ≤ _ at hm
  rw [frozenMoment_eq,mul_comm] at hm
  have hE₂' : (∑ u∈U,cellWeight u*freezeError w X j) ≤ (ε/2)*X := by
    rw [← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right (sum_le_sum_of_subset_of_nonneg hU (fun _ _ _ => sq_nonneg _))
      (show 0≤freezeError w X j by
        have hlog : 0<Real.log X := Real.log_pos (by linarith)
        have ht : 0<betaWidth X := by unfold betaWidth; positivity
        unfold freezeError
        positivity)).trans hE₂
  have h := (abs_le.mp (hE _ hU)).1
  linarith only [h,hm,hE₂',hmodel]

lemma model_length_ratio (w : Layout) :
    Tendsto (fun X : ℝ => ((modelRange w X).card:ℝ)/X) atTop (nhds 1) := by
  apply Metric.tendsto_nhds.2
  intro ε he
  filter_upwards [model_length_bound w (ε/2) (by positivity),eventually_ge_atTop (1:ℝ)] with X hL hX
  have hx : 0<X := by linarith
  rw [Real.dist_eq,show ((modelRange w X).card:ℝ)/X-1=(((modelRange w X).card:ℝ)-X)/X by field_simp [hx.ne'],
    abs_div,abs_of_pos hx]
  apply (div_lt_iff₀ hx).2
  exact hL.trans_lt (mul_lt_mul_of_pos_right (by linarith) hx)

theorem modelRemote_of_uniformTail (w : Layout) (j : ℕ) (hj : 2≤j) (hT : UniformRamanujanTail cutoff) :
    ModelRemoteInput w j := by
  intro ε he
  have hB := (tendsto_frozen_outer hT j hj).sub (tendsto_const_nhds (x := (2:ℝ)))
  have hR := (model_length_ratio w).mul hB
  have hR' : Tendsto (fun X : ℝ => (((modelRange w X).card:ℝ)/X)*
      (discreteMoment ⌊cutoff X⌋₊ (bitLength X) j-2)) atTop (nhds (2*DeltaK j)) := by
    convert hR using 1 <;> ring
  have h := (tendsto_order.1 hR').2 (2*DeltaK j+ε/2) (by linarith)
  have hε : 0<ε/2 := by positivity
  filter_upwards [h,model_remote_le_frozen w j (ε/2) hε,eventually_ge_atTop (1:ℝ)] with X h hM hX
  have hx : 0<X := by linarith
  have hp := (mul_lt_mul_of_pos_right h hx).le
  have heq : ((modelRange w X).card:ℝ)/X*(discreteMoment ⌊cutoff X⌋₊ (bitLength X) j-2)*X =
      ((modelRange w X).card:ℝ)*(discreteMoment ⌊cutoff X⌋₊ (bitLength X) j-2) := by field_simp [hx.ne']
  rw [heq] at hp
  linarith only [hp,hM]

theorem modelSeed_of_uniformTail (w : Layout) (hT : UniformRamanujanTail innerCutoff) :
    ModelSeedInput w (2*(1+DeltaK 1)) := by
  intro ε he
  let D := 2*(1+DeltaK 1)+Real.log 2/3
  have hR : Tendsto (fun X : ℝ => ((modelRange w X).card:ℝ)/X*
      discreteMoment ⌊innerCutoff X⌋₊ (bitLength X) 1) atTop (nhds D) := by
    simpa [D] using (model_length_ratio w).mul (tendsto_frozen_inner_one hT)
  have h := (tendsto_order.1 hR).1 (D-ε/2) (by linarith)
  have hε : 0<ε/2 := by positivity
  filter_upwards [h,model_inner_ge_frozen w 1 (ε/2) hε,eventually_ge_atTop (1:ℝ)] with X h hM hX
  have hx : 0<X := by linarith
  have hp := (mul_lt_mul_of_pos_right h hx).le
  have heq : ((modelRange w X).card:ℝ)/X*discreteMoment ⌊innerCutoff X⌋₊ (bitLength X) 1*X =
      ((modelRange w X).card:ℝ)*discreteMoment ⌊innerCutoff X⌋₊ (bitLength X) 1 := by field_simp [hx.ne']
  rw [heq] at hp
  change (D-ε)*X≤_
  linarith only [hp,hM]

end
end Erdos10.Explicit.Signed
