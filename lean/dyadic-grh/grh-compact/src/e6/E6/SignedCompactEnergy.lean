import E6.SignedCompactCoreGeometry

/-! # Mass estimates on fixed width cores from the consecutive-frequency spectrum -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory
open scoped Topology Classical
noncomputable section

def coreReference (u : ℕ×ℕ) : Set ℝ :=
  if u=(1,0) then Set.Icc 0 (1/2) else if u=(1,1) then Set.Icc (-(1/2)) 0
  else Set.Icc (-(1/2)) (1/2)

lemma coreReference_measurable (u : ℕ×ℕ) : MeasurableSet (coreReference u) := by
  unfold coreReference
  split_ifs <;> exact measurableSet_Icc

lemma coreReference_subset (u : ℕ×ℕ) : coreReference u⊆Set.Icc (-(1/2):ℝ) (1/2) := by
  unfold coreReference
  split_ifs
  · exact Set.Icc_subset_Icc (by norm_num) le_rfl
  · exact Set.Icc_subset_Icc le_rfl (by norm_num)
  · exact subset_rfl

lemma compactBeta_eq_inter {X T : ℝ} (ht : 0≤T/X) (ht' : T/X≤1/2) (u : ℕ×ℕ) :
    compactBeta X T u = coreReference u∩Set.Icc (-(T/X)) (T/X) := by
  unfold compactBeta coreReference
  split_ifs <;> ext β <;> simp only [Set.mem_Icc,Set.mem_inter_iff] <;> constructor
  all_goals
    first
    | rintro ⟨ha,hb⟩
      exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩
    | rintro ⟨⟨ha,hb⟩,hc,hd⟩
      exact ⟨by linarith,by linarith⟩

lemma coreReference_energy (w : Layout) (X : ℝ) {Q : ℕ} {u : ℕ×ℕ}
    (hu : u∈centersAt Q) :
    (∫ β in coreReference u,‖V w X β‖^2)=denSize u*((modelRange w X).card:ℝ) := by
  obtain ⟨hq,hq',hb,hc⟩ := mem_centersAt.mp hu
  by_cases h : u=(1,0)
  · subst u
    rw [coreReference,if_pos rfl,(model_half_energy w X).1]
    simp [denSize]
    ring
  by_cases h' : u=(1,1)
  · subst u
    rw [coreReference,if_neg h,if_pos rfl,(model_half_energy w X).2]
    simp [denSize]
    ring
  have hq'' : u.1≠1 := by
    intro he
    have hh : u.2=0 ∨ u.2=1 := by omega
    exact hh.elim (fun e=>h (Prod.ext he e)) (fun e=>h' (Prod.ext he e))
  rw [coreReference,if_neg h,if_neg h',half_energy]
  simp [denSize,hq'']

lemma compactBeta_energy (w : Layout) {X T : ℝ} (hx : 0<X) (hT : 0<T) (ht : T/X≤1/2)
    {Q : ℕ} {u : ℕ×ℕ} (hu : u∈centersAt Q) :
    denSize u*((modelRange w X).card:ℝ)-X/(2*T) ≤
      (∫ β in compactBeta X T u,‖V w X β‖^2) ∧
    (∫ β in compactBeta X T u,‖V w X β‖^2) ≤ denSize u*((modelRange w X).card:ℝ) := by
  let A := coreReference u
  let B := Set.Icc (-(T/X)) (T/X)
  let f (β : ℝ) := ‖V w X β‖^2
  have hA : MeasurableSet A := coreReference_measurable _
  have hB : MeasurableSet B := measurableSet_Icc
  have hAi := coreReference_subset u
  have hf : IntegrableOn f A := ((cont_V w X).norm.pow 2).integrableOn_Icc.mono_set hAi
  have hAB : compactBeta X T u=A∩B := compactBeta_eq_inter (by positivity) ht _
  have hs := integral_inter_add_sdiff hB hf
  have ha : (∫ β in A,f β)=denSize u*((modelRange w X).card:ℝ) := coreReference_energy w X hu
  have htail := model_energy_upper_tail w X (T/X) (by positivity) (A\B) (hA.diff hB)
    (Set.sdiff_subset.trans hAi) (fun β hb=>lt_of_not_ge (fun h=>hb.2 (abs_le.mp h)))
  have hform : 1/(2*(T/X))=X/(2*T) := by field_simp [hx.ne',hT.ne']
  rw [hform] at htail
  rw [hAB]
  constructor
  · change _ ≤ ∫ β in A∩B,f β
    linarith only [htail,hs,ha]
  · rw [← ha]
    exact setIntegral_mono_set hf (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall Set.inter_subset_left)

lemma compactBeta_volume_le {X T : ℝ} (ht : 0≤T/X) (u : ℕ×ℕ) :
    volume.real (compactBeta X T u)≤2*(T/X) := by
  have h := measureReal_mono (μ := volume) (compactBeta_subset ht u) measure_Icc_lt_top.ne
  refine h.trans_eq ?_
  rw [Real.volume_real_Icc,max_eq_left (show 0≤T/X - -(T/X) by linarith)]
  ring

lemma compact_sum_integral (Q : ℕ) (T X : ℝ) {f : ℝ→ℝ} (hf : Continuous f)
    (hU : compactCore Q T X⊆unitInterval)
    (hdis : (↑(centersAt Q):Set (ℕ×ℕ)).PairwiseDisjoint (compactCell X T)) :
    (∫ α in compactCore Q T X,f α)=
      ∑ u∈centersAt Q, ∫ β in compactBeta X T u, f (center u+β) := by
  unfold compactCore
  rw [integral_biUnion_finset _ (fun u _=>compactCell_measurable X T u) hdis]
  · refine sum_congr rfl fun u _ => ?_
    have hh : (fun β : ℝ => center u+β) ⁻¹' compactCell X T u=compactBeta X T u := by
      ext β
      exact mem_compactCell
    have h := (measurePreserving_add_left (volume:Measure ℝ) (center u)).setIntegral_preimage_emb
      (MeasurableEquiv.addLeft (center u)).measurableEmbedding f (compactCell X T u)
    rw [hh] at h
    exact h.symm
  · intro u hu
    apply hf.integrableOn_Icc.mono_set
    exact (Set.subset_iUnion₂_of_subset u hu subset_rfl).trans hU

end
end Erdos10.Explicit.Signed
