import E6.SignedFrozenMass
import E6.SignedPolyExhaustion

/-! # Common finite-denominator core geometry for both major-arc cutoffs -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def compactBeta (X T : ℝ) (u : ℕ×ℕ) : Set ℝ :=
  if u=(1,0) then Set.Icc 0 (T/X) else if u=(1,1) then Set.Icc (-(T/X)) 0
  else Set.Icc (-(T/X)) (T/X)

def compactCell (X T : ℝ) (u : ℕ×ℕ) : Set ℝ := {α | α-center u∈compactBeta X T u}

def compactCore (Q : ℕ) (T X : ℝ) : Set ℝ := ⋃ u∈centersAt Q, compactCell X T u

lemma compactBeta_measurable (X T : ℝ) (u : ℕ×ℕ) : MeasurableSet (compactBeta X T u) := by
  unfold compactBeta
  split_ifs <;> exact measurableSet_Icc

lemma compactCell_measurable (X T : ℝ) (u : ℕ×ℕ) : MeasurableSet (compactCell X T u) :=
  (compactBeta_measurable X T u).preimage (measurable_id.sub measurable_const)

lemma compactCore_measurable (Q : ℕ) (T X : ℝ) : MeasurableSet (compactCore Q T X) :=
  Finset.measurableSet_biUnion _ (fun u _ => compactCell_measurable X T u)

lemma mem_compactCell {X T : ℝ} {u : ℕ×ℕ} {β : ℝ} : center u+β∈compactCell X T u ↔ β∈compactBeta X T u := by
  change center u+β-center u∈compactBeta X T u ↔ _
  rw [show center u+β-center u=β by ring]

lemma compactBeta_subset {X T : ℝ} (hT : 0≤T/X) (u : ℕ×ℕ) : compactBeta X T u⊆Set.Icc (-(T/X)) (T/X) := by
  unfold compactBeta
  split_ifs
  · exact Set.Icc_subset_Icc (by linarith) le_rfl
  · exact Set.Icc_subset_Icc le_rfl hT
  · exact subset_rfl

lemma compactCell_within {X T : ℝ} {Q : ℕ} {u : ℕ×ℕ} (hu : u∈centersAt Q)
    (hp : 0≤T/X) (hw : T/X≤1/(Q:ℝ)) : compactCell X T u⊆unitInterval := by
  obtain ⟨hq,hq',hb,hc⟩ := mem_centersAt.mp hu
  have hqr : (0:ℝ)<u.1 := by exact_mod_cast hq
  have hQ : (0:ℝ)<Q := by exact_mod_cast hq.trans hq'
  have he : (u.1:ℝ)≤Q := by exact_mod_cast hq'
  have ht := hw.trans (one_div_le_one_div_of_le hqr he)
  intro α hα
  have h : α-center u∈compactBeta X T u := hα
  have h' := compactBeta_subset hp u h
  by_cases h1 : u=(1,0)
  · subst u
    simp only [compactBeta, if_pos rfl, Set.mem_Icc] at h
    norm_num [center] at h
    change α∈Set.Icc 0 1
    exact ⟨h.1,by norm_num at ht; exact h.2.trans ht⟩
  · by_cases h2 : u=(1,1)
    · subst u
      simp only [compactBeta,if_neg h1,if_pos rfl,Set.mem_Icc] at h
      norm_num [center] at h ht
      change α∈Set.Icc 0 1
      constructor <;> linarith [h.1,h.2]
    · have hb' : 1≤u.2 := by
        by_contra hn
        have hz : u.2=0 := by omega
        have hq1 : u.1=1 := by simpa [hz] using hc
        exact h1 (Prod.ext hq1 hz)
      have hb'' : u.2+1≤u.1 := by
        by_contra hn
        have he : u.2=u.1 := by omega
        have hq1 : u.1=1 := by simpa [he] using hc
        exact h2 (Prod.ext hq1 (he.trans hq1))
      have ha₁ : 1/(u.1:ℝ)≤center u := div_le_div_of_nonneg_right (by exact_mod_cast hb') hqr.le
      have ha₂ : center u≤1-1/(u.1:ℝ) := by
        apply (div_le_iff₀ hqr).2
        have he : (1-1/(u.1:ℝ))*(u.1:ℝ)=(u.1:ℝ)-1 := by field_simp [hqr.ne']
        rw [he]
        have hh : (u.2:ℝ)+1≤(u.1:ℝ) := by exact_mod_cast hb''
        linarith
      exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

lemma compact_width {X T P : ℝ} {q : ℕ} (hX : 0<X) (hq : 0<q) (h : T*(q:ℝ)≤P) :
    T/X≤P/((q:ℝ)*X) := by
  have hqr : 0<(q:ℝ) := by exact_mod_cast hq
  calc
    _ = T*q/((q:ℝ)*X) := by field_simp [hX.ne',hqr.ne']
    _ ≤ _ := div_le_div_of_nonneg_right h (by positivity)

lemma compact_core_grh_cells (Q : ℕ) (T : ℝ) (hT : 0≤T) :
    ∀ᶠ X : ℝ in atTop, centersAt Q⊆arcCenters X ∧ ∀ u∈centersAt Q, compactCell X T u⊆arcCell X u := by
  filter_upwards [cutoff_tendsto.eventually_ge_atTop (max (Q:ℝ) (T*Q)),
    eventually_ge_atTop (max (T*Q) 1)] with X hcut hX
  have hx : 0<X := by linarith [(le_max_right (T*(Q:ℝ)) 1).trans hX]
  have hsub : centersAt Q⊆arcCenters X := by
    intro u hu
    obtain ⟨hq,hq',hb,hc⟩ := mem_centersAt.mp hu
    exact mem_arcCenters.mpr ⟨hq,hq'.trans (Nat.le_floor ((le_max_left _ _).trans hcut)),hb,hc⟩
  refine ⟨hsub,?_⟩
  intro u hu α hα
  have h := mem_centersAt.mp hu
  have hq : 0<u.1 := by omega
  have hQ : (0:ℝ)<Q := by exact_mod_cast h.1.trans h.2.1
  have hq' : (u.1:ℝ)≤Q := by exact_mod_cast h.2.1
  have hw : T/X≤1/(Q:ℝ) := by
    apply (div_le_div_iff₀ hx hQ).2
    have hh := (le_max_left (T*(Q:ℝ)) 1).trans hX
    simpa only [one_mul] using hh
  have hi := compactCell_within hu (by positivity) hw hα
  have ht : T/X≤cutoff X/((u.1:ℝ)*X) := compact_width hx hq
    ((mul_le_mul_of_nonneg_left hq' hT).trans ((le_max_right _ _).trans hcut))
  have he := compactBeta_subset (show 0≤T/X by positivity) u hα
  unfold center at he
  exact ⟨hi,⟨by linarith [he.1],by linarith [he.2]⟩⟩

lemma compact_core_grh (Q : ℕ) (T : ℝ) (hT : 0≤T) : ∀ᶠ X : ℝ in atTop,
    compactCore Q T X⊆major X ∧ (↑(centersAt Q):Set (ℕ×ℕ)).PairwiseDisjoint (compactCell X T) := by
  filter_upwards [compact_core_grh_cells Q T hT,arcCell_pairwiseDisjoint] with X hD hG
  refine ⟨?_,?_⟩
  · rw [major_eq_iUnion]
    exact Set.iUnion₂_mono' fun u hu => ⟨u,hD.1 hu,hD.2 u hu⟩
  · intro u hu v hv hne
    exact (hG (hD.1 hu) (hD.1 hv) hne).mono (hD.2 u hu) (hD.2 v hv)

lemma compact_core_uncond (Q : ℕ) (T : ℝ) (hT : 0≤T) : ∀ᶠ X : ℝ in atTop,
    compactCore Q T X⊆unitInterval∩Maj X := by
  have hP : Tendsto Pl atTop atTop := tendsto_rpow_atTop (by norm_num [thetaU])
  filter_upwards [compact_core_grh_cells Q T hT,hP.eventually_ge_atTop (max (Q:ℝ) (T*Q)),
    eventually_ge_atTop (1:ℝ)] with X hD hP hX
  have hx : 0<X := by linarith
  intro α hα
  rcases Set.mem_iUnion.1 hα with ⟨u,hu⟩
  rcases Set.mem_iUnion.1 hu with ⟨hu,hα⟩
  have h := mem_centersAt.mp hu
  have hq : 0<u.1 := by omega
  have hq' : (u.1:ℝ)≤Q := by exact_mod_cast h.2.1
  refine ⟨(hD.2 u hu hα).1,?_⟩
  unfold Maj
  simp only [Set.mem_iUnion]
  refine ⟨u.1,mem_Icc.mpr ⟨h.1,h.2.1.trans (Nat.le_floor ((le_max_left _ _).trans hP))⟩,
    u.2,mem_range.mpr (Nat.lt_succ_of_le h.2.2.1),?_⟩
  have ht : T/X≤Pl X/((u.1:ℝ)*X) := compact_width hx hq
    ((mul_le_mul_of_nonneg_left hq' hT).trans ((le_max_right _ _).trans hP))
  have he := compactBeta_subset (show 0≤T/X by positivity) u hα
  exact ⟨by unfold center at he; linarith [he.1],by unfold center at he; linarith [he.2]⟩

end
end Erdos10.Explicit.Signed
