import E5.WeightedMomentBarrierBandEnergy

/-! # Relevant finite bands for real sliding windows and prefixes -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

/-- Index of the half-open band containing a positive real endpoint. -/
def bandLevel (x : ℝ) : ℕ := Nat.log 2 ⌊x⌋₊+1

lemma band_level_pos (x : ℝ) : 0<bandLevel x := by unfold bandLevel; omega

lemma bandLevel_bounds {x : ℝ} (hx : 1≤x) :
    (bandBase (bandLevel x):ℝ)≤x ∧ x<(2:ℝ)^bandLevel x := by
  have hx₀ : 0≤x := by linarith
  have h1 : 1≤⌊x⌋₊ := (Nat.le_floor_iff hx₀).mpr (by simpa using hx)
  constructor
  · have ha := Nat.pow_log_le_self 2 (show ⌊x⌋₊≠0 by omega)
    have ha' : ((2 ^ Nat.log 2 ⌊x⌋₊ : ℕ):ℝ) ≤ (⌊x⌋₊:ℝ) := by exact_mod_cast ha
    unfold bandBase bandLevel
    rw [Nat.add_sub_cancel]
    exact ha'.trans (Nat.floor_le hx₀)
  · have ha := Nat.lt_pow_succ_log_self (by decide : 1<2) ⌊x⌋₊
    have ha' : ((⌊x⌋₊+1:ℕ):ℝ)≤(2:ℝ)^(Nat.log 2 ⌊x⌋₊+1) := by exact_mod_cast Nat.succ_le_of_lt ha
    push_cast at ha'
    exact (Nat.lt_floor_add_one x).trans_le ha'

lemma bandLevel_tendsto : Tendsto bandLevel atTop atTop := by
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop ((2:ℝ)^n)] with x hx
  have h : 1≤x := (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hx
  have h' := (bandLevel_bounds h).2
  by_contra hn
  have ht : (2:ℝ)^bandLevel x ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith

def nearbyBands (x : ℝ) : Finset ℕ := Icc (bandLevel x) (bandLevel x+2)

def prefixBands (x : ℝ) : Finset ℕ := Icc 1 (bandLevel x)

def cellFamily (S : ℕ→Finset Cell) (T : Finset ℕ) : Finset Cell := T.biUnion S

lemma bandBase_cast_twice {L : ℕ} (hL : 0<L) : 2*(bandBase L:ℝ)=(2:ℝ)^L := by exact_mod_cast twice_bandBase hL

lemma band_bounds_of_span {L : ℕ} {J : Cell} (hJ : inBand L J) {x : ℝ} (hx : x∈J.span) :
    (bandBase L:ℝ)≤x ∧ x<(2:ℝ)^L := by
  have hl : (bandBase L:ℝ)≤J.lo := by exact_mod_cast hJ.2.1
  have hu : (J.hi:ℝ)≤(2:ℝ)^L := by exact_mod_cast hJ.2.2
  exact ⟨hl.trans hx.1,hx.2.trans_le hu⟩

lemma bands_disjoint_ordered {L M : ℕ} (hLM : L<M) {J K : Cell} (hJ : inBand L J) (hK : inBand M K) :
    Disjoint J.span K.span := by
  have hbound : (2:ℝ)^L≤(bandBase M:ℝ) := by
    simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine Set.disjoint_left.mpr fun y hy hz => ?_
  exact not_lt_of_ge ((band_bounds_of_span hK hz).1.trans' hbound) (band_bounds_of_span hJ hy).2

lemma family_disjoint {c : ℝ} {S : ℕ→Finset Cell} (hv : ∀ L, ValidCells c L (S L)) (T : Finset ℕ) :
    (↑(cellFamily S T):Set Cell).PairwiseDisjoint Cell.span := by
  intro J hJ K hK hne
  obtain ⟨L,_,hJL⟩ := mem_biUnion.mp hJ
  obtain ⟨M,_,hKM⟩ := mem_biUnion.mp hK
  rcases lt_trichotomy L M with h|rfl|h
  · exact bands_disjoint_ordered h ((hv L).inside J hJL) ((hv M).inside K hKM)
  · exact (hv L).disjoint hJL hKM hne
  · exact (bands_disjoint_ordered h ((hv M).inside K hKM) ((hv L).inside J hJL)).symm

lemma nearby_mem_of_span {X y : ℝ} (hX : 1≤X) (hx : X≤y) (hy : y≤3*X)
    {L : ℕ} {J : Cell} (hJ : inBand L J) (hz : y∈J.span) : L∈nearbyBands X := by
  obtain ⟨hm,hm'⟩ := bandLevel_bounds hX
  let M := bandLevel X
  have hM : 0<M := band_level_pos X
  have h0 := band_bounds_of_span hJ hz
  refine mem_Icc.mpr ⟨?_,?_⟩
  · by_contra hn
    have hb : (2:ℝ)^L≤(bandBase M:ℝ) := by
      simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    linarith only [hb,h0.2,hm,hx]
  · by_contra hn
    have hb : (2:ℝ)^(M+2)≤(bandBase L:ℝ) := by
      simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hb
    norm_num at hb
    linarith only [hb,h0.1,hy,hm']

lemma prefix_mem_of_span {X y : ℝ} (hX : 1≤X) (hy : y≤X) {L : ℕ} {J : Cell}
    (hJ : inBand L J) (hz : y∈J.span) : L∈prefixBands X := by
  refine mem_Icc.mpr ⟨hJ.1,?_⟩
  by_contra h
  have hh : (2:ℝ)^bandLevel X≤(bandBase L:ℝ) := by
    simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [hh,(band_bounds_of_span hJ hz).1,hy,(bandLevel_bounds hX).2]

lemma family_conserves {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w) (T : Finset ℕ) :
    ∀ J∈cellFamily S T,J.mass w=J.mass unitWeights := by
  intro J hJ
  obtain ⟨L,_,hJL⟩ := mem_biUnion.mp hJ
  exact hw.conserves L J hJL

lemma nearby_mass_difference {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w)
    {X x y : ℝ} (hX : 1≤X) (hx : X≤x) (hy : y≤3*X) (hxy : x≤y) :
    mass w x y-mass unitWeights x y=(∑ J∈cellFamily S (nearbyBands X),J.windowErr w x y) := by
  have hy₀ : 0≤y := by linarith
  apply mass_difference_eq_cells _ hy₀ (family_disjoint hw.valid _)
  intro p hp hoff
  have hP := (mem_windowPrimes hy₀).mp hp
  apply hw.matchesOff p hP.1
  intro L J hJ hmem
  have hspan := (J.mem_span_iff p).mpr hmem
  have ht := nearby_mem_of_span hX (hx.trans hP.2.1.le) (hP.2.2.trans hy) ((hw.valid L).inside J hJ) hspan
  exact hoff J (mem_biUnion.mpr ⟨L,ht,hJ⟩) hmem

lemma prefix_mass_difference {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w)
    {x : ℝ} (hx : 1≤x) :
    mass w 0 x-mass unitWeights 0 x=(∑ J∈cellFamily S (prefixBands x),J.prefixErr w x) := by
  let T := prefixBands x
  have hx₀ : 0≤x := by linarith
  have hW := mass_difference_eq_cells (cellFamily S T) hx₀ (family_disjoint hw.valid T)
    (w := w) (x := 0) (fun p hp hoff => by
      have hP := (mem_windowPrimes hx₀).mp hp
      apply hw.matchesOff p hP.1
      intro L J hJ hmem
      have hspan := (J.mem_span_iff p).mpr hmem
      have ht := prefix_mem_of_span hx hP.2.2 ((hw.valid L).inside J hJ) hspan
      exact hoff J (mem_biUnion.mpr ⟨L,ht,hJ⟩) hmem)
  rw [hW]
  apply sum_congr rfl
  intro J hJ
  obtain ⟨L,hLT,hJL⟩ := mem_biUnion.mp hJ
  have hL := (hw.valid L).inside J hJL
  have hN : 0<(bandBase L:ℝ) := by unfold bandBase; positivity
  have h0 : (0:ℝ)∉J.span := fun h => not_le_of_gt hN (band_bounds_of_span hL h).1
  rw [J.windowErr_eq_prefix_sub w hx₀,J.prefixErr_eq_zero_of_outside w (hw.conserves L J hJL) h0,sub_zero]

end
end Erdos10.WeightedBarrier
