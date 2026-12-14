import E5.WeightedMomentBarrierBandCover

/-! # Three neighboring bands give an all-length Selberg bound for the repaired weights -/

namespace Erdos10.WeightedBarrier
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

lemma nearbyBands_card (X : ℝ) : (nearbyBands X).card=3 := by
  rw [nearbyBands,Nat.card_Icc]
  omega

lemma nearby_bandBase_upper {X : ℝ} (hX : 1≤X) {L : ℕ} (hL : L∈nearbyBands X) : (bandBase L:ℝ)≤4*X := by
  have hM : 0<bandLevel X := band_level_pos _
  have hhi := (mem_Icc.mp hL).2
  have hq : (bandBase L:ℝ)≤4*(bandBase (bandLevel X):ℝ) := by
    simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
    have hq' : (2:ℝ)^(L-1)≤(2:ℝ)^(bandLevel X-1+2) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_add] at hq'
    norm_num at hq'
    linarith
  exact hq.trans (mul_le_mul_of_nonneg_left (bandLevel_bounds hX).1 (by norm_num))

lemma nearby_band_budget {X : ℝ} (hX : 2≤X) {L : ℕ} (hL : L∈nearbyBands X) :
    (bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2≤36*X*(Real.log X)^2 := by
  have hx : 0<X := by linarith
  have hn : (1:ℝ)≤bandBase L := by
    simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
    exact one_le_pow₀ (by norm_num)
  have hu := nearby_bandBase_upper (by linarith) hL
  have hlog : Real.log (bandBase L:ℝ)≤3*Real.log X := by
    have h := Real.log_le_log (by linarith : 0<(bandBase L:ℝ)) hu
    rw [Real.log_mul (by norm_num) hx.ne',show (4:ℝ)=2^2 by norm_num,Real.log_pow] at h
    norm_num at h
    linarith only [h,Real.log_le_log (by norm_num : (0:ℝ)<2) hX]
  have hp := pow_le_pow_left₀ (Real.log_nonneg hn) hlog 2
  have h := mul_le_mul hu hp (sq_nonneg _) (by positivity : 0≤4*X)
  nlinarith only [h]

lemma near_filter_eq_sum {c : ℝ} {S : ℕ→Finset Cell} (hv : ∀ L, ValidCells c L (S L))
    (X : ℝ) (j : ℕ) (f : Cell→ℝ) :
    (∑ J∈(cellFamily S (nearbyBands X)).filter (fun J=>J.level=j),f J)=
      ∑ L∈nearbyBands X,∑ J∈(S L).filter (fun J=>J.level=j),f J := by
  have he : (cellFamily S (nearbyBands X)).filter (fun J=>J.level=j)=
      (nearbyBands X).biUnion (fun L=>(S L).filter (fun J=>J.level=j)) := by
    ext J
    simp only [cellFamily,mem_filter,mem_biUnion]
    constructor
    · rintro ⟨⟨L,hL,hJ⟩,hj⟩; exact ⟨L,hL,hJ,hj⟩
    · rintro ⟨L,hL,hJ,hj⟩; exact ⟨⟨L,hL,hJ⟩,hj⟩
  have hd : (↑(nearbyBands X):Set ℕ).PairwiseDisjoint (fun L=>(S L).filter (fun J=>J.level=j)) := by
    intro L _ M _ hLM
    change Disjoint ((S L).filter (fun J=>J.level=j)) ((S M).filter (fun J=>J.level=j))
    rw [Finset.disjoint_left]
    intro J hL hM
    have hl := (hv L).inside J (mem_filter.mp hL).1
    have hm := (hv M).inside J (mem_filter.mp hM).1
    have he : (J.lo:ℝ)∈J.span := ⟨le_rfl,by exact_mod_cast J.lo_lt_hi⟩
    rcases lt_or_gt_of_ne hLM with hn|hn
    · exact Set.disjoint_left.mp (bands_disjoint_ordered hn hl hm) he he
    · exact Set.disjoint_left.mp (bands_disjoint_ordered hn hm hl) he he
  rw [he,sum_biUnion hd]

lemma eventually_nearby (P : ℕ→Prop) (hp : ∀ᶠ L in atTop, P L) :
    ∀ᶠ X : ℝ in atTop, ∀ L∈nearbyBands X,P L := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp hp
  filter_upwards [bandLevel_tendsto.eventually_ge_atTop n] with X hX L hL
  exact hn L (hX.trans (mem_Icc.mp hL).1)

lemma nearby_counts {c : ℝ} {S : ℕ→Finset Cell} {A B : ℝ} (hv : ∀ L, ValidCells c L (S L)) (hB : BandBudgets S A B) : ∀ᶠ X : ℝ in atTop, ∀ j : ℕ,
    ((((cellFamily S (nearbyBands X)).filter (fun J=>J.level=j)).card:ℝ)*(2:ℝ)^(2*j))≤108*A*X*(Real.log X)^2 := by
  filter_upwards [eventually_nearby _ hB.count,eventually_ge_atTop (2:ℝ)] with X hX h2 j
  have h := near_filter_eq_sum hv X j (fun _ => (2:ℝ)^(2*j))
  simp only [sum_const,nsmul_eq_mul] at h
  refine h.le.trans ?_
  calc
    _ ≤ ∑ L∈nearbyBands X, A*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2 := sum_le_sum (fun L hL=>hX L hL j)
    _ ≤ ∑ _∈nearbyBands X,A*(36*X*(Real.log X)^2) := by
      apply sum_le_sum
      intro L hL
      have hh := mul_le_mul_of_nonneg_left (nearby_band_budget h2 hL) hB.nonneg.1
      nlinarith only [hh]
    _ = _ := by rw [sum_const,nsmul_eq_mul,nearbyBands_card]; norm_num; ring

lemma nearby_massSquares {c : ℝ} {S : ℕ→Finset Cell} {A B : ℝ} (hv : ∀ L, ValidCells c L (S L)) (hB : BandBudgets S A B) : ∀ᶠ X : ℝ in atTop, ∀ j : ℕ,
    (∑ J∈(cellFamily S (nearbyBands X)).filter (fun J=>J.level=j),(J.mass unitWeights)^2)≤108*B*X*(Real.log X)^2 := by
  filter_upwards [eventually_nearby _ hB.massSq,eventually_ge_atTop (2:ℝ)] with X hX h2 j
  rw [near_filter_eq_sum hv X j (fun J => (J.mass unitWeights)^2)]
  calc
    _ ≤ ∑ L∈nearbyBands X, B*(bandBase L:ℝ)*(Real.log (bandBase L:ℝ))^2 := sum_le_sum (fun L hL=>hX L hL j)
    _ ≤ ∑ _∈nearbyBands X,B*(36*X*(Real.log X)^2) := by
      apply sum_le_sum
      intro L hL
      have hh := mul_le_mul_of_nonneg_left (nearby_band_budget h2 hL) hB.nonneg.2
      nlinarith only [hh]
    _ = _ := by rw [sum_const,nsmul_eq_mul,nearbyBands_card]; norm_num; ring

lemma integrable_sum_windowErr_sq_of_bounds (S : Finset Cell) {w : Weights} (hw : BoundedWeights w)
    (hS : (↑S:Set Cell).PairwiseDisjoint Cell.span)
    {h a b : ℝ} (ha : 0≤a+h) : IntegrableOn (fun x => (∑ J∈S,J.windowErr w x (x+h))^2) (Set.Icc a b) := by
  let N := ⌈b+h⌉₊
  let B := ∑ p∈(range (N+1)).filter Nat.Prime, |unitWeights p*Real.log (p:ℝ)|
  have hb : b+h≤(N:ℝ) := Nat.le_ceil _
  apply integrableOn_Icc_of_bdd_measurable ((sum_windowErr_measurable S w h).pow_const _) (C := B^2)
  intro x hx
  have hy : 0≤x+h := by linarith [hx.1]
  have h' := abs_sum_windowErr_le S (x := x) hy hS hw
  have hi : mass unitWeights x (x+h)≤B := by
    rw [← windowMassCut_eq unitWeights N hy (by linarith [hx.2])]
    exact (le_abs_self _).trans (abs_windowMassCut_le unitWeights N _ _)
  rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h'.trans hi) 2

/-- All real lengths `1 ≤ h ≤ X`, with the original number of logarithms. -/
theorem selberg_of_compensation {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w)
    (hc : CellCount S) (hs : Selberg2Input unitWeights) : Selberg2Input w := by
  obtain ⟨A,B,hB⟩ := bandBudgets_of_count hw.valid hc hs
  obtain ⟨D,hD,hs⟩ := hs
  refine ⟨2592*B+5184*A+15*D,by have := hB.nonneg.1; have := hB.nonneg.2; positivity,?_⟩
  filter_upwards [nearby_counts hw.valid hB,nearby_massSquares hw.valid hB,hs,eventually_ge_atTop (2:ℝ)] with X hc he hD' hX
  intro h hh hXh
  let F := cellFamily S (nearbyBands X)
  let U := F.filter (fun J=>(J.len:ℝ)≤h)
  let V := F.filter (fun J=>h<(J.len:ℝ))
  let a (x : ℝ) := mass unitWeights x (x+h)-h
  let b (x : ℝ) := ∑ J∈U,J.windowErr w x (x+h)
  let d (x : ℝ) := ∑ J∈V,J.windowErr w x (x+h)
  let t (x : ℝ) := mass w x (x+h)-h
  let R := Set.Icc X (2*X)
  have hF : (↑F:Set Cell).PairwiseDisjoint Cell.span := family_disjoint hw.valid _
  have hU : (↑U:Set Cell).PairwiseDisjoint Cell.span := fun J hJ K hK hn=>hF (mem_filter.mp hJ).1 (mem_filter.mp hK).1 hn
  have hV : (↑V:Set Cell).PairwiseDisjoint Cell.span := fun J hJ K hK hn=>hF (mem_filter.mp hJ).1 (mem_filter.mp hK).1 hn
  have hcon := family_conserves hw (nearbyBands X)
  have h₀ : 0≤h := by linarith
  have hshort := integral_sum_windowErr_sq_le U hw.bounded hU (fun J hJ=>hcon J (mem_filter.mp hJ).1) (a := X) (b := 2*X) h₀
  have hlong := integral_long_windowErr_sq_le V hw.bounded hV (fun J hJ=>hcon J (mem_filter.mp hJ).1)
    (b := 2*X) (h := h) h₀ (ha := show 0≤X+h by linarith)
  have hsep (x : ℝ) (hx : x∈R) : t x=a x+b x+d x := by
    have hδ := nearby_mass_difference hw (by linarith : 1≤X) hx.1 (by linarith [hx.2]) (by linarith : x≤x+h)
    have hsplit := sum_filter_add_sum_filter_not (s := F) (p := fun J=>(J.len:ℝ)≤h)
      (f := fun J=>J.windowErr w x (x+h))
    have hv : F.filter (fun J=>¬(J.len:ℝ)≤h)=V := by ext J; simp [V,not_le]
    rw [hv] at hsplit
    change b x+d x=(∑ J∈F,J.windowErr w x (x+h)) at hsplit
    dsimp [t,a]
    linarith only [hδ,hsplit]
  have hA : 0≤108*A*X*(Real.log X)^2 := by have := hB.nonneg.1; positivity
  have hB' : 0≤108*B*X*(Real.log X)^2 := by have := hB.nonneg.2; positivity
  have hS := short_cell_energy_le F (fun J=>(J.mass unitWeights)^2) hB' h₀ (fun _=>sq_nonneg _) he
  have hV' := long_cells_len_le F hA (by linarith : 0<h) hc
  have hVmul := (le_div_iff₀ (show 0<h by linarith)).mp hV'
  have hVmul' := mul_le_mul_of_nonneg_right hVmul (show 0≤8*h by positivity)
  have ha : IntegrableOn (fun x=>a x^2) R := integrable_mass_error_sq unitWeights (by linarith)
  have hb : IntegrableOn (fun x=>b x^2) R := integrable_sum_windowErr_sq_of_bounds U hw.bounded hU (by linarith)
  have hd : IntegrableOn (fun x=>d x^2) R := integrable_sum_windowErr_sq_of_bounds V hw.bounded hV (by linarith)
  have ht : IntegrableOn (fun x=>t x^2) R := integrable_mass_error_sq w (by linarith)
  have H (x : ℝ) (hx : x∈R) : t x^2≤3*(a x^2+b x^2+d x^2) := by
    rw [hsep x hx]
    nlinarith only [sq_nonneg (a x-b x),sq_nonneg (a x-d x),sq_nonneg (b x-d x)]
  have hab : IntegrableOn (fun x=>a x^2+b x^2) R := Integrable.add ha hb
  have habd : IntegrableOn (fun x=>a x^2+b x^2+d x^2) R := Integrable.add hab hd
  have hI : (∫ x in R,t x^2) ≤ 3*((∫ x in R,a x^2)+(∫ x in R,b x^2)+(∫ x in R,d x^2)) := by
    calc
      _ ≤ ∫ x in R,3*(a x^2+b x^2+d x^2) := setIntegral_mono_on ht (habd.const_mul (3:ℝ)) measurableSet_Icc H
      _ = _ := by rw [integral_const_mul,integral_add hab hd,integral_add ha hb]
  change (∫ x in R,b x^2) ≤ _ at hshort
  change (∫ x in R,d x^2) ≤ _+4*(∫ x in R,a x^2) at hlong
  have hbase := hD' h hh hXh
  change (∫ x in R,a x^2) ≤ _ at hbase
  change (∫ x in R,t x^2) ≤ _
  nlinarith only [hI,hshort,hlong,hS,hVmul',hbase]

end
end Erdos10.WeightedBarrier
