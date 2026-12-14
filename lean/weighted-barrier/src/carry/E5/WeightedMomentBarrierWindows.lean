import E5.WeightedMomentBarrierCells

/-! # Finite interval discrepancy for disjoint, mass-preserving cells -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

/-- All prime points of the moving half-open window. -/
def windowPrimes (x y : ℝ) : Finset ℕ :=
  (range (⌊y⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ x < (p:ℝ))

lemma mem_windowPrimes {x y : ℝ} (hy : 0 ≤ y) {p : ℕ} :
    p∈windowPrimes x y ↔ p.Prime ∧ x<(p:ℝ) ∧ (p:ℝ)≤y := by
  simp only [windowPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff hy]
  tauto

lemma mass_eq_sum (w : Weights) (x y : ℝ) : mass w x y=∑ p∈windowPrimes x y,w p*Real.log (p:ℝ) := rfl

lemma mass_unit_nonneg (x y : ℝ) : 0 ≤ mass unitWeights x y := by
  rw [mass_eq_sum]
  simp only [unitWeights,one_mul]
  exact sum_nonneg (fun p _ => Real.log_natCast_nonneg p)

def errorWeight (w : Weights) (p : ℕ) : ℝ := (w p-1)*Real.log (p:ℝ)

lemma abs_errorWeight_le {w : Weights} (hw : BoundedWeights w) {p : ℕ} (hp : p.Prime) :
    |errorWeight w p|≤Real.log (p:ℝ) := by
  unfold errorWeight
  have h := hw p hp
  have hlog := Real.log_natCast_nonneg p
  rw [abs_mul,abs_of_nonneg hlog]
  have ha : |w p-1| ≤ (1:ℝ) := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩
  exact (mul_le_mul_of_nonneg_right ha hlog).trans_eq (one_mul _)

lemma mass_difference_eq (w : Weights) (x y : ℝ) :
    mass w x y-mass unitWeights x y=∑ p∈windowPrimes x y,errorWeight w p := by
  rw [mass_eq_sum,mass_eq_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by simp [unitWeights,errorWeight,sub_mul])

namespace Cell

def primes (J : Cell) : Finset ℕ := J.points.filter Nat.Prime

def prefixErr (J : Cell) (w : Weights) (x : ℝ) : ℝ :=
  ∑ p∈J.primes, if (p:ℝ)≤x then errorWeight w p else 0

def windowErr (J : Cell) (w : Weights) (x y : ℝ) : ℝ :=
  ∑ p∈J.primes, if x<(p:ℝ) ∧ (p:ℝ)≤y then errorWeight w p else 0

lemma mass_eq_prime_sum (J : Cell) (w : Weights) : J.mass w=∑ p∈J.primes,w p*Real.log (p:ℝ) := rfl

lemma errorWeight_sum_eq (J : Cell) (w : Weights) :
    (∑ p∈J.primes,errorWeight w p)=J.mass w-J.mass unitWeights := by
  rw [mass_eq_prime_sum,mass_eq_prime_sum,← sum_sub_distrib]
  exact sum_congr rfl (fun _ _ => by simp [errorWeight,unitWeights,sub_mul])

lemma prefixErr_eq_zero_of_outside (J : Cell) (w : Weights) (hJ : J.mass w=J.mass unitWeights)
    {x : ℝ} (hx : x∉J.span) : J.prefixErr w x=0 := by
  by_cases ha : x<(J.lo:ℝ)
  · exact sum_eq_zero (fun p hp => if_neg fun h => by
      have hL : (J.lo:ℝ)≤p := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).1
      linarith)
  · have hb : (J.hi:ℝ)≤x := le_of_not_gt (fun h=>hx ⟨le_of_not_gt ha,h⟩)
    calc
      J.prefixErr w x = ∑ p∈J.primes,errorWeight w p := by
        apply sum_congr rfl
        intro p hp
        have h : (p:ℝ)<J.hi := by exact_mod_cast (mem_Ico.mp (mem_filter.mp hp).1).2
        exact if_pos (h.le.trans hb)
      _ = 0 := by rw [errorWeight_sum_eq,hJ,sub_self]

lemma windowErr_eq_prefix_sub (J : Cell) (w : Weights) {x y : ℝ} (hxy : x≤y) :
    J.windowErr w x y=J.prefixErr w y-J.prefixErr w x := by
  unfold windowErr prefixErr
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : (p:ℝ)≤x
  · simp [not_lt.mpr h,h,h.trans hxy]
  · simp [h,lt_of_not_ge h]

lemma abs_prefixErr_le (J : Cell) {w : Weights} (hw : BoundedWeights w) (x : ℝ) :
    |J.prefixErr w x|≤J.mass unitWeights := by
  unfold prefixErr
  simp only [J.mass_eq_prime_sum,unitWeights,one_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun p hp => ?_)
  split_ifs
  · exact abs_errorWeight_le hw (mem_filter.mp hp).2
  · simpa using Real.log_natCast_nonneg p

lemma prefixErr_measurable (J : Cell) (w : Weights) : Measurable (J.prefixErr w) := by
  unfold prefixErr
  apply Finset.measurable_sum
  intro p _
  exact measurable_const.ite (measurableSet_le measurable_const measurable_id) measurable_const

lemma windowErr_measurable (J : Cell) (w : Weights) (h : ℝ) :
    Measurable (fun x => J.windowErr w x (x+h)) := by
  unfold windowErr
  apply Finset.measurable_sum
  intro p _
  exact measurable_const.ite ((measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const

lemma windowErr_eq_inter (J : Cell) (w : Weights) {x y : ℝ} (hy : 0≤y) :
    J.windowErr w x y=∑ p∈J.points ∩ windowPrimes x y,errorWeight w p := by
  unfold windowErr primes
  rw [← sum_filter]
  apply sum_congr _ (fun _ _=>rfl)
  ext p
  simp only [mem_filter,mem_inter,mem_windowPrimes hy]
  tauto

end Cell

lemma cells_points_disjoint {S : Finset Cell} (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) :
    (↑S : Set Cell).PairwiseDisjoint Cell.points := by
  intro J hJ K hK hn
  change Disjoint J.points K.points
  rw [Finset.disjoint_left]
  intro p hp hKp
  have hd := hS hJ hK hn
  exact Set.disjoint_left.mp hd ((J.mem_span_iff p).mpr hp) ((K.mem_span_iff p).mpr hKp)

/-- A finite subcollection of repair cells that covers the changed primes in the window. -/
lemma mass_difference_eq_cells (S : Finset Cell) {w : Weights} {x y : ℝ} (hy : 0≤y)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span)
    (hoff : ∀ p∈windowPrimes x y, (∀ J∈S, p∉J.points) → w p=1) :
    mass w x y-mass unitWeights x y=∑ J∈S,J.windowErr w x y := by
  let V := S.biUnion (fun J => J.points ∩ windowPrimes x y)
  have hV : V⊆windowPrimes x y := by
    intro p hp
    obtain ⟨J,hJ,hp⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hp).2
  have hd : (↑S : Set Cell).PairwiseDisjoint (fun J => J.points∩windowPrimes x y) := by
    intro J hJ K hK hne
    exact (cells_points_disjoint hS hJ hK hne).mono inter_subset_left inter_subset_left
  rw [mass_difference_eq]
  simp_rw [Cell.windowErr_eq_inter _ _ hy]
  rw [← sum_biUnion hd]
  change _=∑ p∈V,errorWeight w p
  symm
  refine sum_subset hV ?_
  intro p hp hn
  have he := hoff p hp (fun J hJ hmem => hn (mem_biUnion.mpr ⟨J,hJ,mem_inter.mpr ⟨hmem,hp⟩⟩))
  simp [errorWeight,he]

lemma abs_sum_windowErr_le (S : Finset Cell) {w : Weights} {x y : ℝ} (hy : 0≤y)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hw : BoundedWeights w) :
    |∑ J∈S,J.windowErr w x y| ≤ mass unitWeights x y := by
  let V := S.biUnion (fun J => J.points ∩ windowPrimes x y)
  have hV : V⊆windowPrimes x y := by
    intro p hp
    obtain ⟨J,hJ,hp⟩ := mem_biUnion.mp hp
    exact (mem_inter.mp hp).2
  have hd : (↑S : Set Cell).PairwiseDisjoint (fun J => J.points∩windowPrimes x y) := by
    intro J hJ K hK hne
    exact (cells_points_disjoint hS hJ hK hne).mono inter_subset_left inter_subset_left
  simp_rw [Cell.windowErr_eq_inter _ _ hy]
  rw [← sum_biUnion hd]
  rw [mass_eq_sum]
  simp only [unitWeights,one_mul]
  calc
    _ ≤ ∑ p∈V,|errorWeight w p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ p∈V,Real.log (p:ℝ) := sum_le_sum (fun p hp => abs_errorWeight_le hw ((mem_windowPrimes hy).mp (hV hp)).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hV (fun p _ _ => Real.log_natCast_nonneg p)

/-- If no cell contains either endpoint, all changes inside the window cancel. -/
lemma sum_windowErr_eq_zero_of_no_endpoints (S : Finset Cell) {w : Weights} {x y : ℝ} (hxy : x≤y)
    (hcon : ∀ J∈S,J.mass w=J.mass unitWeights)
    (hx : ∀ J∈S,x∉J.span) (hy : ∀ J∈S,y∉J.span) : ∑ J∈S,J.windowErr w x y=0 := by
  apply sum_eq_zero
  intro J hJ
  rw [J.windowErr_eq_prefix_sub w hxy,J.prefixErr_eq_zero_of_outside w (hcon J hJ) (hx J hJ),
    J.prefixErr_eq_zero_of_outside w (hcon J hJ) (hy J hJ),sub_self]

end
end Erdos10.WeightedBarrier
