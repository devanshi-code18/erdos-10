import E5.WeightedMomentBarrierEndpointEnergy

/-! # Long repair cells: charge the union of endpoint starts or the original Selberg error -/

namespace Erdos10.WeightedBarrier
open Filter Finset MeasureTheory
open scoped Classical Topology
noncomputable section

def windowMassCut (w : Weights) (N : ℕ) (h x : ℝ) : ℝ :=
  ∑ p∈(range (N+1)).filter Nat.Prime, if x<(p:ℝ) ∧ (p:ℝ)≤x+h then w p*Real.log (p:ℝ) else 0

lemma windowMassCut_eq (w : Weights) (N : ℕ) {h x : ℝ} (hy : 0≤x+h) (hN : x+h≤(N:ℝ)) :
    windowMassCut w N h x=mass w x (x+h) := by
  rw [windowMassCut,← sum_filter,mass_eq_sum]
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [mem_filter,mem_range,Nat.lt_succ_iff,mem_windowPrimes hy]
  constructor
  · rintro ⟨⟨_,hP⟩,hx,hy⟩
    exact ⟨hP,hx,hy⟩
  · rintro ⟨hP,hx,hy⟩
    exact ⟨⟨by exact_mod_cast hy.trans hN,hP⟩,hx,hy⟩

lemma windowMassCut_measurable (w : Weights) (N : ℕ) (h : ℝ) : Measurable (windowMassCut w N h) := by
  unfold windowMassCut
  apply Finset.measurable_sum
  intro p _
  exact measurable_const.ite ((measurableSet_lt measurable_id measurable_const).inter
    (measurableSet_le measurable_const (measurable_id.add measurable_const))) measurable_const

lemma abs_windowMassCut_le (w : Weights) (N : ℕ) (h x : ℝ) :
    |windowMassCut w N h x|≤∑ p∈(range (N+1)).filter Nat.Prime, |w p*Real.log (p:ℝ)| := by
  unfold windowMassCut
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun _ _ => by split_ifs <;> simp <;> positivity))

lemma integrable_mass_error_sq (w : Weights) {a b h : ℝ} (ha : 0≤a+h) :
    IntegrableOn (fun x => (mass w x (x+h)-h)^2) (Set.Icc a b) := by
  let N := ⌈b+h⌉₊
  let B := ∑ p∈(range (N+1)).filter Nat.Prime, |w p*Real.log (p:ℝ)|
  have hN : b+h≤(N:ℝ) := Nat.le_ceil _
  have hi : IntegrableOn (fun x => (windowMassCut w N h x-h)^2) (Set.Icc a b) := by
    apply integrableOn_Icc_of_bdd_measurable (((windowMassCut_measurable w N h).sub measurable_const).pow_const _) (C := (B+|h|)^2)
    intro x hx
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add_left (abs_windowMassCut_le w N h x) _)) 2
  apply hi.congr_fun _ measurableSet_Icc
  intro x hx
  change (windowMassCut w N h x-h)^2=(mass w x (x+h)-h)^2
  rw [windowMassCut_eq w N (by linarith [hx.1]) (by linarith [hx.2])]

namespace Cell

def endpointIndicator (J : Cell) (d : ℝ) : ℝ→ℝ := (J.shiftedSpan d).indicator (fun _ : ℝ => 1)

lemma endpointIndicator_nonneg (J : Cell) (d x : ℝ) : 0≤J.endpointIndicator d x := by
  by_cases h : x∈J.shiftedSpan d <;> simp [endpointIndicator,h]

lemma endpointIndicator_eq_one (J : Cell) {d x : ℝ} (hx : x+d∈J.span) : J.endpointIndicator d x=1 :=
  Set.indicator_of_mem ((J.mem_shiftedSpan _ _).2 hx) _

lemma endpointIndicator_integrable (J : Cell) (d : ℝ) : Integrable (J.endpointIndicator d) := by
  have he : IntegrableOn (fun _ : ℝ => (1:ℝ)) (J.shiftedSpan d) := integrableOn_const (J.shiftedSpan_finite d)
  exact he.integrable_indicator measurableSet_Ico

lemma integral_endpointIndicator_le (J : Cell) (d a b : ℝ) :
    ∫ x in Set.Icc a b,J.endpointIndicator d x≤(J.len:ℝ) := by
  rw [endpointIndicator,setIntegral_indicator (show MeasurableSet (J.shiftedSpan d) from measurableSet_Ico),
    setIntegral_const,smul_eq_mul,mul_one]
  exact (measureReal_mono Set.inter_subset_right (J.shiftedSpan_finite d)).trans_eq (J.shiftedSpan_volume d)

end Cell

def endpointHits (S : Finset Cell) (h x : ℝ) : ℝ :=
  ∑ J∈S,(J.endpointIndicator 0 x + J.endpointIndicator h x)

lemma endpointHits_nonneg (S : Finset Cell) (h x : ℝ) : 0≤endpointHits S h x :=
  sum_nonneg fun J _=>add_nonneg (J.endpointIndicator_nonneg 0 x) (J.endpointIndicator_nonneg h x)

lemma endpointHits_ge_one (S : Finset Cell) {J : Cell} (hJ : J∈S) {h x : ℝ}
    (he : x∈J.span ∨ x+h∈J.span) : 1≤endpointHits S h x := by
  have hd : J.endpointIndicator 0 x + J.endpointIndicator h x≤endpointHits S h x :=
    single_le_sum (fun K _=>add_nonneg (K.endpointIndicator_nonneg _ _) (K.endpointIndicator_nonneg _ _)) hJ
  rcases he with hx|hx
  · rw [J.endpointIndicator_eq_one (show x+0∈J.span by simpa using hx)] at hd
    linarith only [hd,J.endpointIndicator_nonneg h x]
  · rw [J.endpointIndicator_eq_one hx] at hd
    linarith only [hd,J.endpointIndicator_nonneg 0 x]

lemma endpointHits_integrable (S : Finset Cell) (h : ℝ) : Integrable (endpointHits S h) :=
  integrable_finset_sum _ (fun J _=>(J.endpointIndicator_integrable 0).add (J.endpointIndicator_integrable h))

lemma integral_endpointHits_le (S : Finset Cell) (h a b : ℝ) :
    ∫ x in Set.Icc a b,endpointHits S h x≤2*(∑ J∈S,(J.len:ℝ)) := by
  unfold endpointHits
  rw [integral_finsetSum _ (fun J _=>((J.endpointIndicator_integrable 0).add (J.endpointIndicator_integrable h)).integrableOn),Finset.mul_sum]
  apply sum_le_sum
  intro J _
  rw [integral_add (J.endpointIndicator_integrable 0).integrableOn (J.endpointIndicator_integrable h).integrableOn]
  linarith only [J.integral_endpointIndicator_le 0 a b,J.integral_endpointIndicator_le h a b]

lemma windowErr_sq_le_hits (S : Finset Cell) {w : Weights} (hw : BoundedWeights w)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hcon : ∀ J∈S,J.mass w=J.mass unitWeights)
    {h x : ℝ} (hh : 0≤h) (hx : 0≤x+h) :
    (∑ J∈S,J.windowErr w x (x+h))^2 ≤
      4*h^2*(endpointHits S h x) + 4*(mass unitWeights x (x+h)-h)^2 := by
  let a := ∑ J∈S,J.windowErr w x (x+h)
  let b := mass unitWeights x (x+h)
  let d := endpointHits S h x
  have hb : |a|≤b := abs_sum_windowErr_le S hx hS hw
  have hd : 0≤d := endpointHits_nonneg _ _ _
  change a^2≤4*h^2*d+4*(b-h)^2
  by_cases he : ∃ J∈S,x∈J.span ∨ x+h∈J.span
  · obtain ⟨J,hJ,hj⟩ := he
    have hOne : 1≤d := endpointHits_ge_one _ hJ hj
    by_cases hB : b≤2*h
    · have hsq : a^2≤(2*h)^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans hB) 2
      nlinarith only [hsq,mul_le_mul_of_nonneg_left hOne (show 0≤4*h^2 by positivity),sq_nonneg (b-h)]
    · have hsq : a^2≤(2*(b-h))^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hb.trans (by linarith [lt_of_not_ge hB])) 2
      nlinarith only [hsq,mul_nonneg (show 0≤4*h^2 by positivity) hd]
  · have hz : a=0 := sum_windowErr_eq_zero_of_no_endpoints S (le_add_of_nonneg_right hh) hcon
      (fun J hJ h => he ⟨J,hJ,Or.inl h⟩) (fun J hJ h => he ⟨J,hJ,Or.inr h⟩)
    rw [hz,zero_pow (by decide : 2≠0)]
    positivity

/-- Applicable to any finite subfamily, in particular the cells longer than the window. -/
lemma integral_long_windowErr_sq_le (S : Finset Cell) {w : Weights} (hw : BoundedWeights w)
    (hS : (↑S : Set Cell).PairwiseDisjoint Cell.span) (hcon : ∀ J∈S,J.mass w=J.mass unitWeights)
    {h a b : ℝ} (hh : 0≤h) (ha : 0≤a+h) :
    ∫ x in Set.Icc a b,(∑ J∈S,J.windowErr w x (x+h))^2 ≤
      8*h^2*(∑ J∈S,(J.len:ℝ)) + 4*(∫ x in Set.Icc a b,(mass unitWeights x (x+h)-h)^2) := by
  let m (x : ℝ) := ∑ J∈S,J.windowErr w x (x+h)
  let f (x : ℝ) := m x^2
  let M (x : ℝ) := (mass unitWeights x (x+h)-h)^2
  let g (x : ℝ) := 4*h^2*(endpointHits S h x)+4*M x
  have hg₁ : IntegrableOn (fun x => 4*h^2*(endpointHits S h x)) (Set.Icc a b) :=
    (endpointHits_integrable S h).integrableOn.const_mul _
  have hg₂ : IntegrableOn (fun x => 4*M x) (Set.Icc a b) := (integrable_mass_error_sq unitWeights ha).const_mul _
  have hg : IntegrableOn g (Set.Icc a b) := hg₁.add hg₂
  have hfg (x : ℝ) (hx : x∈Set.Icc a b) : f x≤g x :=
    windowErr_sq_le_hits S hw hS hcon hh (by linarith [hx.1])
  have hf : IntegrableOn f (Set.Icc a b) := by
    refine hg.mono' ((sum_windowErr_measurable S w h).pow_const _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hfg x hx
  calc
    _ ≤ ∫ x in Set.Icc a b,g x := setIntegral_mono_on hf hg measurableSet_Icc hfg
    _ = 4*h^2*(∫ x in Set.Icc a b,endpointHits S h x)+4*(∫ x in Set.Icc a b,M x) := by
      dsimp [g]
      rw [integral_add hg₁ hg₂,integral_const_mul,integral_const_mul]
    _ ≤ _ := by
      have hp := mul_le_mul_of_nonneg_left (integral_endpointHits_le S h a b) (show 0≤4*h^2 by positivity)
      linarith only [hp]

end
end Erdos10.WeightedBarrier
