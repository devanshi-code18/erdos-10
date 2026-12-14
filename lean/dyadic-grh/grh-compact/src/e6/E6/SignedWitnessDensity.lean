import E6.SignedCompactMajor
import E6.SignedPRTransfer

/-! # The three witness deductions, independent of the finite Gram computation -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma support_degrees_from_zero_one (K : ℕ) (a : ℕ→ℝ) (h0 : a 0=0) (h1 : a 1=0) :
    ∀ j∈polySupport K a, 2≤j := by
  intro j hj
  have hn := (mem_filter.mp hj).2
  by_contra h
  have hj' : j≤1 := by omega
  interval_cases j
  · exact hn h0
  · exact hn h1

lemma density_weaken (w : Layout) (K : ℕ) {p q : ℝ} (hpq : p≤q)
    (h : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n=>¬IsRep K n)).card:ℝ)≤(p+ε)*(X/2)) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n=>¬IsRep K n)).card:ℝ)≤(q+ε)*(X/2) := by
  intro ε he
  filter_upwards [h ε he,eventually_ge_atTop (0:ℝ)] with X h hX
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hpq]) (by positivity))

lemma summable_poly_compact (K : ℕ) (a : ℕ→ℝ) (h0 : a 0=0) :
    Summable (compactLocal (fun z=>‖polyEval K a z‖^2)) := by
  have hsum : Summable (fun e => coeffEnergy K a*(∑ j∈polySupport K a, deltaTerm j e)) := by
    apply Summable.mul_left
    apply summable_sum
    intro j hj
    have h : j≠0 := by intro he; subst j; exact (mem_filter.mp hj).2 h0
    exact summable_deltaTerm j (by omega)
  apply Summable.of_nonneg_of_le _ _ hsum
  · intro e
    unfold compactLocal
    split_ifs
    · exact mul_nonneg (cc_nonneg _) (sum_nonneg (fun _ _=>sq_nonneg _))
    · exact le_rfl
  · intro e
    unfold compactLocal deltaTerm
    split_ifs with he
    · simp only [if_pos he]
      rw [← Finset.mul_sum,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (cc_nonneg _)
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact sum_le_sum (fun b _=>by simpa only [Finset.mul_sum] using polyEval_sq_le_pure K a (phi e (b:ZMod e)))
    · simp [he]

lemma grh_witness_density (w : Layout) (a : ℕ→ℝ) (ha : ∑ j∈range (10+1), a j=1) (h0 : a 0=0) (h1 : a 1=0)
    {d m : ℝ} (hD : compactDelta 10 a≤d) (hm : 0 ≤ m) (hden : 0<1+d+(seedCap w/2)*m)
    (hA : 2*(1+DeltaK 1)≤a1cap) (hAdd : DyadicGRH.SignedAdditiveGRH)
    (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hRegion : RegionCap (78/100) (716345/1000000) m (polyEval 10 a))
    (hPair : ∀ ε>0, ∀ᶠ X in atTop, ∀ i∈range (bitLength X),∀ j∈(range (bitLength X)).erase i,
      wPair (inputPrimes w X) (gap i j)≤(pairFactor w+ε)*X*singularSeries (gap i j)) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤
        ((d+(seedCap w/2)*m)/(1+d+(seedCap w/2)*m)+ε)*(X/2) := by
  have hp := primeAdditiveEstimate_of_grh w hAdd
  have hPNT := primeNumber_of_primeAdditive (primeAdditiveEstimate_of_grh .prefix hAdd)
  have hFirst : ShiftFirstInput 10 a w (inputPrimes w) bitLength := by
    intro j hj _
    exact tendsto_short_first w j (by have := mem_range.mp hj; omega) hPNT
  have hMaj := signedGRHMajor w 10 a ha hp (support_degrees_from_zero_one 10 a h0 h1)
    (summable_poly_compact 10 a h0) hD
  have hA₀ : 0≤2*(1+DeltaK 1) := by linarith [DeltaK_nonneg 1]
  have hM := seed_major_of_model w (2*(1+DeltaK 1)) hA₀ arcMomentDecomposition_checked
    (majorError_of_primeAdditive w hp) (modelSeed_of_uniformTail w uniform_tail_inner_witness)
  have hSeed := short_seed_of_prior w hPNT hA singularAverageInput_deltaOne hM hPair
  obtain ⟨B,hE⟩ := grh_exceptional_witness w a m hp hLi (prRadialInput_of_printed hPR) hRegion
  exact signed_poly_density 10 a w (inputPrimes w) bitLength major
    (combinedBad bitLength (78/100) (716344/1000000)) d (seedCap w/2) m B hm hden ha
    (Eventually.of_forall (fun _ _ hp=>inputPrime_odd_prime hp)) hFirst hMaj hSeed hE

/-- Signed GRH prefix witness with the explicit local variance cap. -/
theorem signed_k10_grh_prefix_01656_of_delta (hA : 2*(1+DeltaK 1)≤a1cap)
    (hCap : compactDelta 10 (coeffsOf grhPrefixWitness)≤3747807448/10^13)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1656/1000000+ε)*(X/2) := by
  let d : ℝ := 3747807448/10^13
  let m : ℝ := 3903591692/10^13
  let a := coeffsOf grhPrefixWitness
  have h0 : a 0=0 := by norm_num [a,coeffsOf,grhPrefixWitness,List.getD]
  have h1 : a 1=0 := by norm_num [a,coeffsOf,grhPrefixWitness,List.getD]
  have ha : ∑ j∈range (10+1), a j=1 := coeffsOf_sum_eq_one grhPrefixWitness_length grhPrefixWitness_sum
  have hR : RegionCap (78/100) (716345/1000000) m (polyEval 10 a) := by
    simpa only [a,m,funext (polyEval_eq_ratPoly grhPrefixWitness_length)] using grhPrefixWitness_region
  have h := grh_witness_density .prefix a ha h0 h1 (show compactDelta 10 a≤d from hCap)
    (by norm_num [m]) (by norm_num [d,m,seedCap]) hA hAdd hLi hPR hR (pair_bound_prefix hJT eventually_jumps_lt)
  exact density_weaken .prefix 10 (by norm_num [d,m,seedCap]) h

/-- Signed GRH dyadic witness, independent of the prefix sieve. -/
theorem signed_k10_grh_window_01954_of_delta (hA : 2*(1+DeltaK 1)≤a1cap)
    (hCap : compactDelta 10 (coeffsOf grhWindowWitness)≤4215412609/10^13)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1954/1000000+ε)*(X/2) := by
  let d : ℝ := 4215412609/10^13
  let m : ℝ := 3773457604/10^13
  let a := coeffsOf grhWindowWitness
  have h0 : a 0=0 := by norm_num [a,coeffsOf,grhWindowWitness,List.getD]
  have h1 : a 1=0 := by norm_num [a,coeffsOf,grhWindowWitness,List.getD]
  have ha : ∑ j∈range (10+1), a j=1 := coeffsOf_sum_eq_one grhWindowWitness_length grhWindowWitness_sum
  have hR : RegionCap (78/100) (716345/1000000) m (polyEval 10 a) := by
    simpa only [a,m,funext (polyEval_eq_ratPoly grhWindowWitness_length)] using grhWindowWitness_region
  have h := grh_witness_density .window a ha h0 h1 (show compactDelta 10 a≤d from hCap)
    (by norm_num [m]) (by norm_num [d,m,seedCap]) hA hAdd hLi hPR hR (pair_bound_window hS)
  exact density_weaken .window 10 (by norm_num [d,m,seedCap]) h

end
end Erdos10.Explicit.Signed
