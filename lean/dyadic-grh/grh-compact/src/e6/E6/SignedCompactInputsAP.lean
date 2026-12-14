import E6.SignedCompactInputs
import E6.SignedFixedCoreAP

/-! # Compact cores from the ordinary prime number theorem in progressions -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma uncond_compact_prime (ε₀ : ℝ) (he₀ : 0<ε₀) (he₁ : ε₀<1) :
    CompactPrimeInput (PP ε₀) .prefix := by
  intro Q T hT η hη
  apply (eventually_all_finset (centersAt Q)).2
  intro u hu
  obtain ⟨hq,hqQ,hb,hcop⟩ := mem_centersAt.mp hu
  exact primeSpectrum_PP_fixedCore he₀ he₁ hq hb hcop hT η hη

lemma pnt_from_AP : PrimeNumberInput := by
  have hθ := primeAPTheta_div_tendsto (q := 2) (a := 1) (by decide) (by decide) (by decide)
  have htheta (X : ℝ) : thetaOdd X=primeAPTheta 2 1 (⌊X⌋₊+1) := by
    rw [primeAPTheta_eq_sum,thetaOdd,oddPrimePrefix,allPrimes]
    simp only [Finset.filter_filter,Nat.odd_iff]
  let N (X : ℝ) := ⌊X⌋₊+1
  have hN : Tendsto N atTop atTop := tendsto_atTop_mono' _ (Eventually.of_forall (fun X=>Nat.le_succ _)) tendsto_nat_floor_atTop
  have hNum : Tendsto (fun X : ℝ => (N X:ℝ)/X) atTop (nhds 1) := by
    have hI : Tendsto (fun X : ℝ => 1+1/X) atTop (nhds 1) := by
      simpa [one_div] using (tendsto_const_nhds (x := (1:ℝ))).add tendsto_inv_atTop_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
      have h := Nat.lt_floor_add_one X
      apply (le_div_iff₀ (by linarith)).2
      dsimp [N]
      push_cast
      linarith
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
      have hx : 0<X := by linarith
      apply (div_le_iff₀ hx).2
      have h := Nat.floor_le (show 0≤X by linarith)
      dsimp [N]
      push_cast
      rw [add_mul,one_mul,div_mul_cancel₀ _ hx.ne']
      linarith
  norm_num at hθ
  have ht := (hθ.comp hN).mul hNum
  have ht' : Tendsto (fun X : ℝ => thetaOdd X/X) atTop (nhds 1) := by
    simp only [one_mul] at ht
    apply ht.congr' _
    filter_upwards [eventually_ge_atTop (1:ℝ)] with X hX
    have hn : (N X:ℝ)≠0 := by dsimp [N]; positivity
    change primeAPTheta 2 1 (N X)/(N X:ℝ)*((N X:ℝ)/X)=thetaOdd X/X
    rw [htheta]
    change primeAPTheta 2 1 (N X)/(N X:ℝ)*((N X:ℝ)/X)=primeAPTheta 2 1 (N X)/X
    field_simp [hn]
  intro ε he
  filter_upwards [Metric.tendsto_nhds.1 ht' ε he,eventually_ge_atTop (1:ℝ)] with X h hX
  have hx : 0<X := by linarith
  rw [Real.dist_eq,show thetaOdd X/X-1=(thetaOdd X-X)/X by field_simp [hx.ne'],abs_div,abs_of_pos hx] at h
  exact (div_lt_iff₀ hx).mp h |>.le

end
end Erdos10.Explicit.Signed
