import E6.SignedWitnessDensity
import E6.SignedCompactMajorAP
import E6.SignedUncondSieve

/-! # The unconditional budget-ten deduction from its local cap -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

private lemma uncond0 : coeffsOf uncondWitness 0=0 := by norm_num [coeffsOf,uncondWitness,List.getD]
private lemma uncond1 : coeffsOf uncondWitness 1=0 := by norm_num [coeffsOf,uncondWitness,List.getD]

/-- Fixed-budget unconditional deduction from an interval-appropriate pure major
bound, the one-power seed input and the exact polynomial variance bound. -/
theorem signed_k10_uncond_09032_of_delta (ε₀ : ℝ) (he₀ : 0<ε₀) (he₁ : ε₀<1)
    (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : compactDelta 10 (coeffsOf uncondWitness)≤10672513246/10^13)
    (hMaj : ∀ j∈polySupport 10 (coeffsOf uncondWitness), MajorArcInput j ε₀) (hSeed : MajorArcSeedInput ε₀)
    (hJT : JohnstonTrudgianProp2) (hSup : MinorArcInput ε₀) (hLi : LiLiuProp52) (hPR : LargeValuesInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(9032/1000000+ε)*(X/2) := by
  let d : ℝ := 10672513246/10^13
  let m : ℝ := 24758401270/10^13
  let c : ℝ := 325/100
  let a := coeffsOf uncondWitness
  have ha : ∑ j∈range (10+1), a j=1 := coeffsOf_sum_eq_one uncondWitness_length uncondWitness_sum
  have hFirst : ShiftFirstInput 10 a .prefix (PP ε₀) LL := by
    intro j hj _
    exact tendsto_uncond_prefix_first j (by have := mem_range.mp hj; omega) ε₀ he₀ he₁ pnt_from_AP
  have hMajor := signedUncondMajor 10 a ha ε₀ he₀ he₁ (support_degrees_from_zero_one 10 a uncond0 uncond1)
    hMaj (summable_poly_compact 10 a uncond0) hCap
  have hSeed' := uncond_seed_of_prior ε₀ (2*(1+DeltaK 1)) (by unfold a1cap at hA; linarith) hSeed
    (uncond_pair_of_JT ε₀ he₁ hJT) full_singular_average (PP_diagonal_of_pnt ε₀ he₁ pnt_from_AP)
  obtain ⟨B,hE⟩ := uncond_exceptional_witness ε₀ hSup hLi hPR
  have h := signed_poly_density 10 a .prefix (PP ε₀) LL uncondMajor (combinedBad LL (8413/10000) (789401/1000000))
    d c m B (by norm_num [m]) (by norm_num [d,c,m]) ha (eventually_PP_odd_prime ε₀ he₁) hFirst hMajor hSeed' hE
  exact density_weaken .prefix 10 (by norm_num [d,c,m]) h

end
end Erdos10.Explicit.Signed
