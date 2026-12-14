import E6.SignedCompactMajor
import E6.SignedCompactInputsAP

/-! # Mixed major moments on the unconditional prefix -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma signedUncondMajor (K : ℕ) (a : ℕ→ℝ) (ha : ∑ j∈range (K+1), a j=1)
    (ε₀ : ℝ) (he₀ : 0<ε₀) (he₁ : ε₀<1)
    (hdeg : ∀ j∈polySupport K a, 2≤j)
    (hMaj : ∀ j∈polySupport K a, MajorArcInput j ε₀)
    (hSum : Summable (compactLocal (fun z=>‖polyEval K a z‖^2))) {d : ℝ} (hd : compactDelta K a≤d) :
    PolyMajorInput K a (PP ε₀) LL uncondMajor d :=
  poly_major_from_compact K a (PP ε₀) LL uncondMajor .prefix centerLimit hd tendsto_LL_witness
    (Eventually.of_forall (fun _=>le_rfl)) (compactCenter_for_length LL tendsto_LL_witness)
    (uncond_compact_prime ε₀ he₀ he₁) (fun X=>⟨uncondMajor_measurable X, Set.inter_subset_left⟩)
    (fun r=>compact_core_uncond r ((r:ℝ)+1) (by positivity))
    (fun j hj=>major_pure_of_uncond j ε₀ (hMaj j hj))
    (fun j hj=>tendsto_pure_compactTotal j (by have := hdeg j hj; omega))
    (tendsto_poly_compactTotal K a ha hSum)

end
end Erdos10.Explicit.Signed
