import E6.SignedWitnessGramDensity
import E6.SignedWitnessDensityAP

/-! # The unconditional witness with its exact Gram row -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

/-- At most 0.9032% odd failures over prefixes in the unconditional circle-method column. -/
theorem signed_k10_uncond_09032 (ε₀ : ℝ) (he₀ : 0<ε₀) (he₁ : ε₀<1)
    (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessMomentCaps aU)
    (hMaj : ∀ j∈polySupport 10 aU, MajorArcInput j ε₀) (hSeed : MajorArcSeedInput ε₀)
    (hJT : JohnstonTrudgianProp2) (hSup : MinorArcInput ε₀) (hLi : LiLiuProp52) (hPR : LargeValuesInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(9032/1000000+ε)*(X/2) := by
  apply signed_k10_uncond_09032_of_delta ε₀ he₀ he₁ hA _ hMaj hSeed hJT hSup hLi hPR
  rw [compactDelta_eq_DeltaPoly]
  simpa [aU,Rat.cast_div,Rat.cast_pow] using deltaPoly_uncond10 hCap

end
end Erdos10.Explicit.Signed
