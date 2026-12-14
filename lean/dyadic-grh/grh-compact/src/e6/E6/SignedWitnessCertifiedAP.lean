import E6.SignedWitnessCertified
import E6.SignedWitnessGramDensityAP
import E6.SignedPRTransferCor2

/-! # The unconditional witness with all three existing variance certificates -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

theorem signed_k10_uncond_09032_cert (ε₀ : ℝ) (he₀ : 0<ε₀) (he₁ : ε₀<1)
    (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessLowCaps) (h3 : DeltaK 3 ≤ momentCap 3)
    (hMaj : ∀ j∈({2,3,4,7,9,10}:Finset ℕ), MajorArcInput j ε₀) (hSeed : MajorArcSeedInput ε₀)
    (hJT : JohnstonTrudgianProp2) (hSup : MinorArcInput ε₀) (hLi : LiLiuProp52) (hPR : PRCor2Printed) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(9032/1000000+ε)*(X/2) :=
  signed_k10_uncond_09032 ε₀ he₀ he₁ hA (witnessCaps_uncond hCap h3)
    (fun j hj => hMaj j (by simpa only [aU,uncondWitness_support] using hj)) hSeed hJT hSup hLi
    (largeValuesInput_of_printedCor2 hPR)

end
end Erdos10.Explicit.Signed
