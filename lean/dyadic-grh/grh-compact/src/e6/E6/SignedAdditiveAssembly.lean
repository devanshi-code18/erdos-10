import E6.SignedModelAssembly
import E6.SignedFreezeAssembly
import E6.SignedMajorError
import E6.SignedCertified

/-! # Assembly from the additive estimate and the uniform Ramanujan approximation -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical

noncomputable section

def Aone : ℝ := 2*(1+DeltaK 1)

lemma Aone_nonneg : 0≤Aone := by unfold Aone; linarith [DeltaK_nonneg 1]

/-- All prime-distribution inputs except the minor pointwise estimate are obtained from
one prefix and one window instance of the same additive estimate. The remaining arithmetic
input at this layer is a uniform approximation to a prime-free singular series. -/
theorem circleInputs_of_additive (w : Layout) (hP : PrimeAdditiveEstimate .prefix)
    (hW : PrimeAdditiveEstimate w) (hM : MinorSupInput w)
    (hR : UniformRamanujanTail cutoff) (hJ : UniformRamanujanTail innerCutoff) : CircleInputs w Aone := by
  have h := majorError_of_primeAdditive w hW
  apply circleInputs_of_model w Aone Aone_nonneg hP arcMomentDecomposition_checked h hM
    (principal_of_modelError w h)
  exact ⟨modelRemote_of_uniformTail w 9 (by norm_num) hR,
    modelRemote_of_uniformTail w 10 (by norm_num) hR,modelSeed_of_uniformTail w hJ,
    singularAverageInput_deltaOne⟩

theorem signed_k10_window_additive (hA : Aone≤a1cap)
    (hP : PrimeAdditiveEstimate .prefix) (hW : PrimeAdditiveEstimate .window)
    (hM : MinorSupInput .window) (hR : UniformRamanujanTail cutoff) (hJ : UniformRamanujanTail innerCutoff)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card:ℝ) ≤ (7/2500+ε)*(X/2) :=
  signed_k10_window_cert Aone Aone_nonneg hA
    (circleInputs_of_additive .window hP hW hM hR hJ) hLL hS

theorem signed_k10_prefix_additive (hA : Aone≤a1cap)
    (hP : PrimeAdditiveEstimate .prefix) (hM : MinorSupInput .prefix)
    (hR : UniformRamanujanTail cutoff) (hJ : UniformRamanujanTail innerCutoff)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card:ℝ) ≤ (459/200000+ε)*(X/2) :=
  signed_k10_prefix_cert Aone Aone_nonneg hA
    (circleInputs_of_additive .prefix hP hP hM hR hJ) hLL hJT

end
end Erdos10.Explicit.Signed
