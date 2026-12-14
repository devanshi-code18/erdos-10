import E6.PRWindow
import E6.Delta10.Cap

/-! # Discharge the variance cap using the existing degree-ten certificate

No new native arithmetic is used. This module is separate from the
standard-axiom proof with an explicit cap in `E6.PRWindow`.
-/

namespace Erdos10.Explicit.Signed
open Filter Finset
open scoped Classical Topology

/-- The original Theorem 8.10 at 1.1017%, using the inherited degree-ten variance cap. -/
theorem x3_k10_density_grhLean_cert (hA : Aone≤a1cap) (hPR : PRCor1Printed)
    (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(11017/1000000+ε)*(X/2) :=
  x3_k10_density_grhLean hA hPR hS (Erdos10.Delta10.DeltaK10_le.trans (by norm_num))

end Erdos10.Explicit.Signed
