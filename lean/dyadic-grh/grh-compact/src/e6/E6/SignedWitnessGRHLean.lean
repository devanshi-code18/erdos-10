import E6.SignedWitnessCertified
import DyadicGRH.TwistMain

/-! # The stronger prefix and window witnesses with the additive GRH estimate discharged -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical

theorem signed_k10_grh_prefix_01656_cert (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessLowCaps)
    (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1656/1000000+ε)*(X/2) :=
  signed_k10_grh_prefix_01656 hA (witnessCaps_grhPrefix hCap)
    DyadicGRH.signedAdditiveGRH_grhLean hLi hPR hJT

theorem signed_k10_grh_window_01954_cert (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessLowCaps)
    (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1954/1000000+ε)*(X/2) :=
  signed_k10_grh_window_01954 hA (witnessCaps_grhWindow hCap)
    DyadicGRH.signedAdditiveGRH_grhLean hLi hPR hS

end Erdos10.Explicit.Signed
