import E6.SignedWitnessDensity
import E6.SignedWitnessGram

/-! # Plug the checked Gram rows into the exact signed density deductions -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical

/-- The pure variance caps needed only at degrees with nonzero coefficients. -/
def WitnessMomentCaps (a : ℕ→ℝ) : Prop := ∀ j∈range 11, a j≠0 → DeltaK j ≤ momentCap j

lemma compactLocal_eq_localTerm (K : ℕ) (a : ℕ→ℝ) (e : ℕ) :
    compactLocal (fun z=>‖polyEval K a z‖^2) e=localTerm K a e := rfl

lemma compactDelta_eq_DeltaPoly (K : ℕ) (a : ℕ→ℝ) : compactDelta K a=DeltaPoly K a := rfl

/-- At most 0.1656% odd failures over prefixes with the additive estimate. -/
theorem signed_k10_grh_prefix_01656 (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessMomentCaps aGP)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1656/1000000+ε)*(X/2) := by
  apply signed_k10_grh_prefix_01656_of_delta hA _ hAdd hLi hPR hJT
  rw [compactDelta_eq_DeltaPoly]
  simpa [aGP,Rat.cast_div,Rat.cast_pow] using deltaPoly_grhPrefix10 hCap

/-- At most 0.1954% odd failures in a dyadic window with the additive estimate. -/
theorem signed_k10_grh_window_01954 (hA : 2*(1+DeltaK 1)≤a1cap) (hCap : WitnessMomentCaps aGW)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hLi : LiLiuProp52) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(1954/1000000+ε)*(X/2) := by
  apply signed_k10_grh_window_01954_of_delta hA _ hAdd hLi hPR hS
  rw [compactDelta_eq_DeltaPoly]
  simpa [aGW,Rat.cast_div,Rat.cast_pow] using deltaPoly_grhWindow10 hCap

end Erdos10.Explicit.Signed
