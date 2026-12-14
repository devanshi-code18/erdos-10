import E6.PRWindowDeduction
import E6.PRWindowLengthTransfer
import E6.PRWindowShortMoment
import DyadicGRH.TwistMain

/-! # Removing the named Pintz–Ruzsa window input at budget ten -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance
open scoped Classical Topology
noncomputable section

/-- The exact odd-window second moment, with the original ordered shifts and
von Mangoldt coefficients. The printed large-values estimate is Corollary 1 of
Pintz–Ruzsa I; no window version of their prefix Lemma 13 is assumed. -/
theorem pintzRuzsaInput_k10_of_additive {Δ : ℝ} (hΔ : DeltaK 10≤Δ)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hA : Aone≤a1cap)
    (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    PintzRuzsaInput 10 Δ (tupleShifts 10) := by
  apply pintzRuzsaInput_of_primeMoment (by decide : 0<10) (DeltaK_nonneg 10) hΔ
  exact prWindow_length_transfer (prWindowCoeff_nonneg 10 (DeltaK_nonneg 10)) hAdd hS
    (prWindow_short_energy (by decide : 2≤10) hA hAdd hPR hS)

/-- The same moment, with the additive estimate discharged on the public pin. -/
theorem pintzRuzsaInput_k10_grhLean {Δ : ℝ} (hΔ : DeltaK 10≤Δ)
    (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    PintzRuzsaInput 10 Δ (tupleShifts 10) :=
  pintzRuzsaInput_k10_of_additive hΔ DyadicGRH.signedAdditiveGRH_grhLean hA hPR hS

/-- The original Theorem 8.10: the same 1.1017% bound on odd targets in `(X,2X]`.
The variance cap in this version remains an explicit input. -/
theorem x3_k10_density_grhLean (hA : Aone≤a1cap) (hPR : PRCor1Printed)
    (hS : SelbergWindowInput) (h10 : DeltaK 10≤10979/10000000) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter (fun n=>¬IsRep 10 n)).card:ℝ)≤(11017/1000000+ε)*(X/2) :=
  x3_k10_density_of_exact_window DyadicGRH.signedAdditiveGRH_grhLean h10
    (pintzRuzsaInput_k10_grhLean le_rfl hA hPR hS)

end
end Erdos10.Explicit.Signed
