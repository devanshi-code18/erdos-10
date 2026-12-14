import E6.SignedBridgeWiring
import E6.SignedMinorSup

/-! # Signed density with the all-modulus additive GRH input discharged -/

namespace Erdos10.Explicit.SignedGRH
open Filter Finset Erdos10.Explicit Erdos10.Explicit.Signed Erdos10.Uncond
open scoped Topology Classical

theorem minorSup_grhLean (w : Layout) : MinorSupInput w :=
  minorSup_of_primeAdditive w (primeAdditive_grhLean w)

theorem circleInputs_grhLean (w : Layout) : CircleInputs w Aone :=
  circleInputs_of_minor w (minorSup_grhLean w)

/-- The window density deduction with the two variance caps explicit. -/
theorem signed_k10_window (hA : Aone ≤ a1cap)
    (h9 : Erdos10.Variance.DeltaK 9 ≤ delta9cap) (h10 : Erdos10.Variance.DeltaK 10 ≤ delta10cap)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (7/2500+ε)*(X/2) :=
  signed_k10_window_of_minor hA h9 h10 hLL hS (minorSup_grhLean .window)

/-- The odd-prefix density deduction with the two variance caps explicit. -/
theorem signed_k10_prefix (hA : Aone ≤ a1cap)
    (h9 : Erdos10.Variance.DeltaK 9 ≤ delta9cap) (h10 : Erdos10.Variance.DeltaK 10 ≤ delta10cap)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (459/200000+ε)*(X/2) :=
  signed_k10_prefix_of_minor hA h9 h10 hLL hJT (minorSup_grhLean .prefix)

/-- At most 0.2800% asymptotic failures among odd targets in `(X,2X]`.
The Selberg estimate here is an actual window estimate, not a prefix subtraction. -/
theorem signed_k10_window_cert (hA : Aone ≤ a1cap)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (7/2500+ε)*(X/2) :=
  signed_k10_window_of_minor hA signed_delta9 signed_delta10 hLL hS (minorSup_grhLean .window)

/-- At most 0.2295% asymptotic failures among odd targets in the prefix. -/
theorem signed_k10_prefix_cert (hA : Aone ≤ a1cap)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (459/200000+ε)*(X/2) :=
  signed_k10_prefix_of_minor hA signed_delta9 signed_delta10 hLL hJT (minorSup_grhLean .prefix)

end Erdos10.Explicit.SignedGRH
