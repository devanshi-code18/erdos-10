import E6.SignedBound
import E6.SignedScale

/-! # Fixed-budget headline deductions on the dyadic window and prefix

These are named-input circle-method deductions. The all-modulus additive-twist
GRH estimates behind the major/minor-arc inputs are not assumed proven in Lean.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Uncond Erdos10.Variance
open scoped Classical

/-- On the actual window `(X,2X]`, the odd failure bound is 0.2800%. -/
theorem signed_k10_window (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (h10 : DeltaK 10≤delta10cap)
    (hcis : CircleInputs .window A₁) (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(7/2500+ε)*(X/2) :=
  signed_density_core .window A₁ hA₀ hA₁ h9 h10 eventually_bitLength_pos
    exceptional_scale hcis hLL (pair_bound_window hS)

/-- Over odd prefixes, the stronger 0.2295% bound uses Johnston–Trudgian Prop. 2.
It is not a transfer of that prefix pair estimate to a dyadic window. -/
theorem signed_k10_prefix (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (h10 : DeltaK 10≤delta10cap)
    (hcis : CircleInputs .prefix A₁) (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(459/200000+ε)*(X/2) :=
  signed_density_core .prefix A₁ hA₀ hA₁ h9 h10 eventually_bitLength_pos
    exceptional_scale hcis hLL (pair_bound_prefix hJT eventually_jumps_lt)

end Erdos10.Explicit.Signed
