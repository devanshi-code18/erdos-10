import E6.SignedMain
import E6.Delta10.Cap
import E6.Delta10.K9.Cap

/-! # Headlines using the certified nine- and ten-power variance caps

These wrappers add no native arithmetic; they inherit the native-decision dependencies
of the existing variance computations. The cap-parametric headline deductions avoid
those dependencies.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter Erdos10.Uncond Erdos10.Variance
open scoped Classical

lemma signed_delta9 : DeltaK 9 ≤ delta9cap := Erdos10.Delta10.deltaCap9

lemma signed_delta10 : DeltaK 10 ≤ delta10cap := Erdos10.Delta10.deltaCap10

theorem signed_k10_window_delta10 (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (hcis : CircleInputs .window A₁)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(7/2500+ε)*(X/2) :=
  signed_k10_window A₁ hA₀ hA₁ h9 signed_delta10 hcis hLL hS

theorem signed_k10_prefix_delta10 (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (hcis : CircleInputs .prefix A₁)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(459/200000+ε)*(X/2) :=
  signed_k10_prefix A₁ hA₀ hA₁ h9 signed_delta10 hcis hLL hJT

/-- Budget ten on `(X,2X]`: 0.2800% odd failures with both variance caps supplied. -/
theorem signed_k10_window_cert (A₁ : ℝ) (hA₀ : 0 ≤ A₁) (hA₁ : A₁ ≤ a1cap)
    (hcis : CircleInputs .window A₁) (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (7 / 2500 + ε) * (X / 2) :=
  signed_k10_window_delta10 A₁ hA₀ hA₁ signed_delta9 hcis hLL hS

/-- Budget ten over odd prefixes: 0.2295% failures with both variance caps supplied. -/
theorem signed_k10_prefix_cert (A₁ : ℝ) (hA₀ : 0 ≤ A₁) (hA₁ : A₁ ≤ a1cap)
    (hcis : CircleInputs .prefix A₁) (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (459 / 200000 + ε) * (X / 2) :=
  signed_k10_prefix_delta10 A₁ hA₀ hA₁ signed_delta9 hcis hLL hJT

end Erdos10.Explicit.Signed
