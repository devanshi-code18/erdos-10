import E6.SignedMain
import E6.SignedPrimePNT
import E6.SignedModelTransfer

/-! # Signed density via an explicit prime-free major-arc model -/

namespace Erdos10.Explicit.Signed

open Filter Finset Erdos10.Variance Erdos10.Uncond
open scoped Classical Topology

/-- The numerical major model estimates. The integrands use exponentials of *integers*,
not primes. To discharge this record one evaluates finite Ramanujan sums and their limits. -/
structure ExplicitModelInputs (w : Layout) (A₁ : ℝ) : Prop where
  remote9 : ModelRemoteInput w 9
  remote10 : ModelRemoteInput w 10
  onePower : ModelSeedInput w A₁
  average : SingularAverageInput A₁

theorem circleInputs_of_model (w : Layout) (A₁ : ℝ) (ha : 0≤A₁)
    (hPNT : PrimeAdditiveEstimate .prefix) (hGeom : ArcMomentDecomposition)
    (hError : MajorErrorBound w) (hSup : MinorSupInput w)
    (hPrincipal : PrincipalRawInput w) (hNum : ExplicitModelInputs w A₁) : CircleInputs w A₁ where
  pnt := primeNumber_of_primeAdditive hPNT
  principal := hPrincipal
  remote9 := remote_major_of_model w 9 hGeom hError hNum.remote9
  remote10 := remote_major_of_model w 10 hGeom hError hNum.remote10
  seedMajor := seed_major_of_model w A₁ ha hGeom hError hNum.onePower
  singular := hNum.average
  minorSup := hSup

theorem signed_k10_window_of_model (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (h10 : DeltaK 10≤delta10cap)
    (hPNT : PrimeAdditiveEstimate .prefix) (hGeom : ArcMomentDecomposition)
    (hError : MajorErrorBound .window) (hSup : MinorSupInput .window)
    (hPrincipal : PrincipalRawInput .window) (hNum : ExplicitModelInputs .window A₁)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(7/2500+ε)*(X/2) :=
  signed_k10_window A₁ hA₀ hA₁ h9 h10
    (circleInputs_of_model .window A₁ hA₀ hPNT hGeom hError hSup hPrincipal hNum) hLL hS

theorem signed_k10_prefix_of_model (A₁ : ℝ) (hA₀ : 0≤A₁) (hA₁ : A₁≤a1cap)
    (h9 : DeltaK 9≤delta9cap) (h10 : DeltaK 10≤delta10cap)
    (hPNT : PrimeAdditiveEstimate .prefix) (hGeom : ArcMomentDecomposition)
    (hError : MajorErrorBound .prefix) (hSup : MinorSupInput .prefix)
    (hPrincipal : PrincipalRawInput .prefix) (hNum : ExplicitModelInputs .prefix A₁)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card:ℝ)≤(459/200000+ε)*(X/2) :=
  signed_k10_prefix A₁ hA₀ hA₁ h9 h10
    (circleInputs_of_model .prefix A₁ hA₀ hPNT hGeom hError hSup hPrincipal hNum) hLL hJT

end Erdos10.Explicit.Signed
