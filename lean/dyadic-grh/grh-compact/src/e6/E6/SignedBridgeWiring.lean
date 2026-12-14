import E6.SignedTailAdapter
import E6.SignedAdditiveAssembly
import DyadicGRH.TwistMain
import E6.SignedPrimeWindow
import E6.SignedRamanujanTail

/-! # Signed density after discharge of the all-modulus additive estimate -/

namespace Erdos10.Explicit.SignedGRH
open Filter Finset Erdos10.Explicit Erdos10.Explicit.Signed Erdos10.Uncond
open scoped Topology Classical

theorem primeAdditive_grhLean (w : Layout) : PrimeAdditiveEstimate w :=
  primeAdditiveEstimate_of_grh w DyadicGRH.signedAdditiveGRH_grhLean

theorem ramanujan_outer : UniformRamanujanTail cutoff :=
  uniformRamanujanTail_of_approximation singularSeries_partial cutoff cutoffAt_outer

theorem ramanujan_inner : UniformRamanujanTail innerCutoff :=
  uniformRamanujanTail_of_approximation singularSeries_partial innerCutoff cutoffAt_inner

lemma circleInputs_of_minor (w : Layout) (hM : MinorSupInput w) : CircleInputs w Aone :=
  circleInputs_of_additive w (primeAdditive_grhLean .prefix) (primeAdditive_grhLean w) hM
    ramanujan_outer ramanujan_inner

/-- Kernel-only variant: the two numerical variance caps are inputs, not native checks. -/
theorem signed_k10_window_of_minor (hA : Aone ≤ a1cap)
    (h9 : Erdos10.Variance.DeltaK 9 ≤ delta9cap) (h10 : Erdos10.Variance.DeltaK 10 ≤ delta10cap)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) (hM : MinorSupInput .window) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (7/2500+ε)*(X/2) :=
  Erdos10.Explicit.Signed.signed_k10_window Aone Aone_nonneg hA h9 h10
    (circleInputs_of_minor .window hM) hLL hS

theorem signed_k10_prefix_of_minor (hA : Aone ≤ a1cap)
    (h9 : Erdos10.Variance.DeltaK 9 ≤ delta9cap) (h10 : Erdos10.Variance.DeltaK 10 ≤ delta10cap)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) (hM : MinorSupInput .prefix) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (459/200000+ε)*(X/2) :=
  Erdos10.Explicit.Signed.signed_k10_prefix Aone Aone_nonneg hA h9 h10
    (circleInputs_of_minor .prefix hM) hLL hJT

/-- All distribution inputs except the minor supremum have been discharged. -/
theorem signed_k10_window_cert_of_minor (hA : Aone ≤ a1cap)
    (hLL : LiLiuProp52) (hS : SelbergWindowInput) (hM : MinorSupInput .window) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (7/2500+ε)*(X/2) :=
  signed_k10_window_additive hA (primeAdditive_grhLean .prefix) (primeAdditive_grhLean .window)
    hM ramanujan_outer ramanujan_inner hLL hS

theorem signed_k10_prefix_cert_of_minor (hA : Aone ≤ a1cap)
    (hLL : LiLiuProp52) (hJT : JohnstonTrudgianProp2) (hM : MinorSupInput .prefix) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (459/200000+ε)*(X/2) :=
  signed_k10_prefix_additive hA (primeAdditive_grhLean .prefix) hM ramanujan_outer ramanujan_inner hLL hJT

end Erdos10.Explicit.SignedGRH
