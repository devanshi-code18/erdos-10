import E6.PRWindowCertified

open Filter Finset Erdos10.Explicit Erdos10.Explicit.Signed Erdos10.Variance
open scoped Classical Topology

#check pintzRuzsaInput_k10_of_additive
#check pintzRuzsaInput_k10_grhLean
#check x3_k10_density_grhLean
#check x3_k10_density_grhLean_cert

example {Δ : ℝ} (hΔ : DeltaK 10 ≤ Δ) (hA : Aone ≤ a1cap) (hPR : PRCor1Printed)
    (hS : SelbergWindowInput) : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (∑ n ∈ targets X, Rsum (tupleShifts 10 X) n ^ 2) ≤
      (2 * (1 + Δ) + 814 / 100 * rhoPR ^ (2 * 10 - 2) + ε) * X * ((tupleShifts 10 X).length : ℝ) ^ 2 :=
  pintzRuzsaInput_k10_grhLean hΔ hA hPR hS

example (h10 : DeltaK 10 ≤ 10979 / 10000000) (hA : Aone ≤ a1cap) (hPR : PRCor1Printed)
    (hS : SelbergWindowInput) : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
    (((targets X).filter (fun n => ¬ IsRep 10 n)).card : ℝ) ≤ (11017 / 1000000 + ε) * (X / 2) :=
  x3_k10_density_grhLean hA hPR hS h10

#print axioms Erdos10.Explicit.Signed.prWindow_pntInput
#print axioms Erdos10.Explicit.Signed.prWindow_power_error
#print axioms Erdos10.Explicit.Signed.prWindow_short_energy
#print axioms Erdos10.Explicit.Signed.prWindow_length_transfer
#print axioms Erdos10.Explicit.Signed.pintzRuzsaInput_k10_of_additive
#print axioms Erdos10.Explicit.Signed.pintzRuzsaInput_k10_grhLean
#print axioms Erdos10.Explicit.Signed.x3_k10_density_grhLean
#print axioms Erdos10.Explicit.Signed.x3_k10_density_grhLean_cert
#print axioms Erdos10.Delta10.DeltaK10_le
