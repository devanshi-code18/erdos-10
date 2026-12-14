import E6.FixedExplicitGRH
import E6.Delta10.Cap

/-! # The same density bounds using the existing degree-ten variance certificate -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance
open scoped Classical Topology

private lemma fixed_delta_ten_cert : DeltaK 10≤10979/10000000 :=
  Erdos10.Delta10.DeltaK10_le.trans (by norm_num)

/-- Theorem 8.8 with the degree-ten variance cap certified. The only native
axioms are those inherited from the existing certificate. -/
theorem thm_fixed_explicit_grhLean_cert (k : ℕ) (hk : 10≤k)
    (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((targets X).filter fun n=>¬IsRep k n).card:ℝ)≤(Bk C10up (vk k)+ε)*(X/2) :=
  thm_fixed_explicit_grhLean k hk hA hPR hS fixed_delta_ten_cert

/-- Corollary 8.9 with the degree-ten variance cap certified. -/
theorem cor_fixed_classes_grhLean_cert (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput)
    (M : ℕ) (hM : 1≤M) (hM480 : M≤480) (r : ℕ) :
    ∃ c>0, ∀ᶠ Y : ℝ in atTop,
      c*Y≤(((Icc 1 ⌊Y⌋₊).filter fun n=>n ≡ r [MOD M] ∧ IsRep 31 n).card:ℝ) :=
  cor_fixed_classes_grhLean hA hPR hS fixed_delta_ten_cert M hM hM480 r

end Erdos10.Explicit.Signed
