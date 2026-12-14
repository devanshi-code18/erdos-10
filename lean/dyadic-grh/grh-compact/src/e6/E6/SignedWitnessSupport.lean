import E6.SignedPolyExhaustion

/-! # Exact supported degrees of the checked budget-ten coefficient lists -/

namespace Erdos10.Explicit.Signed
open Finset
open scoped Classical
noncomputable section

lemma uncondWitness_support : polySupport 10 (coeffsOf uncondWitness) = ({2,3,4,7,9,10}:Finset ℕ) := by
  ext j
  by_cases h : j<11
  · interval_cases j <;> norm_num [polySupport,coeffsOf,uncondWitness,List.getD]
  · simp [polySupport,show (10:ℕ)+1=11 by decide,h]
    omega

lemma grhPrefixWitness_support : polySupport 10 (coeffsOf grhPrefixWitness) = ({2,4,7,9,10}:Finset ℕ) := by
  ext j
  by_cases h : j<11
  · interval_cases j <;> norm_num [polySupport,coeffsOf,grhPrefixWitness,List.getD]
  · simp [polySupport,show (10:ℕ)+1=11 by decide,h]
    omega

lemma grhWindowWitness_support : polySupport 10 (coeffsOf grhWindowWitness) = ({2,4,7,9,10}:Finset ℕ) := by
  ext j
  by_cases h : j<11
  · interval_cases j <;> norm_num [polySupport,coeffsOf,grhWindowWitness,List.getD]
  · simp [polySupport,show (10:ℕ)+1=11 by decide,h]
    omega

end
end Erdos10.Explicit.Signed
