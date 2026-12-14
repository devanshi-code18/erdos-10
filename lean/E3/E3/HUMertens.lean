import E3.HUMain
import ErdosE0.MertensProof

/-!
# Theorem 10.20 (3b), upper half, with Mertens discharged

`MertensUpper` follows from `Erdos10.mertensReciprocal_proof` (ErdosE0/MertensProof.lean, proved
from Mathlib: `|∑_{p ≤ x} 1/p − log log x| ≤ C` for `x ≥ 2`), so `Mertens2` is no longer needed.
-/

namespace E3

namespace HU

open Finset

/-- The upper half of Mertens' estimate, from `Erdos10.mertensReciprocal_proof`. -/
theorem mertensUpper_proof : MertensUpper := by
  obtain ⟨C, hC, hbound⟩ := Erdos10.mertensReciprocal_proof
  refine ⟨C, hC, fun x S hx hS => ?_⟩
  have h := hbound x (by linarith)
  have hsub : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      rw [Nat.primesLE, Nat.mem_primesBelow]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hS p hp).2), (hS p hp).1⟩
    · intro _ _ _; positivity
  have := (abs_le.1 h).2
  linarith

/-- **Theorem 10.20 (3b), upper half, Mertens discharged.** -/
theorem oneStepUpper_of_inputs_noMertens (hB : BourgainArbitrary) (hA : AtomLemma)
    (K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀) (hFH : FibreHit) (hTW : TouchWeight)
    (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepUpper K :=
  oneStepUpper_core hB hA mertensUpper_proof K_univ C₀ h5 hFH hTW hNPE

/-- **Theorem 10.20 (3b), upper half, Mertens and `FibreHit` discharged** (`FibreHit` by
`E3.fibreHit` from `BGKPrime`). -/
theorem oneStepUpper_of_inputs_noMertens_BGK (hB : BourgainArbitrary) (hBGK : BGKPrime)
    (hA : AtomLemma) (K_univ : ℕ) (C₀ : ℝ) (h5 : Bound5 K_univ C₀) (hTW : TouchWeight)
    (hNPE : NewPrimeExclusion) :
    ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → OneStepUpper K :=
  oneStepUpper_core hB hA mertensUpper_proof K_univ C₀ h5 (fibreHit hBGK) hTW hNPE

end HU

end E3
