import E9.PeelData

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`, reduced to the core

`three_powers_of_core`: if every residue assignment on the 168 core primes is avoided by three
positive exponents (`CoreClaim`), then every assignment of residues to all odd primes `p ≤ 10000`
is avoided by `2^a + 2^b + 2^c`, `a, b, c ≥ 1`. The 281 peeling stages are checked in the kernel
(`stages_ok`); the core claim itself (the paper's exact conditional computation over the 42
doubling orbits modulo `1155`) is NOT formalized here.
-/

namespace Erdos10.E9.PeelMain

open Erdos10.E9.Peel Erdos10.E9.PeelData Erdos10.E9.Pock

set_option maxRecDepth 200000

theorem certs_ok : checkCerts certs [] = true := by decide +kernel

theorem P_prime : ∀ p ∈ P, p.Prime := fun p hp =>
  prime_of_checkCerts certs [] (by simp) certs_ok p (by simpa [P] using hp)

theorem stages_ok : checkStages L P core stages = true := by decide +kernel

theorem complete_ok : completeCheck 10000 P = true := by decide +kernel

theorem final_ok : (P.all fun p => (finalSet core stages).any fun pt => pt.1 == p) = true := by
  decide +kernel

/-- The core claim: every residue assignment on the core primes is avoided. -/
def CoreClaim : Prop := ∀ r : ℕ → ℕ, ∃ x, Good r core x

/-- **Theorem 9.9, modulo the core.** -/
theorem three_powers_of_core (hcore : CoreClaim) (r : ℕ → ℕ) :
    ∃ a b c : ℕ, 1 ≤ a ∧ 1 ≤ b ∧ 1 ≤ c ∧
      ∀ p, p.Prime → p ≠ 2 → p ≤ 10000 → (2 ^ a + 2 ^ b + 2 ^ c) % p ≠ r p % p := by
  obtain ⟨x, hx1, hx2, hx3, hx⟩ := of_checkStages r L P P_prime stages core stages_ok (hcore r)
  refine ⟨x.1, x.2.1, x.2.2, hx1, hx2, hx3, fun p hp h2 hB => ?_⟩
  have hpP := mem_of_completeCheck complete_ok p hp h2 hB
  have := List.all_eq_true.mp final_ok p hpP
  simp only [List.any_eq_true, beq_iff_eq] at this
  obtain ⟨pt, hpt, rfl⟩ := this
  exact hx pt hpt

end Erdos10.E9.PeelMain
