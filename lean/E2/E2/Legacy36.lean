import Mathlib
import Applications

/-!
# Paper v22, Proposition 3.6 `prop:equiv-ap` without the Dirichlet premise

The Lean 4.10 module `Applications.lean` proves `Erdos10.progressions_of_local_avoidance`
with Dirichlet's theorem as a premise (`DirichletStatement`, stated with the module's own
elementary `IsPrime`). Under the pin, Dirichlet's theorem is Mathlib's
`Nat.forall_exists_prime_gt_and_eq_mod`; `dirichlet_statement` discharges the premise and
`progressions` is Proposition 3.6 with `AvoidsOddDivisors k` as its only hypothesis.
-/
namespace Erdos10.E2.Legacy

/-- The module's elementary primality agrees with Mathlib's. -/
theorem isPrime_iff (p : ℕ) : Erdos10.IsPrime p ↔ Nat.Prime p := by
  rw [Nat.prime_def]
  rfl

/-- Dirichlet's theorem in the form used by `Applications.lean`, proved from Mathlib. -/
theorem dirichlet_statement : Erdos10.DirichletStatement := by
  intro m a hm hcop lower
  have : NeZero m := ⟨hm.ne'⟩
  have hunit : IsUnit (a : ZMod m) := (ZMod.isUnit_iff_coprime a m).mpr hcop
  obtain ⟨p, hp, hprime, hmod⟩ := Nat.forall_exists_prime_gt_and_eq_mod hunit lower
  refine ⟨p, (isPrime_iff p).mpr hprime, le_of_lt hp, ?_⟩
  exact (ZMod.natCast_eq_natCast_iff' p a m).mp hmod

/-- **Proposition 3.6 (progressions), unconditional form of the premise.** If every odd
modulus can be avoided by `k` powers of two (`AvoidsOddDivisors k`), then every residue class
`r mod m` contains arbitrarily large `n` with `n = p + Σ (at most k+1 powers of two)`
(`PrimeRepresents (k+1) n`). -/
theorem progressions {k : ℕ} (havoid : Erdos10.AvoidsOddDivisors k) {m : ℕ} (hm : 0 < m)
    (r lower : ℕ) :
    ∃ n : ℕ, lower ≤ n ∧ n % m = r % m ∧ Erdos10.PrimeRepresents (k + 1) n :=
  Erdos10.progressions_of_local_avoidance havoid dirichlet_statement hm r lower

end Erdos10.E2.Legacy
