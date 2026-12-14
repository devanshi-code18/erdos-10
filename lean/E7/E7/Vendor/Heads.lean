import Mathlib

/-!
# Paper v22, Corollary 10.7 `cor:barriers-heads`, the case `Λ = 16`

Head primes for `Λ = 16`: the primes `q` with `ord_q(2) ∣ 16`, i.e. the prime factors
`3, 5, 17, 257` of `2^16 − 1` (`head_primes_16`). For every choice of residues `r q` at the head
primes, at least `1680` of the `16³ = 4096` ordered triples `t ∈ (ℤ/16)³` have
`2^{t₁} + 2^{t₂} + 2^{t₃}` avoiding all of them, and `1680` is attained (`heads_16`), so
`u_16 = 1680/4096 = 0.41016`. (`2^t mod q` depends only on `t mod 16` since `ord_q(2) ∣ 16`.)

`heads_16_min` is checked by `native_decide` over the `3·5·17·257 = 65535` residue classes and
`4096` triples (about `2.7·10⁸` elementary checks; documented in THEOREMS.md). The other values of
`Λ` and the "consequently" clause (tail threshold) are not formalized here.
-/
namespace Erdos10.E2.Heads

/-- Number of ordered triples in `(ℤ/16)³` avoiding the residues `a, b, c, d` modulo
`3, 5, 17, 257`. -/
def surv16 (a b c d : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
    let s := 2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val
    s % 3 ≠ a ∧ s % 5 ≠ b ∧ s % 17 ≠ c ∧ s % 257 ≠ d).card

theorem heads_16_min : ∀ a < 3, ∀ b < 5, ∀ c < 17, ∀ d < 257, 1680 ≤ surv16 a b c d := by
  native_decide

theorem heads_16_attained : surv16 1 1 1 1 = 1680 := by decide +kernel

/-- **Corollary 10.7, `Λ = 16`.** For every choice of residues `r q` at the head primes
`3, 5, 17, 257`, at least `1680` ordered triples survive, and `1680` is attained. -/
theorem heads_16 :
    (∀ r : ℕ → ℕ, 1680 ≤ ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 1680 := by
  have key : ∀ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q) =
      ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
        let s := 2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val
        s % 3 ≠ r 3 % 3 ∧ s % 5 ≠ r 5 % 5 ∧ s % 17 ≠ r 17 % 17 ∧ s % 257 ≠ r 257 % 257) := by
    intro r
    apply Finset.filter_congr
    intro t _
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  refine ⟨fun r => ?_, ⟨fun _ => 1, ?_⟩⟩
  · rw [key r]
    exact heads_16_min _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) _
      (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))
  · rw [key]
    exact heads_16_attained

/-- The head primes for `Λ = 16`: `ord_q(2) ∣ 16` iff `q ∈ {3, 5, 17, 257}`. -/
theorem head_primes_16 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 16 ↔ q = 3 ∨ q = 5 ∨ q = 17 ∨ q = 257 := by
  have h1 : orderOf (2 : ZMod q) ∣ 16 ↔ q ∣ 2 ^ 16 - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one]
    have : ((2 : ZMod q) ^ 16 = 1) ↔ (((2 ^ 16 : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q)) := by
      push_cast; norm_num
    rw [this, ZMod.natCast_eq_natCast_iff]
    constructor
    · intro h; exact (Nat.modEq_iff_dvd' (by norm_num)).mp h.symm
    · intro h; exact ((Nat.modEq_iff_dvd' (by norm_num)).mpr h).symm
  rw [h1, show 2 ^ 16 - 1 = 3 * (5 * (17 * 257)) by norm_num]
  have p3 : Nat.Prime 3 := by norm_num
  have p5 : Nat.Prime 5 := by norm_num
  have p17 : Nat.Prime 17 := by norm_num
  have p257 : Nat.Prime 257 := by norm_num
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq p3).mp h)
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq p5).mp h))
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq p17).mp h)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq p257).mp h)))
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num

end Erdos10.E2.Heads
