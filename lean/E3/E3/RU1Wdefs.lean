import E3.RU1Sums

/-!
# Theorem R, U1: index sets and weights of the decomposition

`ℓ* ∈ LsY Y` (primes in `[7, Y]`), `g ∈ Dl Y ℓ*` (divisors of `M_{<ℓ*}`), `T ⊆ PR Y ℓ*`, weight
`wt = θ(g) θ_{ℓ*} h(T)`.
-/

namespace E3.R.U1

open Finset Real

/-- Candidate values of `ℓ*`: primes in `[7, Y]`. -/
def LsY (Y : ℕ) : Finset ℕ := (Finset.range (Y + 1)).filter (fun l => l.Prime ∧ 7 ≤ l)

/-- Candidate values of `g`: divisors of `M_{<ℓ*}`. -/
noncomputable def Dl (Y l : ℕ) : Finset ℕ := (Mpart (Mlcm Y) (l - 1)).divisors

/-- Weight `θ(g) θ_{ℓ*} h(T)`. -/
noncomputable def wt (Q l g : ℕ) (T : Finset ℕ) : ℝ := thetaR Q g * thl Q l * hT Q T

theorem mem_LsY {Y l : ℕ} : l ∈ LsY Y ↔ l.Prime ∧ 7 ≤ l ∧ l ≤ Y := by
  unfold LsY; rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, by omega⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h2⟩

theorem mem_Dl {Y l g : ℕ} (hl : 1 ≤ l) (hg : g ∈ Dl Y l) : g ≠ 0 ∧ g.primeFactors ⊆ Lset l := by
  unfold Dl at hg
  obtain ⟨hdvd, -⟩ := Nat.mem_divisors.1 hg
  have hg0 : g ≠ 0 := fun h => by
    subst h; exact absurd (Nat.eq_zero_of_zero_dvd hdvd) (Mpart_pos _ _).ne'
  refine ⟨hg0, fun ℓ hℓ => ?_⟩
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have := (prime_dvd_Mpart hℓp).1 ((Nat.dvd_of_mem_primeFactors hℓ).trans hdvd)
  exact mem_Lset.2 ⟨hℓp, by omega⟩

theorem wt_nonneg {Q : ℕ} (hQ : 1 ≤ Q) (l g : ℕ) (T : Finset ℕ) : 0 ≤ wt Q l g T :=
  mul_nonneg (mul_nonneg (thetaR_nonneg hQ g) (by linarith [thl_ge_one hQ l])) (hT_nonneg hQ T)

end E3.R.U1
