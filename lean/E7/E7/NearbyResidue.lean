import E7.NearbySecond

/-!
# E7 / Theorem 9.11: the residue set-up (from Theorem 9.4)

`CongUniform K` is Theorem 9.4 as stated (E0's cluster). `residue_setup`: for `M ≥ 1`, `r`, `d ≥ 1` there are
`M = 2^v M_o` (`M_o` odd), `a₀ ≥ max(1, v)`, `u ∈ {0,1}`, a sum `s₀` of `K` powers `2^{a_i}` (`a_i ≥ 1`) and a
residue `c` coprime to `M` such that `p ≡ c`, `s ≡ d 2^{a₀} (mod M)` give `p + u + s₀ + s ≡ r (mod M)`.
-/

open Finset

namespace E7.Nearby

/-- **Theorem 9.4** (uniform congruence avoidance), as stated, for a given `K` -/
def CongUniform (K : ℕ) : Prop :=
  ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) → ∀ ρ : ℕ → ℤ,
    ∃ a : Fin K → ℕ, (∀ i, 1 ≤ a i) ∧ ∀ p ∈ P, ¬ ((p : ℤ) ∣ (∑ i, (2 : ℤ) ^ a i) - ρ p)

theorem residue_setup (K : ℕ) (hK : CongUniform K) (M r d : ℕ) (hM : 1 ≤ M) :
    ∃ v Mo a0 t c : ℕ, Odd Mo ∧ M = 2 ^ v * Mo ∧ v ≤ a0 ∧ SumPows (K + 1) t ∧ Nat.Coprime c M ∧
      ∀ p s : ℕ, p ≡ c [MOD M] → s ≡ d * 2 ^ a0 [MOD M] → (p + t + s) % M = r % M := by
  classical
  obtain ⟨v, Mo, hMo, hMeq⟩ := Nat.exists_eq_two_pow_mul_odd (n := M) (by omega)
  set a0 := v + 1
  set r' := r % M
  set u := if r' % 2 = 1 then 0 else 1
  have hu : u ≤ 1 := by simp only [u]; split_ifs <;> omega
  have hru : (r' + u) % 2 = 1 := by simp only [u]; split_ifs with h <;> omega
  set ρ : ℤ := (r' : ℤ) - u - d * 2 ^ a0
  obtain ⟨a, ha1, hav⟩ := hK (Mo.primeFactors) (fun p hp => by
    rw [Nat.mem_primeFactors] at hp
    refine ⟨hp.1, ?_⟩
    rintro rfl
    exact (Nat.odd_iff.mp hMo) |> fun h => by
      have := hp.2.1; rw [Nat.dvd_iff_mod_eq_zero] at this; omega) (fun _ => ρ)
  set s0 := ∑ i, 2 ^ a i
  set t := u + s0
  set c : ℤ := (r' : ℤ) - u - s0 - d * 2 ^ a0
  have hs0even : 2 ∣ s0 := by
    apply dvd_sum; intro i _
    exact dvd_pow_self 2 (by have := ha1 i; omega)
  -- `c` is coprime to `M`
  have hcop : IsCoprime c (M : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpc : (p : ℤ) ∣ c := (Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_left c M)
    have hpM : p ∣ M := Int.natCast_dvd_natCast.mp ((Int.natCast_dvd_natCast.mpr hpd).trans (Int.gcd_dvd_right c M))
    by_cases hp2 : p = 2
    · subst hp2
      -- `c` is odd
      have : (2 : ℤ) ∣ c := hpc
      have h1 : (2 : ℤ) ∣ (s0 : ℤ) := by exact_mod_cast hs0even
      have h2 : (2 : ℤ) ∣ (d : ℤ) * 2 ^ a0 := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
      have h3 : (2 : ℤ) ∣ (r' : ℤ) - u := by
        have := dvd_add (dvd_add this h1) h2
        simp only [c] at this; convert this using 1; ring
      have h4 : (r' + u) % 2 = 1 := hru
      have : (2 : ℤ) ∣ (r' : ℤ) + u := by
        have := dvd_add h3 (dvd_mul_right (2 : ℤ) u)
        convert this using 1; ring
      omega
    · have hpMo : p ∣ Mo := by
        rw [hMeq] at hpM
        exact (Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right _
          ((Nat.coprime_primes hp Nat.prime_two).mpr hp2)) hpM)
      have hmem : p ∈ Mo.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpMo, by have := hMo.pos; omega⟩
      apply hav p hmem
      have : (∑ i, (2 : ℤ) ^ a i) - ρ = -c := by simp only [c, ρ, s0]; push_cast; ring
      rw [this]; exact dvd_neg.mpr hpc
  refine ⟨v, Mo, a0, t, (c % M).toNat, hMo, hMeq, by omega, ?_, ?_, ?_⟩
  · -- `t = u + s₀` is a sum of at most `K + 1` powers
    refine ⟨(if u = 1 then [0] else []) ++ (List.ofFn a), ?_, ?_⟩
    · simp only [List.length_append, List.length_ofFn]; split_ifs <;> simp <;> omega
    · rw [List.map_append, List.sum_append]
      have : ((List.ofFn a).map (2 ^ ·)).sum = s0 := by
        simp only [s0, List.map_ofFn, List.sum_ofFn]; rfl
      rw [this]; simp only [t]
      split_ifs with h
      · simp [h]
      · have : u = 0 := by omega
        simp [this]
  · -- coprimality of the natural residue
    have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
    have h0 : 0 ≤ c % M := Int.emod_nonneg _ (by omega)
    rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg h0]
    have : c % M = c + M * (-(c / M)) := by rw [Int.emod_def]; ring
    rw [this]
    exact hcop.add_mul_left_left _
  · intro p s hp hs
    have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
    have h0 : 0 ≤ c % M := Int.emod_nonneg _ (by omega)
    have hp' : (p : ℤ) ≡ c [ZMOD M] := by
      have h1 : ((p : ℕ) : ℤ) ≡ (((c % M).toNat : ℕ) : ℤ) [ZMOD M] := Int.natCast_modEq_iff.mpr hp
      rw [Int.toNat_of_nonneg h0] at h1
      exact h1.trans (Int.mod_modEq c M)
    have hs' : (s : ℤ) ≡ d * 2 ^ a0 [ZMOD M] := by
      have := Int.natCast_modEq_iff.mpr hs; push_cast at this; exact this
    have hsum : ((p + t + s : ℕ) : ℤ) ≡ ((r : ℕ) : ℤ) [ZMOD M] := by
      push_cast
      have h1 : (p : ℤ) + t + s ≡ c + t + d * 2 ^ a0 [ZMOD M] := (hp'.add_right _).add hs'
      refine h1.trans ?_
      have e : c + (t : ℤ) + d * 2 ^ a0 = ((r % M : ℕ) : ℤ) := by
        simp only [c, t, r']; push_cast; ring
      rw [e]
      exact Int.natCast_modEq_iff.mpr (Nat.mod_modEq r M)
    exact Int.natCast_modEq_iff.mp hsum

end E7.Nearby
