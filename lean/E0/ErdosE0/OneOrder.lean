import ErdosE0.Defs

/-!
# Lemma 9.2 (primes of one order)

Paper v22, Lemma 9.2 (`lem:cong-oneorder`): for `d ≥ 2`, `∑_{p : d(p) = d} 1/p ≤ (1 + log d)/d`.

There are finitely many primes with `d(p) = d` (they divide `2^d - 1`), so the statement is
equivalent to: for every finite set `S` of primes all of order `d`, `∑_{p ∈ S} 1/p ≤ (1 + log d)/d`
(`sum_inv_le_of_ordTwo_eq`); `ordTwo_eq_mem` shows every such prime lies in the finite set
`(2^d - 1).primeFactors`, and `one_order_sum` states the lemma for the set of all of them.
-/

namespace Erdos10.E0

open Finset

theorem prime_dvd_two_pow_sub_one {p d : ℕ} (hp : p.Prime) (hd : ordTwo p = d) :
    p ∣ 2 ^ d - 1 := by
  have h1 : (2 : ZMod p) ^ d = 1 := by rw [← hd]; exact pow_orderOf_eq_one _
  have h2 : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    push_cast [this]
    rw [h1, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).1 h2

theorem odd_of_ordTwo_pos {p : ℕ} (hp : p.Prime) (hd : 0 < ordTwo p) : p ≠ 2 := by
  rintro rfl
  have : (2 : ZMod 2) = 0 := rfl
  simp [ordTwo, this] at hd

/-- A prime of order `d ≥ 1` is `≡ 1 (mod d)`. -/
theorem modEq_one_of_ordTwo {p d : ℕ} (hp : p.Prime) (hd : ordTwo p = d) (hd0 : 0 < d) :
    d ∣ p - 1 := by
  haveI := Fact.mk hp
  have hp2 : p ≠ 2 := odd_of_ordTwo_pos hp (hd ▸ hd0)
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)
  rw [← hd]
  exact ZMod.orderOf_dvd_card_sub_one h2

/-- Every prime of order `d ≥ 1` lies in `(2^d - 1).primeFactors`. -/
theorem ordTwo_eq_mem {p d : ℕ} (hp : p.Prime) (hd : ordTwo p = d) (hd0 : 0 < d) :
    p ∈ (2 ^ d - 1).primeFactors := by
  rw [Nat.mem_primeFactors]
  refine ⟨hp, prime_dvd_two_pow_sub_one hp hd, ?_⟩
  have : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd0
  omega

theorem harmonic_mono' {a b : ℕ} (h : a ≤ b) : harmonic a ≤ harmonic b := by
  unfold harmonic
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro i _ _; positivity

/-- Sum of reciprocals of `n` distinct positive integers is at most the harmonic number `H_n`. -/
theorem sum_inv_le_harmonic (T : Finset ℕ) (hT : ∀ m ∈ T, 1 ≤ m) :
    ∑ m ∈ T, (1 : ℝ) / m ≤ harmonic T.card := by
  induction T using Finset.strongInduction with
  | H T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · set M := T.max' hne
      have hM : M ∈ T := T.max'_mem hne
      have hcard : T.card ≤ M := by
        have : T ⊆ Finset.Icc 1 M := fun m hm =>
          Finset.mem_Icc.2 ⟨hT m hm, T.le_max' m hm⟩
        simpa using Finset.card_le_card this
      have hsub : T.erase M ⊂ T := Finset.erase_ssubset hM
      have h1 := ih _ hsub (fun m hm => hT m (Finset.mem_of_mem_erase hm))
      rw [← Finset.add_sum_erase T _ hM, Finset.card_erase_of_mem hM] at *
      have hpos : 1 ≤ T.card := Finset.card_pos.2 hne
      have e : harmonic T.card = harmonic (T.card - 1) + ((T.card : ℚ))⁻¹ := by
        obtain ⟨k, hk⟩ : ∃ k, T.card = k + 1 := ⟨T.card - 1, by omega⟩
        rw [hk, harmonic_succ]; simp
      have hcast : ((harmonic T.card : ℚ) : ℝ) =
          ((harmonic (T.card - 1) : ℚ) : ℝ) + ((T.card : ℝ))⁻¹ := by
        rw [e]; push_cast; ring
      rw [hcast]
      have hM1 : (1 : ℝ) / M ≤ ((T.card : ℝ))⁻¹ := by
        rw [one_div]
        apply inv_anti₀ (by exact_mod_cast hpos)
        exact_mod_cast hcard
      linarith

/-- **Lemma 9.2**, finite-set form: for `d ≥ 2` and every finite set `S` of primes `p` with
`ord_p(2) = d`, `∑_{p ∈ S} 1/p ≤ (1 + log d)/d`. -/
theorem sum_inv_le_of_ordTwo_eq (d : ℕ) (hd : 2 ≤ d) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ ordTwo p = d) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ (1 + Real.log d) / d := by
  have hd0 : 0 < d := by omega
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  -- write p = 1 + d * m p with m p ≥ 1, injective
  set m : ℕ → ℕ := fun p => (p - 1) / d with hm
  have hmp : ∀ p ∈ S, p = 1 + d * m p ∧ 1 ≤ m p := by
    intro p hp
    obtain ⟨hpr, hpd⟩ := hS p hp
    obtain ⟨k, hk⟩ := modEq_one_of_ordTwo hpr hpd hd0
    have hp1 : 1 ≤ p := hpr.one_lt.le
    have hmk : m p = k := by simp only [hm, hk]; exact Nat.mul_div_cancel_left k hd0
    refine ⟨by rw [hmk]; omega, ?_⟩
    rw [hmk]
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · exfalso; subst h0; simp at hk; have := hpr.one_lt; omega
    · exact h0
  have hinj : Set.InjOn m S := by
    intro p hp p' hp' h
    rw [(hmp p hp).1, (hmp p' hp').1, h]
  -- the primes in S multiply to a divisor of 2^d - 1
  have hcardS : S.card ≤ d := by
    have hprod : ∏ p ∈ S, p ∣ 2 ^ d - 1 := by
      apply Finset.prod_primes_dvd
      · intro p hp; exact (Nat.prime_iff.1 (hS p hp).1)
      · intro p hp; exact prime_dvd_two_pow_sub_one (hS p hp).1 (hS p hp).2
    have hpos : 0 < 2 ^ d - 1 := by
      have : 2 ≤ 2 ^ d := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd0
      omega
    have hle := Nat.le_of_dvd hpos hprod
    have h2 : 2 ^ S.card ≤ ∏ p ∈ S, p := by
      rw [← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => (hS p hp).1.two_le)
    have : 2 ^ S.card < 2 ^ d := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this |>.le
  calc ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 / d) * (1 / (m p : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨e, h1⟩ := hmp p hp
        have hm1 : (1 : ℝ) ≤ m p := by exact_mod_cast h1
        have hpR : (p : ℝ) = 1 + d * m p := by exact_mod_cast e
        rw [one_div_mul_one_div, hpR]
        apply one_div_le_one_div_of_le (by positivity)
        linarith
    _ = (1 / d) * ∑ k ∈ S.image m, (1 : ℝ) / k := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ (1 / d) * harmonic (S.image m).card := by
        gcongr
        apply sum_inv_le_harmonic
        intro k hk
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hk
        exact (hmp p hp).2
    _ ≤ (1 / d) * harmonic d := by
        gcongr
        have : (S.image m).card ≤ d := (Finset.card_image_le).trans hcardS
        exact_mod_cast harmonic_mono' this
    _ ≤ (1 / d) * (1 + Real.log d) := by
        gcongr
        exact harmonic_le_one_add_log d
    _ = (1 + Real.log d) / d := by ring

/-- **Lemma 9.2** (`lem:cong-oneorder`): for `d ≥ 2`, the sum of `1/p` over all primes `p` with
`ord_p(2) = d` (a finite set, contained in the prime factors of `2^d - 1`) is at most
`(1 + log d)/d`. -/
theorem one_order_sum (d : ℕ) (hd : 2 ≤ d) :
    ∑ p ∈ Nat.primeFactors (2 ^ d - 1 : ℕ) |>.filter (fun p : ℕ => ordTwo p = d), (1 : ℝ) / (p : ℝ) ≤
      (1 + Real.log d) / d :=
  sum_inv_le_of_ordTwo_eq d hd _ (fun p hp => by
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨hp.1.1, hp.2⟩)

end Erdos10.E0
