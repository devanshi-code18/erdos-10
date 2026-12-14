import Mathlib
import E2.Weight
import E2.Equiv
import E2.SparseCheck

/-!
# Paper v22, Theorem 5.8 `thm:comp-sparse`: the rigorous clauses

For `3 ≤ L ≤ 6000`:
* `mersenne_iff`: `2^L − 1` (the `L`-bit number with no zero) is prime iff `L` is one of the 19
  Mersenne prime exponents `3, 5, 7, 13, 17, 19, 31, 61, 89, 107, 127, 521, 607, 1279, 2203, 2281,
  3217, 4253, 4423`; i.e. `z(L) = 0` exactly there. Primes: Lucas–Lehmer (Mathlib's kernel-reducible
  `norm_num` extension). Composites: `L` composite (algebraic factor), or `L` prime and the base-3
  Fermat test fails (`fermat3`, kernel `decide`).
* `two_ones_iff`: an `L`-bit prime with exactly two ones exists iff `L ∈ {3, 5, 9, 17}`
  (`w(L) = 2` exactly there): such a prime is `2^{L−1} + 1`, so `L − 1 = 2^m`, and the Fermat
  numbers `F_5, …, F_12` have the explicit factors `641, 274177, 59649589127497217, 1238926361552897,
  2424833, 45592577, 319489, 114689`.
Not formalized: the BPSW probable-prime witnesses for every length and the distribution of `z(L)`,
`w(L)` (they need a BPSW implementation and the minimality rescans; see THEOREMS.md).
-/
namespace Erdos10.E2.Sparse

open Erdos10.E2.Weight Erdos10.E2.Equiv

theorem check_all (L : ℕ) (h3 : 3 ≤ L) (h6 : L ≤ 6000) : check L = true := by
  have : L < 503 ∨ (503 ≤ L ∧ L < 1003) ∨ (1003 ≤ L ∧ L < 1503) ∨ (1503 ≤ L ∧ L < 2003) ∨
      (2003 ≤ L ∧ L < 2503) ∨ (2503 ≤ L ∧ L < 3003) ∨ (3003 ≤ L ∧ L < 3503) ∨ (3503 ≤ L ∧ L < 4003) ∨
      (4003 ≤ L ∧ L < 4503) ∨ (4503 ≤ L ∧ L < 5003) ∨ (5003 ≤ L ∧ L < 5503) ∨ 5503 ≤ L := by omega
  rcases this with h | h | h | h | h | h | h | h | h | h | h | h
  · exact check_0 L (List.mem_range'_1.mpr (by omega))
  · exact check_1 L (List.mem_range'_1.mpr (by omega))
  · exact check_2 L (List.mem_range'_1.mpr (by omega))
  · exact check_3 L (List.mem_range'_1.mpr (by omega))
  · exact check_4 L (List.mem_range'_1.mpr (by omega))
  · exact check_5 L (List.mem_range'_1.mpr (by omega))
  · exact check_6 L (List.mem_range'_1.mpr (by omega))
  · exact check_7 L (List.mem_range'_1.mpr (by omega))
  · exact check_8 L (List.mem_range'_1.mpr (by omega))
  · exact check_9 L (List.mem_range'_1.mpr (by omega))
  · exact check_10 L (List.mem_range'_1.mpr (by omega))
  · exact check_11 L (List.mem_range'_1.mpr (by omega))

theorem mersenne_3 : (2 ^ 3 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_5 : (2 ^ 5 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_7 : (2 ^ 7 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_13 : (2 ^ 13 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_17 : (2 ^ 17 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_19 : (2 ^ 19 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_31 : (2 ^ 31 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_61 : (2 ^ 61 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_89 : (2 ^ 89 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_107 : (2 ^ 107 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_127 : (2 ^ 127 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_521 : (2 ^ 521 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_607 : (2 ^ 607 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_1279 : (2 ^ 1279 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_2203 : (2 ^ 2203 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_2281 : (2 ^ 2281 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_3217 : (2 ^ 3217 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_4253 : (2 ^ 4253 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem mersenne_4423 : (2 ^ 4423 - 1).Prime :=
  lucas_lehmer_sufficiency _ (by simp) (by norm_num)

theorem S19_prime : ∀ p ∈ S19, (2 ^ p - 1).Prime := by
  intro p hp
  simp only [S19, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact mersenne_3
  · exact mersenne_5
  · exact mersenne_7
  · exact mersenne_13
  · exact mersenne_17
  · exact mersenne_19
  · exact mersenne_31
  · exact mersenne_61
  · exact mersenne_89
  · exact mersenne_107
  · exact mersenne_127
  · exact mersenne_521
  · exact mersenne_607
  · exact mersenne_1279
  · exact mersenne_2203
  · exact mersenne_2281
  · exact mersenne_3217
  · exact mersenne_4253
  · exact mersenne_4423

/-- **Theorem 5.8, `z(L) = 0` clause.** For `3 ≤ L ≤ 6000`, `2^L − 1` is prime iff `L ∈ S19`. -/
theorem mersenne_iff (L : ℕ) (h3 : 3 ≤ L) (h6 : L ≤ 6000) : (2 ^ L - 1).Prime ↔ L ∈ S19 := by
  constructor
  · intro hp
    have hc := check_all L h3 h6
    simp only [check, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hc
    rcases hc with (h | h) | h
    · exact h
    · exfalso
      obtain ⟨f, hf, hf'⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hf'
      have hLp := (Nat.prime_of_pow_sub_one_prime (by omega) hp).2
      have := (Nat.prime_def.mp hLp).2 f (Nat.dvd_of_mod_eq_zero hf'.2)
      omega
    · exact absurd hp (not_prime_of_fermat3 L h3 h)
  · exact S19_prime L

theorem fermat_5 : 641 ∣ 2 ^ 2 ^ 5 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_6 : 274177 ∣ 2 ^ 2 ^ 6 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_7 : 59649589127497217 ∣ 2 ^ 2 ^ 7 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_8 : 1238926361552897 ∣ 2 ^ 2 ^ 8 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_9 : 2424833 ∣ 2 ^ 2 ^ 9 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_10 : 45592577 ∣ 2 ^ 2 ^ 10 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_11 : 319489 ∣ 2 ^ 2 ^ 11 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem fermat_12 : 114689 ∣ 2 ^ 2 ^ 12 + 1 := Nat.dvd_of_mod_eq_zero (by decide +kernel)

theorem wt_eq_one (r : ℕ) (h : wt r = 1) : ∃ j, r = 2 ^ j := by
  obtain ⟨l, hl, hs⟩ := exists_shift r
  rw [h] at hl
  match l, hl with
  | [a], _ => exact ⟨a, by simpa [shift] using hs.symm⟩

/-- **Theorem 5.8, `w(L) = 2` clause.** For `3 ≤ L ≤ 6000`, an `L`-bit prime with exactly two ones
exists iff `L ∈ {3, 5, 9, 17}`. -/
theorem two_ones_iff (L : ℕ) (h3 : 3 ≤ L) (h6 : L ≤ 6000) :
    (∃ p, p.Prime ∧ 2 ^ (L - 1) ≤ p ∧ p < 2 ^ L ∧ wt p = 2) ↔ L = 3 ∨ L = 5 ∨ L = 9 ∨ L = 17 := by
  constructor
  · rintro ⟨p, hp, hlo, hhi, hw⟩
    set r := p - 2 ^ (L - 1)
    have hL : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    have hr : r < 2 ^ (L - 1) := by omega
    have hpr : p = r + 2 ^ (L - 1) * 1 := by omega
    have hwr : wt r = 1 := by
      have := wt_add_shift (L - 1) r 1 hr
      rw [← hpr, hw] at this
      have h1 : wt 1 = 1 := by simp [wt]
      omega
    obtain ⟨j, hj⟩ := wt_eq_one r hwr
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · -- `p = 2^{L−1} + 1`
      have hp' : (2 ^ (L - 1) + 1).Prime := by rw [hpr, hj] at hp; simpa [add_comm] using hp
      obtain ⟨m, hm⟩ := Nat.pow_of_pow_add_prime (by norm_num) (by omega) hp'
      have hm12 : m < 13 := by
        by_contra hc
        have : 2 ^ 13 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [hm] at hp'
      by_cases hm5 : 5 ≤ m
      · exfalso
        interval_cases m
        · exact Nat.not_prime_of_dvd_of_lt (fermat_5) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_6) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_7) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_8) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_9) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_10) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_11) (by norm_num) (by decide +kernel) hp'
        · exact Nat.not_prime_of_dvd_of_lt (fermat_12) (by norm_num) (by decide +kernel) hp'
      · interval_cases m <;> simp at hm <;> omega
    · exfalso
      have heven : 2 ∣ p := by
        rw [hpr, hj]
        obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        obtain ⟨L', hL'⟩ : ∃ L', L - 1 = L' + 1 := ⟨L - 2, by omega⟩
        rw [hL']
        exact ⟨2 ^ j' + 2 ^ L', by ring⟩
      have := (Nat.Prime.eq_one_or_self_of_dvd hp 2 heven)
      have : 4 ≤ 2 ^ (L - 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨5, by norm_num, by norm_num, by norm_num, by decide⟩
    · exact ⟨17, by norm_num, by norm_num, by norm_num, by decide⟩
    · exact ⟨257, by norm_num, by norm_num, by norm_num, by decide⟩
    · exact ⟨65537, by norm_num, by norm_num, by norm_num, by decide⟩

end Erdos10.E2.Sparse
