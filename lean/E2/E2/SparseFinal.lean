import E2.SparseRescan

/-!
# Theorem 5.8 `thm:comp-sparse`: assembly from the chunk checks

For every table entry `(L, jz, jw)` (`3 ≤ L ≤ 6000`, one per length):
* `zbound`: `z_L = #jz`: there is an `L`-bit BPSW probable prime with exactly `z_L` zeros, and every
  `L`-bit number with fewer zeros is composite;
* `wbound`: `w_L = #jw + 2`: likewise with ones.
The checks (`okEntry` on every entry, `rescanZ` for `z_L = 2`, `rescanW` for `w_L = 4`) are
hypotheses here; `E2/S58/Final.lean` discharges them.
-/

namespace Erdos10.E2.BPSW

open Erdos10.E2.Weight Erdos10.E2.Sparse

theorem lbit_two_le (L n : ℕ) (hL : 2 ≤ L) (hlo : 2 ^ (L - 1) ≤ n) : 2 ≤ n := by
  have : 2 ^ 1 ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

/-- An even number `≥ 4` is not prime. -/
theorem even_not_prime (n : ℕ) (h4 : 4 ≤ n) (he : n % 2 = 0) : ¬ n.Prime := by
  intro hp
  have := hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he)
  omega

theorem wt_pow_add_one (e : ℕ) (he : 1 ≤ e) : wt (2 ^ e + 1) = 2 := by
  have h := Erdos10.E2.Equiv.wt_add_shift e 1 1 (Nat.one_lt_two_pow (by omega))
  rw [mul_one, add_comm] at h
  rw [h]; simp [wt]

theorem zbound (L : ℕ) (jz jw : List ℕ) (hL3 : 3 ≤ L) (hL6 : L ≤ 6000)
    (hok : okEntry (L, jz, jw) = true)
    (hnotM : jz.length ≠ 0 → L ∉ S19) (hres : jz.length = 2 → rescanZ L = true) :
    (∃ n, 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L ∧ L - wt n = jz.length ∧ bpsw n = true) ∧
    (∀ n, 2 ^ (L - 1) ≤ n → n < 2 ^ L → L - wt n < jz.length → ¬ n.Prime) := by
  simp only [okEntry, okZ, okW, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨hpos, h1⟩, h2⟩, h5⟩, -⟩ := hok
  obtain ⟨hwz, h4⟩ := wt_zNum L jz hpos
  refine ⟨⟨zNum L jz, h1, h2, by omega, h5⟩, ?_⟩
  · intro n hlo hhi hz hp
    have hw := ones_eq_wt L n hhi
    have hle := ones_le L n
    have hL2 : 2 ^ L = 2 * 2 ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    have h4' : 4 ≤ 2 ^ (L - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases struct_zeros L n hhi (by omega) with hA | ⟨j, hj, hB⟩
    · have hS : L ∉ S19 := hnotM (by omega)
      have hM := mersenne_iff L hL3 hL6
      rw [← hA] at hM
      exact hS (hM.mp hp)
    · have hn1 : n ≠ 2 ^ L - 1 := by
        have : 0 < 2 ^ j := by positivity
        have : 2 ^ j ≤ 2 ^ L - 1 := by
          have : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hj
          omega
        omega
      have hz2 : jz.length = 2 := by
        by_contra hne
        have : L ≤ ones L n := by omega
        exact hn1 (all_ones L n hhi this)
      have hr := hres hz2
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · -- even
        apply even_not_prime n (by omega) _ hp
        rw [hB]; simp
        omega
      · by_cases hjL : j = L - 1
        · subst hjL
          rw [hL2] at hB
          omega
        · have hmem : j ∈ List.range' 1 (L - 2) := by
            rw [List.mem_range'_1]; omega
          have := (List.all_eq_true.mp hr) j hmem
          rw [← hB] at this
          exact comp_sound n this hp

theorem wbound (L : ℕ) (jz jw : List ℕ) (hL3 : 3 ≤ L) (hL6 : L ≤ 6000)
    (hok : okEntry (L, jz, jw) = true)
    (hnotF : jw.length ≠ 0 → ¬ (L = 3 ∨ L = 5 ∨ L = 9 ∨ L = 17))
    (hres : jw.length = 2 → rescanW L = true) :
    (∃ n, 2 ^ (L - 1) ≤ n ∧ n < 2 ^ L ∧ wt n = jw.length + 2 ∧ bpsw n = true) ∧
    (∀ n, 2 ^ (L - 1) ≤ n → n < 2 ^ L → wt n < jw.length + 2 → ¬ n.Prime) := by
  simp only [okEntry, okZ, okW, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨-, ⟨⟨⟨hpos, h1⟩, h2⟩, h5⟩⟩ := hok
  obtain ⟨hww, h4⟩ := wt_wNum L hL3 jw hpos
  refine ⟨⟨wNum L jw, h1, h2, hww, h5⟩, ?_⟩
  · intro n hlo hhi hwn hp
    have hw := ones_eq_wt L n hhi
    have h4' : 4 ≤ 2 ^ (L - 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    rcases Nat.mod_two_eq_zero_or_one n with he | ho
    · exact even_not_prime n (by omega) he hp
    rcases struct_ones L n (by omega) hlo hhi ho (by omega) with hA | ⟨a, ha1, ha2, hB⟩
    · have hw2 : wt n = 2 := by rw [hA]; exact wt_pow_add_one (L - 1) (by omega)
      have hF : ¬ (L = 3 ∨ L = 5 ∨ L = 9 ∨ L = 17) := hnotF (by omega)
      exact hF ((two_ones_iff L hL3 hL6).mp ⟨n, hp, hlo, hhi, hw2⟩)
    · have hw3 : wt n = 3 := by
        rw [hB, add_assoc, add_comm]
        have h := Erdos10.E2.Equiv.wt_add_shift (L - 1) (2 ^ a + 1) 1 (by
          have : 2 ^ a < 2 ^ (L - 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
          have : 2 ^ a + 1 ≤ 2 ^ (L - 1) := this
          have : 2 ^ a ≠ 2 ^ (L - 1) - 1 ∨ True := Or.inr trivial
          have h2a : 2 ^ (L - 1) ≠ 2 ^ a + 1 := by
            intro heq
            have e1 : (2 ^ (L - 1)) % 2 = 0 := by
              obtain ⟨K, hK⟩ : ∃ K, L - 1 = K + 1 := ⟨L - 2, by omega⟩
              rw [hK, pow_succ]; simp
            have e2 : (2 ^ a + 1) % 2 = 1 := by
              obtain ⟨K, hK⟩ : ∃ K, a = K + 1 := ⟨a - 1, by omega⟩
              rw [hK, pow_succ]; omega
            omega
          omega)
        rw [mul_one] at h
        rw [h, wt_pow_add_one a ha1]; simp [wt]
      have hw2 : jw.length = 2 := by omega
      have hr := hres hw2
      have hmem : a ∈ List.range' 1 (L - 2) := by rw [List.mem_range'_1]; omega
      have := (List.all_eq_true.mp hr) a hmem
      rw [← hB] at this
      exact comp_sound n this hp

end Erdos10.E2.BPSW
