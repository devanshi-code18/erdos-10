import E2.BlocksCount

/-!
# Theorem 10.22, counting bound for `e = 2^T − 1`

For `0 ≤ k < 2^T − 1` the binary period of `k/e` is the `T`-bit word of `k`
(`digit_eq`: `⌊2^n k/e⌋ = ⌊k/2^{T−n}⌋` for `n ≤ T`), so `ν_m(k/e) = ν_m(W_k)` (`nu_eq`) and
`k ↦ W_k` is injective. With `forces_far_from_uniform` and `count_far`:
`#{k < 2^T − 1 : |S| ≥ T^{1−η}} ≤ m 2^T 2^{2^m} exp(−n(T^{−η}/2 − 4m/T)²/2)` (`count_S`).
-/

open Finset Real

namespace Erdos10.E2.BlocksCount

open Erdos10.E2.Blocks

/-- The `T`-bit word of `k`, most significant bit first. -/
def wordOf (T k : ℕ) : Fin T → Bool := fun i => decide ((k / 2 ^ (T - 1 - i)) % 2 = 1)

theorem key_ineq (a b k : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hk : k + 2 ≤ a * b) :
    k / b + a * (k % b) + 2 ≤ a * b := by
  set q := k / b
  set r := k % b
  have hkqr : k = b * q + r := (Nat.div_add_mod k b).symm
  have hr : r < b := Nat.mod_lt k (by omega)
  have hq : q < a := by
    by_contra h
    push Not at h
    have : b * a ≤ b * q := Nat.mul_le_mul_left b h
    nlinarith
  by_contra h
  push Not at h
  have h1 : a * r ≤ a * (b - 1) := Nat.mul_le_mul_left a (by omega)
  have h2 : a * (b - 1) + a = a * b := by rw [← Nat.mul_succ]; congr 1; omega
  have hq' : q = a - 1 := by omega
  have hr' : r = b - 1 := by
    by_contra hne
    have : r ≤ b - 2 := by omega
    have : a * r ≤ a * (b - 2) := Nat.mul_le_mul_left a this
    have : a * (b - 2) + 2 * a = a * b := by
      rw [show 2 * a = a * 2 by ring, ← Nat.mul_add]; congr 1; omega
    omega
  have : k = b * (a - 1) + (b - 1) := by rw [hkqr, hq', hr']
  have : b * (a - 1) + b = a * b := by
    rw [show b * (a - 1) + b = b * (a - 1 + 1) by ring, Nat.sub_add_cancel ha, mul_comm]
  omega

theorem floor_eq (T k n : ℕ) (hk : k < 2 ^ T - 1) (hn : n ≤ T) :
    ⌊(2 : ℝ) ^ n * (((k : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ))⌋ = ((k / 2 ^ (T - n) : ℕ) : ℤ) := by
  have hpos : 1 ≤ 2 ^ T - 1 := by omega
  have he : (0 : ℝ) < ((2 ^ T - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ T - 1)
  set a := 2 ^ n
  set b := 2 ^ (T - n)
  have hab : a * b = 2 ^ T := by rw [← pow_add]; congr 1; omega
  have ha : 1 ≤ a := Nat.one_le_two_pow
  have hb : 1 ≤ b := Nat.one_le_two_pow
  have hkey := key_ineq a b k ha hb (by omega)
  set q := k / b
  set r := k % b
  have hkqr : k = b * q + r := (Nat.div_add_mod k b).symm
  rw [Int.floor_eq_iff]
  have hcast : ((2 ^ T - 1 : ℕ) : ℝ) = (a : ℝ) * b - 1 := by
    rw [Nat.cast_sub (by omega)]
    have h' : (a : ℝ) * b = 2 ^ T := by exact_mod_cast hab
    push_cast; linarith
  have h2n : (2 : ℝ) ^ n = a := by simp [a]
  rw [h2n]
  push_cast
  constructor
  · rw [mul_div_assoc', le_div_iff₀ he, hcast]
    have : (k : ℝ) = b * q + r := by exact_mod_cast hkqr
    rw [this]
    have hq : (q : ℝ) + a * r + 2 ≤ a * b := by exact_mod_cast hkey
    nlinarith [show (0 : ℝ) ≤ r by positivity, show (0 : ℝ) ≤ q by positivity]
  · rw [mul_div_assoc', div_lt_iff₀ he, hcast]
    have : (k : ℝ) = b * q + r := by exact_mod_cast hkqr
    rw [this]
    have hq : (q : ℝ) + a * r + 2 ≤ a * b := by exact_mod_cast hkey
    nlinarith [show (0 : ℝ) ≤ r by positivity, show (0 : ℝ) ≤ q by positivity]

theorem digit_eq (T k n : ℕ) (hk : k < 2 ^ T - 1) (hn : n ≤ T) :
    digit (((k : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ)) n = decide ((k / 2 ^ (T - n)) % 2 = 1) := by
  unfold digit
  rw [floor_eq T k n hk hn]
  congr 1
  apply propext
  omega

theorem nu_eq (T k m : ℕ) [NeZero T] (hk : k < 2 ^ T - 1) (u : Fin m → Bool) :
    nu (((k : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ)) T m u = nuW (wordOf T k) m u := by
  unfold nu nuW
  congr 3
  apply Finset.filter_congr
  intro a _
  have : block (((k : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ)) T m a = cb (wordOf T k) m a := by
    funext j
    unfold block cb wordOf
    have hlt : (a + j) % T < T := Nat.mod_lt _ (NeZero.pos T)
    rw [digit_eq T k _ hk (by omega), show T - ((a + j) % T + 1) = T - 1 - (a + j) % T by omega]
  rw [this]

theorem wordOf_injective (T : ℕ) : Set.InjOn (wordOf T) ↑(range (2 ^ T)) := by
  intro k hk k' hk' h
  simp only [coe_range, Set.mem_Iio] at hk hk'
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < T
  · have := congrFun h ⟨T - 1 - i, by omega⟩
    simp only [wordOf] at this
    rw [show T - 1 - (T - 1 - i) = i by omega] at this
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    exact this
  · push Not at hi
    rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hk' (Nat.pow_le_pow_right (by norm_num) hi))]

/-- **Theorem 10.22, counting bound (explicit form).** -/
theorem count_S (hB : BHC) (T : ℕ) [NeZero T] (m n : ℕ) (hm1 : 1 ≤ m) (hn : 0 < n)
    (h : m * (n + 1) ≤ T) (hrest : T - m * n ≤ 2 * m) (η : ℝ) (hη : 0 ≤ η)
    (hm : η * Real.logb 2 T + 4 ≤ m) (hτ : 4 * m / T ≤ (T : ℝ) ^ (-η) / 2) :
    (((range (2 ^ T - 1)).filter fun k : ℕ =>
        (T : ℝ) ^ (1 - η) ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card : ℝ) ≤
      m * 2 ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * ((T : ℝ) ^ (-η) / 2 - 4 * m / T) ^ 2 / 2)) := by
  classical
  have hT : 0 < T := NeZero.pos T
  have hsub : ((range (2 ^ T - 1)).filter fun k : ℕ =>
      (T : ℝ) ^ (1 - η) ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card ≤
      (univ.filter fun W : Fin T → Bool => (T : ℝ) ^ (-η) / 2 ≤ devW W m).card := by
    apply Finset.card_le_card_of_injOn (wordOf T)
    · intro k hk
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hk
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
      have hff := forces_far_from_uniform (k : ℤ) (2 ^ T - 1) T (by
        have : 2 ≤ 2 ^ T := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ T := Nat.pow_le_pow_right (by norm_num) hT
        omega) hT (by
          push_cast [Nat.cast_sub (Nat.one_le_two_pow)]
          exact dvd_refl _) m η hη hm hk.2
      unfold devW
      have e : ∀ u, nu (((k : ℤ) : ℝ) / ((2 ^ T - 1 : ℕ) : ℝ)) T m u = nuW (wordOf T k) m u :=
        fun u => nu_eq T k m hk.1 u
      simp only [e] at hff
      exact hff
    · intro k hk k' hk' hkk
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hk hk'
      exact wordOf_injective T (by simp; omega) (by simp; omega) hkk
  have hc := count_far hB m n hm1 hn h hrest _ hτ
  calc (((range (2 ^ T - 1)).filter fun k : ℕ =>
        (T : ℝ) ^ (1 - η) ≤ ‖S (k : ℤ) (2 ^ T - 1) T‖).card : ℝ)
      ≤ ((univ.filter fun W : Fin T → Bool => (T : ℝ) ^ (-η) / 2 ≤ devW W m).card : ℝ) := by
        exact_mod_cast hsub
    _ ≤ _ := hc

end Erdos10.E2.BlocksCount
