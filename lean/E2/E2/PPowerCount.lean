import E2.PPower

/-!
# Theorem 9.7: primes of one order

For `p` of order `t = ord_p 2`: `t ∣ p − 1`, `p ∣ 2^t − 1`, and if `t = q^{a+1}` then
`p ∤ 2^{q^a} − 1`. A finite set of primes `≡ 1 (mod m)` is dominated by `m·i + 1`, `i = 1, 2, …`:
`sum_inv_le` (`Σ 1/p ≤ Σ_{i ≤ n} 1/(m i + 1)`) and `prod_ge` (`Π p ≥ Π_{i ≤ n} (m i + 1)`).
Kernel proofs.
-/

open Finset

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

theorem tt_dvd_sub_one (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : tt p ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_of_odd p hp2))

theorem dvd_two_pow_sub_one (p n : ℕ) (h : (2 : ZMod p) ^ n = 1) : p ∣ 2 ^ n - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [h, sub_self]

theorem pow_eq_one_of_dvd (p n : ℕ) (h : p ∣ 2 ^ n - 1) : (2 : ZMod p) ^ n = 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow] at h
  push_cast at h
  exact sub_eq_zero.mp h

theorem p_dvd (p : ℕ) : p ∣ 2 ^ tt p - 1 := dvd_two_pow_sub_one p _ (two_pow_tt p)

theorem p_not_dvd (p q a : ℕ) (hq : q.Prime) (ht : tt p = q ^ (a + 1)) : ¬ p ∣ 2 ^ (q ^ a) - 1 := by
  intro h
  have h1 := orderOf_dvd_of_pow_eq_one (pow_eq_one_of_dvd p _ h)
  change tt p ∣ q ^ a at h1
  rw [ht] at h1
  have := Nat.le_of_dvd (pow_pos hq.pos a) h1
  have h2 : q ^ a < q ^ (a + 1) := Nat.pow_lt_pow_right hq.one_lt (by omega)
  omega

/-- Antitone weights over a finite set of positive integers. -/
theorem sum_le_initial (g : ℕ → ℝ) (hg : ∀ i j, 1 ≤ i → i ≤ j → g j ≤ g i) :
    ∀ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) → ∑ k ∈ K, g k ≤ ∑ i ∈ range K.card, g (i + 1) := by
  intro K
  induction K using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hK
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert has, Finset.card_insert_of_notMem has, Finset.sum_range_succ]
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Icc 1 (a - 1) := by
        intro x hx
        have h1 := hK x (Finset.mem_insert_of_mem hx)
        have h2 := hlt x hx
        simp only [Finset.mem_Icc]; omega
      have := Finset.card_le_card hsub
      simp at this
      have ha1 := hK a (Finset.mem_insert_self a s)
      omega
    have h1 := hg (s.card + 1) a (by omega) hcard
    have h2 := ih (fun k hk => hK k (Finset.mem_insert_of_mem hk))
    linarith

/-- Monotone factors over a finite set of positive integers. -/
theorem prod_ge_initial (h : ℕ → ℕ) (hh : ∀ i j, 1 ≤ i → i ≤ j → h i ≤ h j) :
    ∀ K : Finset ℕ, (∀ k ∈ K, 1 ≤ k) → ∏ i ∈ range K.card, h (i + 1) ≤ ∏ k ∈ K, h k := by
  intro K
  induction K using Finset.induction_on_max with
  | empty => intro _; simp
  | insert a s hlt ih =>
    intro hK
    have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.prod_insert has, Finset.card_insert_of_notMem has, Finset.prod_range_succ]
    have hcard : s.card + 1 ≤ a := by
      have hsub : s ⊆ Finset.Icc 1 (a - 1) := by
        intro x hx
        have h1 := hK x (Finset.mem_insert_of_mem hx)
        have h2 := hlt x hx
        simp only [Finset.mem_Icc]; omega
      have := Finset.card_le_card hsub
      simp at this
      have ha1 := hK a (Finset.mem_insert_self a s)
      omega
    have h1 := hh (s.card + 1) a (by omega) hcard
    have h2 := ih (fun k hk => hK k (Finset.mem_insert_of_mem hk))
    rw [mul_comm (h a)]
    exact Nat.mul_le_mul h2 h1

/-- A finite set of integers `> 1`, all `≡ 1 (mod m)`: `Σ 1/p ≤ Σ_{i<n} 1/(m(i+1)+1)`. -/
theorem sum_inv_le (m : ℕ) (hm : 0 < m) (T : Finset ℕ) (hT : ∀ p ∈ T, m ∣ p - 1 ∧ 1 < p) :
    ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ i ∈ range T.card, (1 : ℝ) / ((m * (i + 1) + 1 : ℕ) : ℝ) := by
  have hinj : Set.InjOn (fun p => (p - 1) / m) T := by
    intro x hx y hy hxy
    simp only at hxy
    have h1 := hT x hx; have h2 := hT y hy
    have ex := Nat.div_mul_cancel h1.1
    have ey := Nat.div_mul_cancel h2.1
    have : x - 1 = y - 1 := by rw [← ex, ← ey, hxy]
    omega
  have hval : ∀ p ∈ T, p = m * ((p - 1) / m) + 1 := by
    intro p hp
    have h1 := hT p hp
    have := Nat.div_mul_cancel h1.1
    rw [mul_comm]; omega
  rw [← Finset.card_image_of_injOn hinj]
  calc ∑ p ∈ T, (1 : ℝ) / p = ∑ k ∈ T.image (fun p => (p - 1) / m), (1 : ℝ) / ((m * k + 1 : ℕ) : ℝ) := by
        rw [Finset.sum_image hinj]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← hval p hp]
    _ ≤ _ := by
        apply sum_le_initial (fun k => (1 : ℝ) / ((m * k + 1 : ℕ) : ℝ))
        · intro i j hi hij
          apply one_div_le_one_div_of_le (by positivity)
          exact_mod_cast (by nlinarith : m * i + 1 ≤ m * j + 1)
        · intro k hk
          simp only [Finset.mem_image] at hk
          obtain ⟨p, hp, rfl⟩ := hk
          have h1 := hT p hp
          exact Nat.div_pos (Nat.le_of_dvd (by omega) h1.1) hm

/-- `Π p ≥ Π_{i<n} (m(i+1)+1)`. -/
theorem prod_ge (m : ℕ) (hm : 0 < m) (T : Finset ℕ) (hT : ∀ p ∈ T, m ∣ p - 1 ∧ 1 < p) :
    ∏ i ∈ range T.card, (m * (i + 1) + 1) ≤ ∏ p ∈ T, p := by
  have hinj : Set.InjOn (fun p => (p - 1) / m) T := by
    intro x hx y hy hxy
    simp only at hxy
    have h1 := hT x hx; have h2 := hT y hy
    have ex := Nat.div_mul_cancel h1.1
    have ey := Nat.div_mul_cancel h2.1
    have : x - 1 = y - 1 := by rw [← ex, ← ey, hxy]
    omega
  have hval : ∀ p ∈ T, p = m * ((p - 1) / m) + 1 := by
    intro p hp
    have h1 := hT p hp
    have := Nat.div_mul_cancel h1.1
    rw [mul_comm]; omega
  rw [← Finset.card_image_of_injOn hinj]
  calc ∏ i ∈ range (T.image (fun p => (p - 1) / m)).card, (m * (i + 1) + 1)
      ≤ ∏ k ∈ T.image (fun p => (p - 1) / m), (m * k + 1) := by
        apply prod_ge_initial (fun k => m * k + 1)
        · intro i j _ hij; nlinarith
        · intro k hk
          simp only [Finset.mem_image] at hk
          obtain ⟨p, hp, rfl⟩ := hk
          have h1 := hT p hp
          exact Nat.div_pos (Nat.le_of_dvd (by omega) h1.1) hm
    _ = ∏ p ∈ T, p := by
        rw [Finset.prod_image hinj]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← hval p hp]

end Erdos10.E2.PPower
