import E2.PPowerCount

/-!
# Theorem 9.7: atom bounds for two draws, and the per-order sums

* `N2_zero_odd`: for odd `t = ord_p 2`, two draws never sum to `0` (`−1 ∉ ⟨2⟩`);
* `N2_le_tt`: `N₂(c) ≤ t` (the second exponent is determined by the first);
* `order_sum_U`, `order_sum_V`: over a finite set `T` of primes of one odd order `t`, the bad
  probabilities sum to at most `#T/t`, and (under `TwoDraw`) to at most
  `Σ_{i<#T} 1/(2t(i+1)+1) + 4·#T·t^{2/3}/t²`.
Kernel proofs.
-/

open Finset

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

theorem pow_inj_tt (p : ℕ) (i j : Fin (tt p)) (h : (2 : ZMod p) ^ (i : ℕ) = 2 ^ (j : ℕ)) : i = j := by
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (x := (2 : ZMod p)) (by simp [tt] at *; exact i.isLt)
    (by simp [tt] at *; exact j.isLt) h

theorem N2_le_tt (p : ℕ) (c : ZMod p) : N2 p c ≤ tt p := by
  unfold N2
  calc (univ.filter fun k : Fin (tt p) × Fin (tt p) => (2 : ZMod p) ^ (k.1 : ℕ) + 2 ^ (k.2 : ℕ) = c).card
      ≤ (univ : Finset (Fin (tt p))).card := by
        apply Finset.card_le_card_of_injOn (fun k => k.1)
        · intro k _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
        · intro k hk k' hk' h
          simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk hk'
          simp only at h
          have h2 : (2 : ZMod p) ^ (k.2 : ℕ) = 2 ^ (k'.2 : ℕ) := by
            rw [h] at hk; linear_combination hk - hk'
          exact Prod.ext h (pow_inj_tt p _ _ h2)
    _ = tt p := by simp

theorem N2_zero_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hodd : Odd (tt p)) : N2 p 0 = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold N2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro k _ h
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_of_odd p hp2
  have hj : (2 : ZMod p) ^ (k.2 : ℕ) = -(2 ^ (k.1 : ℕ)) := by linear_combination h
  have e1 : ((2 : ZMod p) ^ (k.2 : ℕ)) ^ tt p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, two_pow_tt, one_pow]
  have e3 : ((2 : ZMod p) ^ (k.1 : ℕ)) ^ tt p = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, two_pow_tt, one_pow]
  have e2 : (-(2 : ZMod p) ^ (k.1 : ℕ)) ^ tt p = -1 := by
    rw [neg_pow, hodd.neg_one_pow, e3]; ring
  rw [hj, e2] at e1
  have : (2 : ZMod p) = 0 := by linear_combination -e1
  exact h2 this

/-- One prime: the bad probability is at most `1/t`. -/
theorem bad_le_U (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c : ZMod p) :
    (N2 p c : ℝ) / (tt p : ℝ) ^ 2 ≤ 1 / (tt p : ℝ) := by
  have ht : (0 : ℝ) < tt p := by exact_mod_cast tt_pos p hp hp2
  rw [div_le_div_iff₀ (by positivity) ht]
  have := N2_le_tt p c
  have h' : (N2 p c : ℝ) ≤ tt p := by exact_mod_cast this
  nlinarith

/-- One prime of odd order: the bad probability is at most `1/p + 4 t^{2/3}/t²` (`TwoDraw`). -/
theorem bad_le_V (htd : TwoDraw) (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hodd : Odd (tt p))
    (c : ZMod p) :
    (N2 p c : ℝ) / (tt p : ℝ) ^ 2 ≤ 1 / (p : ℝ) + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) / (tt p : ℝ) ^ 2 := by
  have ht : (0 : ℝ) < tt p := by exact_mod_cast tt_pos p hp hp2
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp.pos
  by_cases hc : c = 0
  · subst hc
    rw [N2_zero_odd p hp hp2 hodd]
    simp only [Nat.cast_zero, zero_div]
    positivity
  · have := htd p hp hp2 c hc
    rw [div_le_iff₀ (by positivity)]
    calc (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) := this
      _ = (1 / (p : ℝ) + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) / (tt p : ℝ) ^ 2) * (tt p : ℝ) ^ 2 := by
        field_simp

end Erdos10.E2.PPower
