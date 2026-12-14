import Mathlib
import E2.Blocks

/-!
# Paper v22: two elementary barrier statements

* Proposition 10.29 `prop:barriers-l1level` (`ℓ¹` level of a small set): `l1_level`.
* Lemma 10.31 `lem:barriers-mersenne` (no uniform bound for subgroups of logarithmic size):
  `mersenne_subgroup`.
Both are kernel proofs.
-/
namespace Erdos10.E2.Elementary

open Finset Real

/-! ## Proposition 10.29 -/

/-- `A_d = #{a ∈ A : d ∣ a}`. -/
def Ad (A : Finset ℕ) (d : ℕ) : ℕ := (A.filter (fun a => d ∣ a)).card

/-- `Σ_{a < d ≤ D} 1/d ≥ log(D/a) − 1` for `1 ≤ a < D`. -/
theorem harmonic_tail (a D : ℕ) (ha : 1 ≤ a) (haD : a < D) :
    Real.log ((D : ℝ) / a) - 1 ≤ ∑ d ∈ Ioc a D, (1 : ℝ) / d := by
  have hsplit : ∑ d ∈ Ioc 0 a, (1 : ℝ) / d + ∑ d ∈ Ioc a D, (1 : ℝ) / d =
      ∑ d ∈ Ioc 0 D, (1 : ℝ) / d := Finset.sum_Ioc_consecutive _ (Nat.zero_le a) haD.le
  have hH : ∀ n : ℕ, ((harmonic n : ℚ) : ℝ) = ∑ d ∈ Ioc 0 n, (1 : ℝ) / d := by
    intro n
    have hI : Icc 1 n = Ioc 0 n := by ext x; simp; omega
    rw [harmonic_eq_sum_Icc, hI]
    push_cast
    simp [one_div]
  have h1 := log_add_one_le_harmonic D
  have h2 := harmonic_le_one_add_log a
  rw [hH] at h1 h2
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le a) haD)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h3 : Real.log D ≤ Real.log ((D + 1 : ℕ) : ℝ) := by
    apply Real.log_le_log hD0; push_cast; linarith
  rw [Real.log_div hD0.ne' ha0.ne']
  linarith

/-- **Proposition 10.29.** For every finite set `A` of positive integers and `D > 2|A|`:
`Σ_{2|A| < d ≤ D} |A_d − |A|/d| ≥ |A| (log(D / 2|A|) − 1)`. -/
theorem l1_level (A : Finset ℕ) (D : ℕ) (hD : 2 * A.card < D) :
    (A.card : ℝ) * (Real.log ((D : ℝ) / (2 * A.card)) - 1) ≤
      ∑ d ∈ Ioc (2 * A.card) D, |(Ad A d : ℝ) - A.card / d| := by
  rcases Nat.eq_zero_or_pos A.card with h0 | hpos
  · rw [h0]; simp only [Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hterm : ∀ d ∈ Ioc (2 * A.card) D, (A.card : ℝ) / d ≤ |(Ad A d : ℝ) - A.card / d| := by
    intro d hd
    rw [Finset.mem_Ioc] at hd
    have hdpos : (0 : ℝ) < d := by exact_mod_cast (lt_of_le_of_lt (Nat.zero_le _) hd.1)
    have hsmall : (A.card : ℝ) / d < 1 / 2 := by
      rw [div_lt_iff₀ hdpos]
      have : ((2 * A.card : ℕ) : ℝ) < d := by exact_mod_cast hd.1
      push_cast at this
      linarith
    rcases Nat.eq_zero_or_pos (Ad A d) with hz | hp
    · rw [hz, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]
    · have h1 : (1 : ℝ) ≤ Ad A d := by exact_mod_cast hp
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hsum := Finset.sum_le_sum hterm
  have hrewrite : ∑ d ∈ Ioc (2 * A.card) D, (A.card : ℝ) / d =
      A.card * ∑ d ∈ Ioc (2 * A.card) D, (1 : ℝ) / d := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro d _; ring
  have hh := harmonic_tail (2 * A.card) D (by omega) hD
  have hc : (0 : ℝ) ≤ A.card := by positivity
  push_cast at hh
  calc (A.card : ℝ) * (Real.log ((D : ℝ) / (2 * A.card)) - 1)
      ≤ A.card * ∑ d ∈ Ioc (2 * A.card) D, (1 : ℝ) / d := mul_le_mul_of_nonneg_left hh hc
    _ = ∑ d ∈ Ioc (2 * A.card) D, (A.card : ℝ) / d := hrewrite.symm
    _ ≤ _ := hsum

/-! ## Lemma 10.31 -/

theorem order_two_mersenne (t : ℕ) (ht : 2 ≤ t) : orderOf (2 : ZMod (2 ^ t - 1)) = t := by
  have hq : 1 < 2 ^ t - 1 := by
    have : 4 ≤ 2 ^ t := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have hpow : (2 : ZMod (2 ^ t - 1)) ^ t = 1 := by
    have h : ((2 ^ t : ℕ) : ZMod (2 ^ t - 1)) = ((2 ^ t - 1 + 1 : ℕ) : ZMod (2 ^ t - 1)) := by
      congr 1; have : 1 ≤ 2 ^ t := Nat.one_le_two_pow; omega
    push_cast at h
    rw [h, ZMod.natCast_self, zero_add]
  rw [orderOf_eq_iff (by omega)]
  refine ⟨hpow, ?_⟩
  intro j hj hj0 heq
  have hlt : 2 ^ j < 2 ^ t - 1 := by
    have : 2 ^ j < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hj
    have h2 : 2 * 2 ^ j ≤ 2 ^ t := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hj
    have : 2 ≤ 2 ^ j := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
    omega
  have h1 : ((2 ^ j : ℕ) : ZMod (2 ^ t - 1)) = ((1 : ℕ) : ZMod (2 ^ t - 1)) := by
    push_cast; exact heq
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq] at h1
  have : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj0
  omega

theorem ee_re (x : ℝ) : (Erdos10.E2.Blocks.ee x).re = Real.cos (2 * π * x) := by
  unfold Erdos10.E2.Blocks.ee
  have : (2 * π * Complex.I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_re]

/-- **Lemma 10.31.** For `t ≥ 7` and `q = 2^t − 1`, `⟨2⟩ ⊆ (ℤ/q)^*` has `t` elements and
`Re Σ_{j<t} e(2^j/q) ≥ t − 4.42` (`e(x) = exp(2πix)`). -/
theorem mersenne_subgroup (t : ℕ) (ht : 7 ≤ t) :
    orderOf (2 : ZMod (2 ^ t - 1)) = t ∧
    (t : ℝ) - 4.42 ≤
      (∑ j ∈ range t, Erdos10.E2.Blocks.ee ((2 : ℝ) ^ j / ((2 : ℝ) ^ t - 1))).re := by
  refine ⟨order_two_mersenne t (by omega), ?_⟩
  rw [Complex.re_sum]
  simp_rw [ee_re]
  set X : ℝ := (2 : ℝ) ^ t with hXdef
  have hX : (128 : ℝ) ≤ X := by
    have : (2 : ℝ) ^ 7 ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
    norm_num at this; linarith
  have hq : (0 : ℝ) < X - 1 := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = n + 2 := ⟨t - 2, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hlow : ∀ j ∈ range n, 1 - (2 * π * ((2 : ℝ) ^ j / (X - 1))) ^ 2 / 2 ≤
      Real.cos (2 * π * ((2 : ℝ) ^ j / (X - 1))) := fun j _ => Real.one_sub_sq_div_two_le_cos
  have hs := Finset.sum_le_sum hlow
  have hgeom : ∑ j ∈ range n, (1 - (2 * π * ((2 : ℝ) ^ j / (X - 1))) ^ 2 / 2) =
      n - 2 * π ^ 2 / (X - 1) ^ 2 * (((4 : ℝ) ^ n - 1) / 3) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hg : ∑ j ∈ range n, (4 : ℝ) ^ j = ((4 : ℝ) ^ n - 1) / 3 := by
      rw [geom_sum_eq (by norm_num : (4 : ℝ) ≠ 1)]; norm_num
    rw [← hg, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
    field_simp
  have hc1 := Real.neg_one_le_cos (2 * π * ((2 : ℝ) ^ n / (X - 1)))
  have hc2 := Real.neg_one_le_cos (2 * π * ((2 : ℝ) ^ (n + 1) / (X - 1)))
  -- the geometric error is at most 0.42
  have h4n : (4 : ℝ) ^ n = X ^ 2 / 16 := by
    rw [hXdef, ← pow_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul,
      show (n + 2) * 2 = 2 * n + 4 by ring, pow_add]
    norm_num
  have hpi : π < 3.1416 := Real.pi_lt_d4
  have hpi0 : 0 < π := Real.pi_pos
  have herr : 2 * π ^ 2 / (X - 1) ^ 2 * (((4 : ℝ) ^ n - 1) / 3) ≤ 0.42 := by
    rw [h4n]
    have hq2 : 0 < (X - 1) ^ 2 := by positivity
    rw [show 2 * π ^ 2 / (X - 1) ^ 2 * ((X ^ 2 / 16 - 1) / 3) =
        (2 * π ^ 2 * (X ^ 2 / 16 - 1)) / (3 * (X - 1) ^ 2) by field_simp]
    rw [div_le_iff₀ (by positivity)]
    have hpi2 : π ^ 2 ≤ 9.8697 := by nlinarith
    have hXm : (127 / 128 : ℝ) * X ≤ X - 1 := by linarith
    have hXm2 : ((127 / 128 : ℝ) * X) ^ 2 ≤ (X - 1) ^ 2 := by
      apply pow_le_pow_left₀ (by positivity) hXm
    nlinarith [sq_nonneg X]
  push_cast
  linarith

end Erdos10.E2.Elementary
