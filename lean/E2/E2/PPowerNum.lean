import Mathlib

/-!
# Theorem 9.7: the real-number estimates behind the union bounds

* `g1_anti`: `x ↦ (1 + log x)/x` is antitone on `[1, ∞)`;
* `g2_anti`: `x ↦ 1/(x^{1/3} log(2x+1))` is antitone on `[1, ∞)`;
* `geom_tail`, `arith_geom_tail`: partial sums of `x^a` and `a·x^a` over `a ≥ a₀`;
* numeric constants (`log 2`, `log 5`, `log 11`, …, `5^{−1/3}`, `3^{−1/3}`) by integer comparisons.
Kernel proofs.
-/

open Real Finset

namespace Erdos10.E2.PPower

theorem g1_anti (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : (1 + log y) / y ≤ (1 + log x) / x := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  rw [div_le_div_iff₀ hy0 hx0]
  have h1 : log (y / x) ≤ y / x - 1 := log_le_sub_one_of_pos (by positivity)
  rw [log_div hy0.ne' hx0.ne'] at h1
  have h2 : 0 ≤ log x := log_nonneg hx
  have h3 : x * (log y - log x) ≤ y - x := by
    have := mul_le_mul_of_nonneg_left h1 hx0.le
    calc x * (log y - log x) ≤ x * (y / x - 1) := this
      _ = y - x := by field_simp
  nlinarith

theorem g2_anti (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) :
    1 / (y ^ ((1 : ℝ) / 3) * log (2 * y + 1)) ≤ 1 / (x ^ ((1 : ℝ) / 3) * log (2 * x + 1)) := by
  have hx0 : 0 < x := by linarith
  have hl : 0 < log (2 * x + 1) := log_pos (by linarith)
  apply one_div_le_one_div_of_le (mul_pos (rpow_pos_of_pos hx0 _) hl)
  apply mul_le_mul (rpow_le_rpow hx0.le hxy (by norm_num))
    (log_le_log (by linarith) (by linarith)) hl.le (rpow_nonneg (by linarith) _)

/-- `Σ_{a ∈ [a₀, A)} x^a ≤ x^{a₀}/(1 − x)`. -/
theorem geom_tail (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (a0 A : ℕ) :
    ∑ a ∈ Ico a0 A, x ^ a ≤ x ^ a0 / (1 - x) := by
  rcases le_or_gt A a0 with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]; positivity
  · rw [geom_sum_Ico' (by linarith) h.le]
    rw [div_le_div_iff_of_pos_right (by linarith)]
    have : 0 ≤ x ^ A := pow_nonneg hx0 A
    linarith

/-- `Σ_{a ∈ [a₀, A)} a x^a ≤ x/(1−x)² − Σ_{a < a₀} a x^a`. -/
theorem arith_geom_tail (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (a0 A : ℕ) :
    ∑ a ∈ Ico a0 A, (a : ℝ) * x ^ a ≤ x / (1 - x) ^ 2 - ∑ a ∈ range a0, (a : ℝ) * x ^ a := by
  have hs : Summable (fun a : ℕ => (a : ℝ) * x ^ a) := by
    have := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x) (by rw [norm_of_nonneg hx0]; exact hx1)
    simpa using this
  have htsum : ∑' a : ℕ, (a : ℝ) * x ^ a = x / (1 - x) ^ 2 :=
    tsum_coe_mul_geometric_of_norm_lt_one (by rw [norm_of_nonneg hx0]; exact hx1)
  have hnn : ∀ a : ℕ, 0 ≤ (a : ℝ) * x ^ a := fun a => by positivity
  rcases le_or_gt A a0 with h | h
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty, ← htsum]
    linarith [hs.sum_le_tsum (range a0) (fun a _ => hnn a)]
  · have hsplit : ∑ a ∈ range A, (a : ℝ) * x ^ a =
        ∑ a ∈ range a0, (a : ℝ) * x ^ a + ∑ a ∈ Ico a0 A, (a : ℝ) * x ^ a := by
      rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le a0) h.le,
        Finset.range_eq_Ico]
    have := hs.sum_le_tsum (range A) (fun a _ => hnn a)
    rw [hsplit, htsum] at this
    linarith

/-! ## Numeric constants -/

theorem log_two_lt : log 2 < 0.6932 := by have := log_two_lt_d9; linarith
theorem log_two_gt : 0.6931 < log 2 := by have := log_two_gt_d9; linarith

/-- `log b ≥ (m/k) log 2` from `2^m ≤ b^k`. -/
theorem log_ge_of_pow (b : ℝ) (hb : 0 < b) (m k : ℕ) (hk : 0 < k) (h : (2 : ℝ) ^ m ≤ b ^ k) :
    (m : ℝ) / k * log 2 ≤ log b := by
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, div_le_iff₀ hk']
  linarith

/-- `log b ≤ (m/k) log 2` from `b^k ≤ 2^m`. -/
theorem log_le_of_pow (b : ℝ) (hb : 0 < b) (m k : ℕ) (hk : 0 < k) (h : b ^ k ≤ (2 : ℝ) ^ m) :
    log b ≤ (m : ℝ) / k * log 2 := by
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_mul_eq_mul_div, le_div_iff₀ hk']
  linarith

end Erdos10.E2.PPower
