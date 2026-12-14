import Mathlib

/-!
# E7 / rem:barriers-thin (a): the minor-arc point `α = 2^{−m}` (referee-corrected form)

Paper v22, Remark `rem:barriers-thin` (a), F1 phase 4 P4.1 with the referee's correction:
for `U(α) = Σ_{a=1}^{L} e(2^a α)` and `α = 2^{−m}` with `1 ≤ m ≤ L`,
`U(2^{−m}) = (L − m + 1) + Σ_{a<m} e(2^{a−m})` and `|U(2^{−m})| ≥ L − 2π`; hence
`|G| = |U|^k ≥ L^k (1 − 2πk/L)` (the paper's `|G| ≥ N(1 − O(k/L))`, `N = L^k`).
(The paper's `L − O(1)`; the constant `2π` is the report's.) Tier T1, kernel.
That `α = 2^{−m}` is a minor-arc point for `2^m ∈ [X^{1/2}, X^{3/4})` is the definition of the
arcs (denominator `2^m > X^{1/4}`) and is not formalized.
-/

open Finset Complex BigOperators

namespace E7.MinorArc

/-- `e(x) = exp(2πix)` -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

/-- `U(α) = Σ_{a=1}^{L} e(2^a α)` -/
noncomputable def U (L : ℕ) (α : ℝ) : ℂ := ∑ a ∈ Icc 1 L, ee ((2:ℝ) ^ a * α)

lemma ee_nat (n : ℕ) : ee n = 1 := by
  unfold ee
  have : (2 * ↑Real.pi * Complex.I * ((n : ℝ) : ℂ)) = n * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_nat_mul_two_pi_mul_I]

lemma norm_ee_sub_one (x : ℝ) : ‖ee x - 1‖ ≤ 2 * Real.pi * |x| := by
  unfold ee
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  have e : Complex.I * ((2 * Real.pi * x : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (x : ℂ) := by
    push_cast; ring
  rw [e] at h
  calc ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑x) - 1‖ ≤ ‖(2 * Real.pi * x : ℝ)‖ := h
    _ = 2 * Real.pi * |x| := by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos Real.pi_pos]; norm_num

/-- the terms with `a ≥ m` are exactly `1` -/
lemma term_ge {m a : ℕ} (h : m ≤ a) : ee ((2:ℝ) ^ a * (1 / 2 ^ m)) = 1 := by
  have : (2:ℝ) ^ a * (1 / 2 ^ m) = ((2 ^ (a - m) : ℕ) : ℝ) := by
    rw [show a = (a - m) + m by omega, pow_add]
    push_cast
    field_simp
    rw [show a - m + m - m = a - m by omega]
  rw [this, ee_nat]

/-- **The minor-arc point.** For `1 ≤ m ≤ L`: `|U(2^{−m})| ≥ L − 2π`. -/
theorem norm_U_ge (L m : ℕ) : (L : ℝ) - 2 * Real.pi ≤ ‖U L (1 / 2 ^ m)‖ := by
  -- `U − L = Σ (e_a − 1)`
  have hdiff : U L (1 / 2 ^ m) - L = ∑ a ∈ Icc 1 L, (ee ((2:ℝ) ^ a * (1 / 2 ^ m)) - 1) := by
    unfold U
    rw [Finset.sum_sub_distrib]
    simp [Nat.card_Icc]
  -- each term is `0` for `a ≥ m` and at most `2π·2^a/2^m` otherwise
  have hterm : ∀ a ∈ Icc 1 L, ‖ee ((2:ℝ) ^ a * (1 / 2 ^ m)) - 1‖ ≤
      if m ≤ a then 0 else 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m := by
    intro a _
    split_ifs with h
    · rw [term_ge h]; simp
    · have := norm_ee_sub_one ((2:ℝ) ^ a * (1 / 2 ^ m))
      rw [abs_of_nonneg (by positivity)] at this
      calc _ ≤ 2 * Real.pi * ((2:ℝ) ^ a * (1 / 2 ^ m)) := this
        _ = 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m := by ring
  have hsum : ∑ a ∈ Icc 1 L, (if m ≤ a then (0:ℝ) else 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m) ≤
      2 * Real.pi := by
    have h1 : ∑ a ∈ Icc 1 L, (if m ≤ a then (0:ℝ) else 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m) ≤
        ∑ a ∈ range m, 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m := by
      have e : ∑ a ∈ Icc 1 L, (if m ≤ a then (0:ℝ) else 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m) =
          ∑ a ∈ (Icc 1 L).filter (fun a => a < m), 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : m ≤ a
        · simp [h, not_lt.mpr h]
        · simp [h, lt_of_not_ge h]
      rw [e]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro a ha
        simp only [mem_filter] at ha
        exact mem_range.mpr ha.2
      · intro a _ _; positivity
    have h2 : ∑ a ∈ range m, 2 * Real.pi * (2:ℝ) ^ a / 2 ^ m = 2 * Real.pi * ((2 ^ m - 1) / 2 ^ m) := by
      rw [← Finset.sum_div, ← Finset.mul_sum]
      have : ∑ a ∈ range m, (2:ℝ) ^ a = 2 ^ m - 1 := by
        have := geom_sum_eq (show (2:ℝ) ≠ 1 by norm_num) m
        rw [this]; ring
      rw [this]; ring
    have h3 : ((2:ℝ) ^ m - 1) / 2 ^ m ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    have := Real.pi_pos
    nlinarith
  have hnorm : ‖U L (1 / 2 ^ m) - L‖ ≤ 2 * Real.pi := by
    rw [hdiff]
    exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans hsum)
  have := norm_sub_norm_le (L : ℂ) (L - U L (1 / 2 ^ m))
  rw [norm_sub_rev] at hnorm
  simp only [sub_sub_cancel] at this
  rw [Complex.norm_natCast] at this
  linarith

/-- the paper's `|G| ≥ N(1 − O(k/L))`: `|U(2^{−m})|^k ≥ L^k·(1 − 2πk/L)` for `2π ≤ L` -/
theorem norm_G_ge (L m k : ℕ) (hL : 2 * Real.pi ≤ L) :
    (L : ℝ) ^ k * (1 - 2 * Real.pi * k / L) ≤ ‖U L (1 / 2 ^ m)‖ ^ k := by
  have hU := norm_U_ge L m
  have hLpos : (0:ℝ) < L := lt_of_lt_of_le (by positivity) hL
  have hx0 : 0 ≤ 2 * Real.pi / L := by positivity
  have hx1 : 2 * Real.pi / L ≤ 1 := by rw [div_le_one hLpos]; exact hL
  -- Bernoulli: (1 − x)^k ≥ 1 − kx
  have hb : 1 - k * (2 * Real.pi / L) ≤ (1 - 2 * Real.pi / L) ^ k := by
    have := one_add_mul_le_pow (a := -(2 * Real.pi / L)) (by linarith) k
    have e1 : (1 : ℝ) + k * -(2 * Real.pi / L) = 1 - k * (2 * Real.pi / L) := by ring
    have e2 : (1 : ℝ) + -(2 * Real.pi / L) = 1 - 2 * Real.pi / L := by ring
    rw [e1, e2] at this; exact this
  have hbase : (L : ℝ) * (1 - 2 * Real.pi / L) ≤ ‖U L (1 / 2 ^ m)‖ := by
    have : (L : ℝ) * (1 - 2 * Real.pi / L) = L - 2 * Real.pi := by field_simp
    rw [this]; exact hU
  have hnn : 0 ≤ (L : ℝ) * (1 - 2 * Real.pi / L) := by
    apply mul_nonneg hLpos.le; linarith
  calc (L : ℝ) ^ k * (1 - 2 * Real.pi * k / L) = (L : ℝ) ^ k * (1 - k * (2 * Real.pi / L)) := by ring
    _ ≤ (L : ℝ) ^ k * (1 - 2 * Real.pi / L) ^ k := by
        apply mul_le_mul_of_nonneg_left hb (by positivity)
    _ = ((L : ℝ) * (1 - 2 * Real.pi / L)) ^ k := by rw [mul_pow]
    _ ≤ ‖U L (1 / 2 ^ m)‖ ^ k := pow_le_pow_left₀ hnn hbase k

end E7.MinorArc
