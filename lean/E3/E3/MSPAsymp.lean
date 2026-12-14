import E3.MSPMeans

/-!
# Theorem 10.31 (MS♮), piece P_c: asymptotic and product estimates
-/

namespace E3

namespace MSP

open Finset Real E3.MS

/-- `A (log H)^k ≤ exp((log H)^{c'})` for large `H`. -/
lemma log_pow_le_Z1 (c' A : ℝ) (k : ℕ) (hc : 0 < c') (hA : 0 < A) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → A * Real.log H ^ k ≤ Z1 c' H := by
  set n : ℕ := ⌈((k : ℝ) + 1) / c'⌉₊ with hn
  set x₀ : ℝ := max 1 (A * (n.factorial : ℝ)) with hx₀
  refine ⟨Real.exp x₀ + 1, fun H hH => ?_⟩
  have hH0 : (0 : ℝ) < H := lt_of_lt_of_le (by positivity) hH
  have hx : x₀ ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH0]; linarith
  set x := Real.log H
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hxA : A * (n.factorial : ℝ) ≤ x := le_trans (le_max_right _ _) hx
  unfold Z1
  have hy0 : 0 ≤ x ^ c' := by positivity
  have h1 := Real.pow_div_factorial_le_exp (x ^ c') hy0 n
  have h2 : x ^ (k + 1) ≤ (x ^ c') ^ n := by
    rw [← Real.rpow_natCast (x ^ c'), ← Real.rpow_mul (by linarith), ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hx1
    have : ((k : ℝ) + 1) / c' ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ hc] at this
    push_cast; linarith
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h3 : A * x ^ k ≤ x ^ (k + 1) / n.factorial := by
    rw [le_div_iff₀ hfac, pow_succ]
    have : 0 ≤ x ^ k := by positivity
    nlinarith
  calc A * x ^ k ≤ x ^ (k + 1) / n.factorial := h3
    _ ≤ (x ^ c') ^ n / n.factorial := div_le_div_of_nonneg_right h2 hfac.le
    _ ≤ Real.exp (x ^ c') := h1

/-- Middle supports have small reciprocal mass. -/
lemma recip_small (c' a : ℝ) (hc' : 0 < c') (ha : 0 < a) (ε₀ : ℝ) (hε₀ : 0 < ε₀) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ S : Finset ℕ, (∀ q ∈ S, Z1 c' H < q) →
      (∏ q ∈ S, (q : ℝ)) ≤ (H : ℝ) ^ a → ∑ q ∈ S, 1 / (q : ℝ) ≤ ε₀ := by
  obtain ⟨H₁, hH₁⟩ := log_pow_le_Z1 c' (a / ε₀) 1 hc' (by positivity)
  refine ⟨max H₁ 3, fun H hH S hS hprod => ?_⟩
  have hH3 : (3 : ℝ) ≤ H := le_trans (le_max_right _ _) hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hlogH : 1 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hH0]; have := Real.exp_one_lt_d9; linarith
  have hZ1 : Real.exp 1 ≤ Z1 c' H := by
    unfold Z1; apply Real.exp_le_exp.2; exact Real.one_le_rpow hlogH hc'.le
  have hZ0 : 0 < Z1 c' H := lt_of_lt_of_le (Real.exp_pos 1) hZ1
  have hlogZ : 1 ≤ Real.log (Z1 c' H) := by
    rw [Real.le_log_iff_exp_le hZ0]; exact hZ1
  -- |S| ≤ a log H
  have hcard : (S.card : ℝ) ≤ a * Real.log H := by
    have h1 : (Z1 c' H) ^ S.card ≤ ∏ q ∈ S, (q : ℝ) := by
      rw [← prod_const]; exact Finset.prod_le_prod₀ (fun _ _ => hZ0.le) (fun q hq => (hS q hq).le)
    have h2 := Real.log_le_log (by positivity) (h1.trans hprod)
    rw [Real.log_pow, Real.log_rpow hH0] at h2
    have : (S.card : ℝ) ≤ S.card * Real.log (Z1 c' H) := by
      have := Nat.cast_nonneg (α := ℝ) S.card; nlinarith
    linarith
  have hsum : ∑ q ∈ S, 1 / (q : ℝ) ≤ S.card / Z1 c' H := by
    rw [div_eq_mul_one_div, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum; intro q hq
    exact one_div_le_one_div_of_le hZ0 (hS q hq).le
  have hbig := hH₁ H (le_trans (le_max_left _ _) hH)
  rw [pow_one] at hbig
  refine hsum.trans ?_
  rw [div_le_iff₀ hZ0]
  calc (S.card : ℝ) ≤ a * Real.log H := hcard
    _ = ε₀ * (a / ε₀ * Real.log H) := by field_simp
    _ ≤ ε₀ * Z1 c' H := mul_le_mul_of_nonneg_left hbig hε₀.le

/-- `∏ (1 + x_i) ≤ 1 + 2 ∑ x_i` when `∑ x_i ≤ 1/2`. -/
lemma prod_one_add_le (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i) (hs : ∑ i ∈ S, f i ≤ 1 / 2) :
    ∏ i ∈ S, (1 + f i) ≤ 1 + 2 * ∑ i ∈ S, f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    rw [sum_insert ha] at hs
    have hfa := hf a (mem_insert_self a S)
    have hfS : ∀ i ∈ S, 0 ≤ f i := fun i hi => hf i (mem_insert_of_mem hi)
    have hS0 : 0 ≤ ∑ i ∈ S, f i := sum_nonneg hfS
    have ih' := ih hfS (by linarith)
    calc (1 + f a) * ∏ i ∈ S, (1 + f i) ≤ (1 + f a) * (1 + 2 * ∑ i ∈ S, f i) :=
          mul_le_mul_of_nonneg_left ih' (by linarith)
      _ ≤ 1 + 2 * (f a + ∑ i ∈ S, f i) := by nlinarith

/-- `∏ (1 - x_i) ≥ 1 - ∑ x_i` for `x_i ∈ [0, 1]`. -/
lemma prod_one_sub_ge (S : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1) :
    1 - ∑ i ∈ S, f i ≤ ∏ i ∈ S, (1 - f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [prod_insert ha, sum_insert ha]
    have hfa := hf a (mem_insert_self a S)
    have hfS : ∀ i ∈ S, 0 ≤ f i ∧ f i ≤ 1 := fun i hi => hf i (mem_insert_of_mem hi)
    have ih' := ih hfS
    have hP0 : 0 ≤ ∏ i ∈ S, (1 - f i) := prod_nonneg (fun i hi => by linarith [(hfS i hi).2])
    have hP1 : ∏ i ∈ S, (1 - f i) ≤ 1 := prod_le_one₀ (fun i hi => by linarith [(hfS i hi).2])
      (fun i hi => by linarith [(hfS i hi).1])
    nlinarith

lemma pS_eq (S : Finset ℕ) : pS S = ∏ q ∈ S, (1 / (q : ℝ)) := rfl

/-- `∏ (1/q + C/q²) ≤ p_S (1 + 2C∑1/q)`. -/
lemma prod_hi_le (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) (hS : ∀ q ∈ S, 0 < q)
    (hs : C * ∑ q ∈ S, 1 / (q : ℝ) ≤ 1 / 2) :
    ∏ q ∈ S, (1 / (q : ℝ) + C / (q : ℝ) ^ 2) ≤ pS S * (1 + 2 * (C * ∑ q ∈ S, 1 / (q : ℝ))) := by
  have e : ∀ q ∈ S, 1 / (q : ℝ) + C / (q : ℝ) ^ 2 = (1 / (q : ℝ)) * (1 + C * (1 / (q : ℝ))) := by
    intro q hq
    have : (0 : ℝ) < q := by exact_mod_cast hS q hq
    field_simp
  rw [prod_congr rfl e, prod_mul_distrib, pS_eq]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun q hq => by
    have : (0 : ℝ) < q := by exact_mod_cast hS q hq
    positivity))
  have h := prod_one_add_le S (fun q => C * (1 / (q : ℝ))) (fun q hq => by
    have : (0 : ℝ) < q := by exact_mod_cast hS q hq
    positivity) (by rw [← mul_sum]; exact hs)
  rw [← mul_sum] at h
  exact h

/-- `∏ (1/q - C/q²) ≥ p_S (1 - C∑1/q)`. -/
lemma prod_lo_ge (S : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) (hS : ∀ q ∈ S, 0 < q) (hCq : ∀ q ∈ S, C ≤ (q : ℝ)) :
    pS S * (1 - C * ∑ q ∈ S, 1 / (q : ℝ)) ≤ ∏ q ∈ S, (1 / (q : ℝ) - C / (q : ℝ) ^ 2) := by
  have e : ∀ q ∈ S, 1 / (q : ℝ) - C / (q : ℝ) ^ 2 = (1 / (q : ℝ)) * (1 - C * (1 / (q : ℝ))) := by
    intro q hq
    have : (0 : ℝ) < q := by exact_mod_cast hS q hq
    field_simp
  rw [prod_congr rfl e, prod_mul_distrib, pS_eq]
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun q hq => by
    have : (0 : ℝ) < q := by exact_mod_cast hS q hq
    positivity))
  have h := prod_one_sub_ge S (fun q => C * (1 / (q : ℝ))) (fun q hq => by
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hS q hq
    refine ⟨by positivity, ?_⟩
    rw [mul_one_div, div_le_one hq0]; exact hCq q hq)
  rw [← mul_sum] at h
  exact h

lemma pS_nonneg (S : Finset ℕ) : 0 ≤ pS S := prod_nonneg (fun q _ => by positivity)

lemma pS_union (A B : Finset ℕ) (h : Disjoint A B) : pS (A ∪ B) = pS A * pS B := by
  unfold pS; rw [prod_union h]

end MSP

end E3
