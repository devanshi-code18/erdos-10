import E6.Delta10.TailNum

/-!
# The far tail: dyadic blocks `(2^s, 2^{s+1}]`, `s ≥ 81`

For every block, `bin_deltaTerm` with `b = 2s - 4` and `k = s + 1`, the bounds `R(k) ≤ 2k + 1` and
`D_K(b) ≤ c_K b^K` give `≤ (2s+3)(4 + 10π/32) c_10 / (2s-4)^10`; these are summed by telescoping
with `16/x^9 ≤ 1/(x-2)^8 - 1/x^8`.
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

lemma op_odd (j : ℕ) : Odd (op j) := (op_spec j).1.odd_of_ne_two (op_spec j).2

lemma op_ge (j : ℕ) : 2 * j + 3 ≤ op j := by
  induction j with
  | zero => exact three_le_op 0
  | succ j ih =>
    have h1 : op j < op (j + 1) := op_strictMono (Nat.lt_succ_self j)
    obtain ⟨a, ha⟩ := op_odd j
    obtain ⟨c, hc⟩ := op_odd (j + 1)
    omega

lemma Rk_le (k : ℕ) : Rk k ≤ 2 * k + 1 := by
  induction k with
  | zero => simp [Rk]
  | succ k ih =>
    unfold Rk at *
    rw [prod_range_succ]
    have hp : (2 * k + 3 : ℝ) ≤ op k := by exact_mod_cast op_ge k
    have hf : ((op k : ℝ) / ((op k : ℝ) - 1)) ^ 2 ≤ (2 * k + 3) / (2 * k + 1) := by
      have h1 : (op k : ℝ) / ((op k : ℝ) - 1) ≤ (2 * k + 3) / (2 * k + 2) := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; nlinarith
      have h2 : ((2 * k + 3 : ℝ) / (2 * k + 2)) ^ 2 ≤ (2 * k + 3) / (2 * k + 1) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      calc ((op k : ℝ) / ((op k : ℝ) - 1)) ^ 2 ≤ ((2 * k + 3 : ℝ) / (2 * k + 2)) ^ 2 :=
            pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) h1 2
        _ ≤ _ := h2
    have h0 : 0 ≤ ∏ j ∈ range k, ((op j : ℝ) / ((op j : ℝ) - 1)) ^ 2 :=
      prod_nonneg (fun _ _ => sq_nonneg _)
    have hf0 : 0 ≤ ((op k : ℝ) / ((op k : ℝ) - 1)) ^ 2 := sq_nonneg _
    calc (∏ j ∈ range k, ((op j : ℝ) / ((op j : ℝ) - 1)) ^ 2) * ((op k : ℝ) / ((op k : ℝ) - 1)) ^ 2
        ≤ (2 * k + 1) * ((2 * k + 3) / (2 * k + 1)) := mul_le_mul ih hf hf0 (by positivity)
      _ = 2 * ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; field_simp; ring

lemma prod_op_ge (k : ℕ) : 3 ^ k ≤ ∏ j ∈ range k, op j := by
  calc 3 ^ k = ∏ _j ∈ range k, 3 := by simp
    _ ≤ ∏ j ∈ range k, op j := prod_le_prod' (fun j _ => three_le_op j)

/-- The bound for one far block. -/
theorem far_block (s : ℕ) (hs : 3 ≤ s) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm 10 e
      ≤ (2 * s + 3) * (4 + 31416 / 10000 * 10 / 32) * cmax 10 / ((2 * s - 4 : ℕ) : ℝ) ^ 10 := by
  set b := 2 * s - 4 with hbdef
  have hb : 0 < b := by omega
  have hk : 2 ^ (s + 1) < ∏ j ∈ range (s + 1 + 1), op j := by
    calc 2 ^ (s + 1) < 3 ^ (s + 1 + 1) := by
          calc 2 ^ (s + 1) < 3 ^ (s + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
            _ ≤ 3 ^ (s + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := prod_op_ge _
  refine (bin_deltaTerm 10 b s (s + 1) hb hk).trans ?_
  have hR := Rk_le (s + 1)
  have hD : (DK 10 b : ℝ) ≤ cmax 10 * (b : ℝ) ^ 10 := by exact_mod_cast DK_le 10 b
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hN : ((10 * 2 ^ (b - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * s) / 32 * 10 := by
    have : b - 1 + 5 = 2 * s := by omega
    have h2 : (2 : ℝ) ^ (2 * s) = 2 ^ (b - 1) * 32 := by
      rw [← this, pow_add]; norm_num
    push_cast; rw [h2]; ring
  have h4 : ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm]
  rw [hN, h4]
  have hpi : π ≤ 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have h2s : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
  -- `(4·4^s + π 10·4^s/32)/4^s = 4 + 10π/32`
  have hmid : (4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * 10)) / (2 : ℝ) ^ (2 * s)
      = 4 + π * 10 / 32 := by field_simp
  have hDb : (DK 10 b : ℝ) / (b : ℝ) ^ (2 * 10) ≤ cmax 10 / (b : ℝ) ^ 10 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (DK 10 b : ℝ) * (b : ℝ) ^ 10 ≤ cmax 10 * (b : ℝ) ^ 10 * (b : ℝ) ^ 10 :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = cmax 10 * (b : ℝ) ^ (2 * 10) := by ring
  have hRs : Rk (s + 1) ≤ 2 * s + 3 := by push_cast at hR; linarith
  have hR0 := Rk_nonneg (s + 1)
  have hc0 : (0 : ℝ) ≤ cmax 10 := by positivity
  calc Rk (s + 1) / (2 : ℝ) ^ (2 * s) *
        ((4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * 10)) * ((DK 10 b : ℝ) / (b : ℝ) ^ (2 * 10)))
      = Rk (s + 1) * ((4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * 10)) / (2 : ℝ) ^ (2 * s)) *
          ((DK 10 b : ℝ) / (b : ℝ) ^ (2 * 10)) := by ring
    _ = Rk (s + 1) * (4 + π * 10 / 32) * ((DK 10 b : ℝ) / (b : ℝ) ^ (2 * 10)) := by rw [hmid]
    _ ≤ (2 * s + 3) * (4 + 31416 / 10000 * 10 / 32) * (cmax 10 / (b : ℝ) ^ 10) := by
        apply mul_le_mul (mul_le_mul hRs (by linarith) (by positivity) (by positivity)) hDb
          (by positivity) (by positivity)
    _ = _ := by ring

/-- `16/x^9 ≤ 1/(x-2)^8 - 1/x^8` for `x ≥ 3`. -/
lemma telescope_ineq (x : ℝ) (hx : 3 ≤ x) : 16 / x ^ 9 ≤ 1 / (x - 2) ^ 8 - 1 / x ^ 8 := by
  set y := x - 2 with hy
  have hy1 : 1 ≤ y := by linarith
  have hxy : x = y + 2 := by linarith
  have hpoly : 16 * y ^ 7 ≤ x ^ 8 - y ^ 8 := by
    rw [hxy]; ring_nf; nlinarith [pow_pos (show (0:ℝ) < y by linarith) 2,
      pow_pos (show (0:ℝ) < y by linarith) 3, pow_pos (show (0:ℝ) < y by linarith) 4,
      pow_pos (show (0:ℝ) < y by linarith) 5, pow_pos (show (0:ℝ) < y by linarith) 6]
  have hy0 : 0 < y := by linarith
  have hx0 : 0 < x := by linarith
  rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have : 16 * ((y) ^ 8 * x ^ 8) ≤ (1 * x ^ 8 - (y) ^ 8 * 1) * x ^ 9 := by
    have h1 : 16 * y ^ 8 ≤ x * (x ^ 8 - y ^ 8) := by
      calc 16 * y ^ 8 = y * (16 * y ^ 7) := by ring
        _ ≤ x * (x ^ 8 - y ^ 8) := mul_le_mul (by linarith) hpoly (by positivity) (by positivity)
    nlinarith [pow_pos hx0 8]
  linarith

/-- The far tail constant: `c₀ = (11/10)(4 + 10·3.1416/32) c_10` with `(2s+3) ≤ (11/10)(2s-4)`. -/
def farC : ℚ := 11 / 10 * (4 + 31416 / 10000 * 10 / 32) * cmax 10

theorem far_block' (s : ℕ) (hs : 81 ≤ s) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm 10 e ≤ (farC : ℝ) / ((2 * s - 4 : ℕ) : ℝ) ^ 9 := by
  refine (far_block s (by omega)).trans ?_
  have hx : ((2 * s - 4 : ℕ) : ℝ) = 2 * s - 4 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hx]
  have hs' : (81 : ℝ) ≤ s := by exact_mod_cast hs
  have hx0 : (0 : ℝ) < 2 * s - 4 := by linarith
  unfold farC
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc : (0 : ℝ) ≤ (cmax 10 : ℝ) := by positivity
  have h1 : (2 * (s : ℝ) + 3) ≤ 11 / 10 * (2 * s - 4) := by linarith
  have hk : (0 : ℝ) ≤ (4 + 31416 / 10000 * 10 / 32) * (cmax 10 : ℝ) := by positivity
  calc (2 * (s : ℝ) + 3) * (4 + 31416 / 10000 * 10 / 32) * (cmax 10 : ℝ) * (2 * s - 4) ^ 9
      = (2 * (s : ℝ) + 3) * ((4 + 31416 / 10000 * 10 / 32) * (cmax 10 : ℝ)) * (2 * s - 4) ^ 9 := by ring
    _ ≤ (11 / 10 * (2 * s - 4)) * ((4 + 31416 / 10000 * 10 / 32) * (cmax 10 : ℝ)) * (2 * s - 4) ^ 9 := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hk) (by positivity)
    _ = 11 / 10 * (4 + 31416 / 10000 * 10 / 32) * (cmax 10 : ℝ) * (2 * s - 4) ^ 10 := by ring

/-- **The far tail.** For every `n`, `∑_{81 ≤ s < 81 + n}` of the block sums is at most
`c₀ / (16 · 156^8)`. -/
theorem far_tail (n : ℕ) :
    ∑ i ∈ range n, ∑ e ∈ Ioc (2 ^ (81 + i)) (2 ^ (81 + i + 1)), deltaTerm 10 e
      ≤ (farC : ℝ) / (16 * 156 ^ 8) := by
  have hC : (0 : ℝ) ≤ farC := by unfold farC; positivity
  set g : ℕ → ℝ := fun i => (farC : ℝ) / 16 / (156 + 2 * i : ℝ) ^ 8 with hg
  have hstep : ∀ i, ∑ e ∈ Ioc (2 ^ (81 + i)) (2 ^ (81 + i + 1)), deltaTerm 10 e ≤ g i - g (i + 1) := by
    intro i
    refine (far_block' (81 + i) (by omega)).trans ?_
    have hx : ((2 * (81 + i) - 4 : ℕ) : ℝ) = 158 + 2 * i := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hx]
    have ht := telescope_ineq (158 + 2 * i) (by have : (0:ℝ) ≤ i := Nat.cast_nonneg i; linarith)
    simp only [hg]
    push_cast
    have e1 : (158 + 2 * (i : ℝ)) - 2 = 156 + 2 * i := by ring
    have e2 : (156 + 2 * ((i : ℝ) + 1)) = 158 + 2 * i := by ring
    rw [e1] at ht
    rw [e2]
    have : (farC : ℝ) / (158 + 2 * i) ^ 9 = (farC : ℝ) / 16 * (16 / (158 + 2 * i) ^ 9) := by
      field_simp
    rw [this]
    have : (farC : ℝ) / 16 / (156 + 2 * i) ^ 8 - (farC : ℝ) / 16 / (158 + 2 * i) ^ 8
        = (farC : ℝ) / 16 * (1 / (156 + 2 * i) ^ 8 - 1 / (158 + 2 * i) ^ 8) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  calc ∑ i ∈ range n, ∑ e ∈ Ioc (2 ^ (81 + i)) (2 ^ (81 + i + 1)), deltaTerm 10 e
      ≤ ∑ i ∈ range n, (g i - g (i + 1)) := sum_le_sum (fun i _ => hstep i)
    _ = g 0 - g n := sum_range_sub' g n
    _ ≤ g 0 := by have : 0 ≤ g n := by simp only [hg]; positivity
                  linarith
    _ = (farC : ℝ) / (16 * 156 ^ 8) := by simp only [hg]; push_cast; ring

end Erdos10.Delta10
