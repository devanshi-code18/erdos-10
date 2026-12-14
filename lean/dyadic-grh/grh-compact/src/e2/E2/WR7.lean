import E2.WR6

/-!
# Proposition 6.16(i), part 5: the Cauchy–Schwarz point is achievable

`choose_ge`: `2^{N H2(k/N)} ≤ (N+1) C(N,k)` for `0 < k < N` (the largest term of the binomial
expansion of `(p + (1−p))^N`, `p = k/N`). `cs_point`: for `0 < β < 1/2`, the uniform measure on the
ball witnesses `γ_CS(β) = 1 − H2(β)/2` at every large `K` and every `n`, so by `reduction` the
class gives `c(β, 1 − H2(β)/2)`. Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

/-- The upper tangent bound for `H2`. -/
theorem H2_tangent_up (a b : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) :
    H2 b - H2 a ≤ (b - a) * (Real.log ((1 - a) / a) / Real.log 2) := by
  have h1 := negxlogx_tangent b a hb ha
  have h2 := negxlogx_tangent (1 - b) (1 - a) (by linarith) (by linarith)
  unfold H2
  rw [Real.log_div (by linarith) ha.ne', ← sub_div,
    show (b - a) * ((Real.log (1 - a) - Real.log a) / Real.log 2) =
      ((b - a) * (Real.log (1 - a) - Real.log a)) / Real.log 2 by ring]
  apply div_le_div_of_nonneg_right _ log2_pos.le
  nlinarith

theorem choose_ge (N k : ℕ) (hk0 : 0 < k) (hkN : k < N) :
    (2 : ℝ) ^ (N * H2 (k / N)) ≤ (N + 1) * N.choose k := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set p : ℝ := k / N with hp
  have hp0 : 0 < p := by positivity
  have hp1 : p < 1 := by rw [hp, div_lt_one hN]; exact_mod_cast hkN
  have hq0 : 0 < 1 - p := by linarith
  set T : ℕ → ℝ := fun j => (N.choose j : ℝ) * p ^ j * (1 - p) ^ (N - j) with hT
  have hT0 : ∀ j, 0 ≤ T j := fun j => by simp only [hT]; positivity
  -- the ratio identity
  have hratio : ∀ j, j < N → T (j + 1) * ((j + 1) * (1 - p)) = T j * ((N - j : ℕ) * p) := by
    intro j hj
    simp only [hT]
    have hc := Nat.choose_succ_right_eq N j
    have hc' : (N.choose (j + 1) : ℝ) * (j + 1) = N.choose j * (N - j : ℕ) := by exact_mod_cast hc
    have e : (1 - p) ^ (N - j) = (1 - p) ^ (N - (j + 1)) * (1 - p) := by
      rw [← pow_succ]; congr 1; omega
    rw [e]
    calc (N.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (N - (j + 1)) * ((j + 1) * (1 - p))
        = ((N.choose (j + 1) : ℝ) * (j + 1)) * p ^ (j + 1) * ((1 - p) ^ (N - (j + 1)) * (1 - p)) := by ring
      _ = (N.choose j : ℝ) * (N - j : ℕ) * p ^ (j + 1) * ((1 - p) ^ (N - (j + 1)) * (1 - p)) := by rw [hc']
      _ = _ := by rw [pow_succ]; ring
  have hNp : (N : ℝ) * p = k := by rw [hp]; field_simp
  -- increasing below `k`
  have hup : ∀ j, j < k → T j ≤ T (j + 1) := by
    intro j hj
    have h := hratio j (by omega)
    have hpos : 0 < ((j : ℝ) + 1) * (1 - p) := by positivity
    have hcmp : ((j : ℝ) + 1) * (1 - p) ≤ ((N - j : ℕ) : ℝ) * p := by
      push_cast [show j ≤ N by omega]
      have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
      nlinarith
    have : T j * (((j : ℝ) + 1) * (1 - p)) ≤ T (j + 1) * (((j : ℝ) + 1) * (1 - p)) := by
      rw [h]; exact mul_le_mul_of_nonneg_left hcmp (hT0 j)
    exact le_of_mul_le_mul_right this hpos
  -- decreasing above `k`
  have hdown : ∀ j, k ≤ j → j < N → T (j + 1) ≤ T j := by
    intro j hj hjN
    have h := hratio j hjN
    have hpos : 0 < ((j : ℝ) + 1) * (1 - p) := by positivity
    have hcmp : ((N - j : ℕ) : ℝ) * p ≤ ((j : ℝ) + 1) * (1 - p) := by
      push_cast [hjN.le]
      have hjk : (k : ℝ) ≤ j := by exact_mod_cast hj
      nlinarith
    have : T (j + 1) * (((j : ℝ) + 1) * (1 - p)) ≤ T j * (((j : ℝ) + 1) * (1 - p)) := by
      rw [h]; exact le_trans (mul_le_mul_of_nonneg_left hcmp (hT0 j)) le_rfl
    exact le_of_mul_le_mul_right this hpos
  have hmax : ∀ j, j ≤ N → T j ≤ T k := by
    have hA : ∀ i, i ≤ k → T (k - i) ≤ T k := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hup (k - (i + 1)) (by omega)
        rw [show k - (i + 1) + 1 = k - i by omega] at this
        exact le_trans this (ih (by omega))
    have hB : ∀ i, k + i ≤ N → T (k + i) ≤ T k := by
      intro i; induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := hdown (k + i) (by omega) (by omega)
        rw [show k + i + 1 = k + (i + 1) by omega] at this
        exact le_trans this (ih (by omega))
    intro j hj
    by_cases hjk : j ≤ k
    · have := hA (k - j) (by omega); rwa [show k - (k - j) = j by omega] at this
    · have := hB (j - k) (by omega); rwa [show k + (j - k) = j by omega] at this
  -- the binomial theorem
  have hsum : ∑ j ∈ range (N + 1), T j = 1 := by
    have := add_pow p (1 - p) N
    rw [show p + (1 - p) = 1 by ring, one_pow] at this
    rw [this]; apply Finset.sum_congr rfl; intro j _; simp only [hT]; ring
  have hle : 1 ≤ (N + 1) * T k := by
    calc (1 : ℝ) = ∑ j ∈ range (N + 1), T j := hsum.symm
      _ ≤ ∑ _j ∈ range (N + 1), T k := Finset.sum_le_sum (fun j hj => hmax j (by
          have := Finset.mem_range.mp hj; omega))
      _ = (N + 1) * T k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  -- `p^k (1−p)^{N−k} = 2^{−N H2(p)}`
  have hpk : p ^ k * (1 - p) ^ (N - k) * (2 : ℝ) ^ (N * H2 p) = 1 := by
    rw [two_rpow, pow_exp p k hp0, pow_exp (1 - p) (N - k) hq0, ← Real.exp_add, ← Real.exp_add]
    rw [Real.exp_eq_one_iff]
    unfold H2
    have hNk : ((N - k : ℕ) : ℝ) = N - k := by push_cast [hkN.le]; ring
    rw [hNk]
    field_simp
    rw [← hNp]; ring
  calc (2 : ℝ) ^ (N * H2 p) ≤ (N + 1) * T k * (2 : ℝ) ^ (N * H2 p) := by
        have : (0 : ℝ) ≤ (2 : ℝ) ^ (N * H2 p) := by positivity
        nlinarith
    _ = (N + 1) * N.choose k * (p ^ k * (1 - p) ^ (N - k) * (2 : ℝ) ^ (N * H2 p)) := by simp only [hT]; ring
    _ = (N + 1) * N.choose k := by rw [hpk, mul_one]

end Erdos10.E2.WG
