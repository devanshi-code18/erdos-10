import E7.MaskIn4
import E7.NearbyFirst

/-!
# E7 / masked primes, inputs clause (5): asymptotics

* `poly_small`: `C (log x + 1)^4 ≤ x^ε` eventually;
* `ratio_bound`: with `s = x^{5/32+ε} √M` and `V = 2 (log x + 1)² e BX² (log₂ x + 1) M + 2`, `x^ε ≤ 2s²/V`
  eventually, uniformly in `M ≥ 1`;
* `exp_small`: `8 (x+1)^6 e^{−x^ε} ≤ 1/(x+1)²` eventually.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

lemma poly_small (ε : ℝ) (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℕ in atTop, C * (Real.log x + 1) ^ 4 ≤ (x : ℝ) ^ ε := by
  have h := (isLittleO_log_rpow_rpow_atTop (4 : ℝ) hε).bound (show (0 : ℝ) < 1 / (16 * C + 1) by positivity)
  have hn : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hn.eventually h, hn.eventually (eventually_ge_atTop (Real.exp 1))] with x hx hx3
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le (Real.exp_pos 1) hx3
  have hlog : 1 ≤ Real.log x := by rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx3
  have e4 : Real.log x ^ (4 : ℝ) = Real.log x ^ (4 : ℕ) := by
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e4, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (Real.rpow_nonneg hx0.le _)] at hx
  have h1 : (Real.log x + 1) ^ 4 ≤ (2 * Real.log x) ^ 4 := pow_le_pow_left₀ (by linarith) (by linarith) 4
  have h2 : (2 * Real.log x) ^ 4 = 16 * Real.log x ^ 4 := by ring
  have hxe : 0 ≤ (x : ℝ) ^ ε := Real.rpow_nonneg hx0.le _
  calc C * (Real.log x + 1) ^ 4 ≤ C * (16 * Real.log x ^ 4) := by rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hC
    _ ≤ C * (16 * (1 / (16 * C + 1) * (x : ℝ) ^ ε)) := by gcongr
    _ = (16 * C / (16 * C + 1)) * (x : ℝ) ^ ε := by ring
    _ ≤ 1 * (x : ℝ) ^ ε := by
        apply mul_le_mul_of_nonneg_right _ hxe
        rw [div_le_one (by positivity)]; linarith
    _ = (x : ℝ) ^ ε := one_mul _

lemma rpow_small_le (y : ℝ) (hy : 0 ≤ y) : y ^ (5 / 16 : ℝ) ≤ y + 1 := by
  rcases le_total y 1 with h | h
  · have : y ^ (5 / 16 : ℝ) ≤ 1 := Real.rpow_le_one hy h (by norm_num)
    linarith
  · have : y ^ (5 / 16 : ℝ) ≤ y ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le h (by norm_num)
    rw [Real.rpow_one] at this; linarith

lemma BX_sq (x : ℕ) : BX x ^ 2 = ((8 * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 16 : ℝ) * (x : ℝ) ^ (5 / 16 : ℝ) := by
  unfold BX
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num
  rw [show (8 * (x : ℝ) * (Nat.log 2 x : ℝ)) = (8 * (Nat.log 2 x : ℝ)) * x by ring]
  exact Real.mul_rpow (by positivity) (by positivity)

/-- **the exponent ratio** -/
theorem ratio_bound (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, ∀ M : ℝ, 1 ≤ M →
      (x : ℝ) ^ ε ≤ 2 * ((x : ℝ) ^ ((5 : ℝ) / 32 + ε) * Real.sqrt M) ^ 2 /
        (2 * ((Real.log x + 1) ^ 2 * Real.exp 1 * BX x ^ 2 * (Nat.log 2 x + 1) * M) + 2) := by
  filter_upwards [poly_small ε hε 140 (by norm_num), eventually_ge_atTop 3] with x hpoly hx3 M hM
  have hxr : (3 : ℝ) ≤ x := by exact_mod_cast hx3
  have hx0 : (0 : ℝ) < x := by linarith
  set L := Real.log x + 1
  have hL1 : 1 ≤ L := by have := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith); simp only [L]; linarith
  set ℓ := (Nat.log 2 x : ℝ)
  have hℓ0 : 0 ≤ ℓ := Nat.cast_nonneg _
  have hℓ : ℓ ≤ 2 * L := by
    have h1 := E7.Nearby.natLog_le x (by omega)
    have hl2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlogx : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have : Real.log x / Real.log 2 ≤ 2 * Real.log x := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    simp only [ℓ, L]; linarith
  have h8 : ((8 * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 16 : ℝ) ≤ 17 * L := by
    have := rpow_small_le ((8 * Nat.log 2 x : ℕ) : ℝ) (by positivity)
    push_cast at this ⊢; nlinarith
  set P := L ^ 2 * Real.exp 1 * ((8 * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 16 : ℝ) * (ℓ + 1)
  have hP : P + 1 ≤ 140 * L ^ 4 := by
    have he : Real.exp 1 ≤ 2.7182818286 := le_of_lt Real.exp_one_lt_d9
    have hr0 : 0 ≤ ((8 * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 16 : ℝ) := by positivity
    have h3 : ℓ + 1 ≤ 3 * L := by linarith
    calc P + 1 ≤ L ^ 2 * 2.7182818286 * (17 * L) * (3 * L) + L ^ 4 := by
          simp only [P]
          have hL2 : 0 ≤ L ^ 2 := by positivity
          have : 1 ≤ L ^ 4 := one_le_pow₀ hL1
          gcongr
      _ ≤ 140 * L ^ 4 := by nlinarith [pow_nonneg (show (0:ℝ) ≤ L by linarith) 4]
  -- algebra
  have hX5 : 1 ≤ (x : ℝ) ^ (5 / 16 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hxe : 0 < (x : ℝ) ^ ε := Real.rpow_pos_of_pos hx0 _
  have hs2 : ((x : ℝ) ^ ((5 : ℝ) / 32 + ε) * Real.sqrt M) ^ 2 = (x : ℝ) ^ (5 / 16 : ℝ) * ((x : ℝ) ^ ε * (x : ℝ) ^ ε) * M := by
    rw [mul_pow, Real.sq_sqrt (by linarith), ← Real.rpow_natCast, ← Real.rpow_mul hx0.le,
      ← Real.rpow_add hx0, ← Real.rpow_add hx0]
    congr 2; push_cast; ring
  have hden : (Real.log x + 1) ^ 2 * Real.exp 1 * BX x ^ 2 * (Nat.log 2 x + 1) * M = P * (x : ℝ) ^ (5 / 16 : ℝ) * M := by
    rw [BX_sq]; simp only [P, L, ℓ]; ring
  rw [hs2, hden, le_div_iff₀ (by have : 0 ≤ P := by simp only [P]; positivity
                                 positivity)]
  have hpoly' : P + 1 ≤ (x : ℝ) ^ ε := le_trans hP hpoly
  have hP0 : 0 ≤ P := by simp only [P]; positivity
  have key : P * (x : ℝ) ^ (5 / 16 : ℝ) + 1 ≤ (x : ℝ) ^ (5 / 16 : ℝ) * (x : ℝ) ^ ε := by nlinarith
  have hM0 : 0 < M := by linarith
  nlinarith [mul_le_mul_of_nonneg_left key (show 0 ≤ 2 * (x : ℝ) ^ ε * M by positivity)]

/-- **the union bound is summable** -/
theorem exp_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, 8 * ((x : ℝ) + 1) ^ 6 * Real.exp (-(x : ℝ) ^ ε) ≤ 1 / ((x : ℝ) + 1) ^ 2 := by
  set n := ⌈9 / ε⌉₊
  have hn : 9 ≤ ε * n := by
    have := Nat.le_ceil (9 / ε)
    rw [div_le_iff₀ hε] at this; linarith
  have ht : Tendsto (fun x : ℕ => (x : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp ht
  have hev := hlim.eventually (Iic_mem_nhds (show (0 : ℝ) < 1 / 2048 by norm_num))
  filter_upwards [hev, eventually_ge_atTop 1] with x hx hx1
  simp only [Function.comp, Set.mem_Iic] at hx
  have hxr : (1 : ℝ) ≤ x := by exact_mod_cast hx1
  have hx0 : (0 : ℝ) < x := by linarith
  have hpow : (x : ℝ) ^ (8 : ℕ) ≤ ((x : ℝ) ^ ε) ^ n := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast ((x : ℝ) ^ ε), ← Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hxr; push_cast; linarith
  have h2 : ((x : ℝ) + 1) ^ 8 ≤ 256 * (x : ℝ) ^ 8 := by
    have : (x : ℝ) + 1 ≤ 2 * x := by linarith
    calc ((x : ℝ) + 1) ^ 8 ≤ (2 * (x : ℝ)) ^ 8 := pow_le_pow_left₀ (by linarith) this 8
      _ = 256 * (x : ℝ) ^ 8 := by ring
  have hE : 0 < Real.exp (-(x : ℝ) ^ ε) := Real.exp_pos _
  rw [le_div_iff₀ (by positivity)]
  calc 8 * ((x : ℝ) + 1) ^ 6 * Real.exp (-(x : ℝ) ^ ε) * ((x : ℝ) + 1) ^ 2
      = 8 * ((x : ℝ) + 1) ^ 8 * Real.exp (-(x : ℝ) ^ ε) := by ring
    _ ≤ 8 * (256 * ((x : ℝ) ^ ε) ^ n) * Real.exp (-(x : ℝ) ^ ε) := by gcongr; linarith
    _ = 2048 * (((x : ℝ) ^ ε) ^ n * Real.exp (-(x : ℝ) ^ ε)) := by ring
    _ ≤ 2048 * (1 / 2048) := by gcongr
    _ = 1 := by norm_num

end E7.Mask
