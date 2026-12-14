import Mathlib

/-! # Binomial tails for the high-digit estimate

The exact rational exponential weights below avoid numerical entropy evaluation.
They give `9/175` for the full digit block and `28/175 < 1/4` for the
short-block count. The general bound also retains the entropy-optimal weight.
-/

namespace E8
open Finset

noncomputable def binomialBall (L : ℕ) (a : ℝ) : ℝ :=
  ∑ i ∈ (range (L+1)).filter (fun i : ℕ => (i : ℝ) ≤ a * L), (L.choose i : ℝ)

theorem binomialBall_weighted (L : ℕ) (a r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    binomialBall L a ≤ (1+r)^L * r ^ (-(a*(L : ℝ))) := by
  classical
  let s := (range (L+1)).filter (fun i : ℕ => (i : ℝ) ≤ a * L)
  have hweight (i : ℕ) (hi : i ∈ s) :
      (L.choose i : ℝ) ≤ (L.choose i : ℝ) * r^i * r^(-(a*(L : ℝ))) := by
    have hri : r ^ (a * (L : ℝ)) ≤ r ^ (i : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hr hr₁ (mem_filter.1 hi).2
    rw [Real.rpow_natCast] at hri
    have h := mul_le_mul_of_nonneg_left hri (show 0 ≤ (L.choose i : ℝ) by positivity)
    have h' := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ r^(-(a*(L:ℝ))))
    rw [mul_assoc, ← Real.rpow_add hr, add_neg_cancel, Real.rpow_zero, mul_one] at h'
    exact h'
  have hbin : (∑ i ∈ range (L+1), (L.choose i : ℝ) * r^i) = (1+r)^L := by
    rw [add_comm 1 r, add_pow]
    apply sum_congr rfl
    intro i _
    rw [one_pow, mul_one, mul_comm]
  calc
    binomialBall L a = ∑ i ∈ s, (L.choose i : ℝ) := rfl
    _ ≤ ∑ i ∈ s, (L.choose i : ℝ) * r^i * r^(-(a*(L : ℝ))) := sum_le_sum hweight
    _ = (∑ i ∈ s, (L.choose i : ℝ)*r^i) * r^(-(a*(L : ℝ))) := by rw [sum_mul]
    _ ≤ (∑ i ∈ range (L+1), (L.choose i : ℝ)*r^i) * r^(-(a*(L : ℝ))) := by
      exact mul_le_mul_of_nonneg_right
        (sum_le_sum_of_subset_of_nonneg (show s ⊆ range (L+1) from filter_subset _ _)
          (fun i _ _ => by positivity)) (by positivity)
    _ = _ := by rw [hbin]

private theorem rational_weight (L c s m : ℕ) (hm : 0 < m)
    (hpow : (1+(2:ℝ)^(-(c:ℝ)))^m ≤ (2:ℝ)^s) :
    binomialBall L (1/(m:ℝ)) ≤ (2:ℝ)^(((s:ℝ)+(c:ℝ)) * (L:ℝ) / m) := by
  let r := (2:ℝ)^(-(c:ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    dsimp [r]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg c))
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : (1+r)^L ≤ (2:ℝ)^((s:ℝ)*(L:ℝ)/m) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (1+r)^m) hpow
      (by positivity : 0 ≤ (L:ℝ)/(m:ℝ))
    rw [← Real.rpow_natCast (1+r) m, ← Real.rpow_mul (by positivity),
      show (m:ℝ)*((L:ℝ)/m) = L by field_simp,
      Real.rpow_natCast, ← Real.rpow_natCast (2:ℝ) s, ← Real.rpow_mul (by norm_num)] at h
    convert h using 2 <;> ring
  have hn : r ^ (-(1/(m:ℝ)*(L:ℝ))) = (2:ℝ)^((c:ℝ)*(L:ℝ)/m) := by
    dsimp [r]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ (1+r)^L * r ^ (-(1/(m:ℝ)*(L:ℝ))) := binomialBall_weighted L _ _ hr hr₁
    _ ≤ (2:ℝ)^((s:ℝ)*(L:ℝ)/m) * (2:ℝ)^((c:ℝ)*(L:ℝ)/m) := by rw [hn]; gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

/-- Certified binomial count for `2η = 1/175`, with no `native_decide`. -/
theorem binomialBall_full (L : ℕ) :
    binomialBall L (1/175) ≤ (2:ℝ)^((9/175:ℝ)*L) := by
  have hp : (1+(2:ℝ)^(-(7:ℕ):ℝ))^175 ≤ (2:ℝ)^2 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast]
    norm_num
  convert rational_weight L 7 2 175 (by decide) hp using 2 <;> push_cast <;> ring

/-- Certified short-block binomial count for `8η = 4/175`. -/
theorem binomialBall_short (L : ℕ) :
    binomialBall L (4/175) ≤ (2:ℝ)^((28/175:ℝ)*L) := by
  let r : ℝ := (2:ℝ)^(-(5:ℝ))
  have hr : 0 < r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by dsimp [r]; norm_num [Real.rpow_neg]
  have hp : (1+r)^175 ≤ (2:ℝ)^8 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), show (5:ℝ)=(5:ℕ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hpL : (1+r)^L ≤ (2:ℝ)^((8/175:ℝ)*L) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (1+r)^175) hp
      (by positivity : 0 ≤ (L:ℝ)/175)
    rw [← Real.rpow_natCast (1+r) 175, ← Real.rpow_mul (by positivity),
      show (((175:ℕ):ℝ))*((L:ℝ)/175)=L by norm_num; ring, Real.rpow_natCast,
      ← Real.rpow_natCast (2:ℝ) 8, ← Real.rpow_mul (by norm_num)] at h
    convert h using 2 <;> push_cast <;> ring
  have hn : r ^ (-(4/175 * (L:ℝ))) = (2:ℝ)^((20/175:ℝ)*L) := by
    dsimp [r]
    rw [← Real.rpow_mul (by norm_num)]
    congr 1
    ring
  calc
    _ ≤ (1+r)^L * r^(-(4/175 * (L:ℝ))) := binomialBall_weighted L _ _ hr hr₁
    _ ≤ (2:ℝ)^((8/175:ℝ)*L) * (2:ℝ)^((20/175:ℝ)*L) := by rw [hn]; gcongr
    _ = _ := by rw [← Real.rpow_add (by norm_num)]; congr 1; ring

noncomputable def binaryEntropy (a : ℝ) : ℝ :=
  (-a * Real.log a - (1-a) * Real.log (1-a)) / Real.log 2

/-- Optimal exponential weighting of the binomial tail. -/
theorem binomialBall_entropy (L : ℕ) {a : ℝ} (ha : 0 < a) (hhalf : a ≤ 1/2) :
    binomialBall L a ≤ (2:ℝ)^(binaryEntropy a*(L:ℝ)) := by
  have h1 : 0 < 1-a := by linarith
  have hr : 0 < a/(1-a) := div_pos ha h1
  have hr₁ : a/(1-a) ≤ 1 := (div_le_iff₀ h1).2 (by linarith)
  refine (binomialBall_weighted L a _ hr hr₁).trans_eq ?_
  have hre : 1+a/(1-a) = (1-a)⁻¹ := by field_simp; ring
  have hl : (Real.log 2) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [← Real.rpow_natCast (1+a/(1-a)) L, Real.rpow_def_of_pos (by linarith),
    Real.rpow_def_of_pos hr,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_add,hre,
    Real.log_inv,Real.log_div ha.ne' h1.ne',binaryEntropy]
  congr 1
  field_simp
  ring

theorem binaryEntropy_nonneg {a : ℝ} (ha : 0 < a) (h₁ : a < 1) : 0 ≤ binaryEntropy a := by
  have hlog := Real.log_nonpos ha.le h₁.le
  have hlog' := Real.log_nonpos (by linarith : 0 ≤ 1-a) (by linarith : 1-a ≤ 1)
  unfold binaryEntropy
  apply div_nonneg _ (Real.log_nonneg (by norm_num))
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos ha.le hlog,
    mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 1-a by linarith) hlog']

theorem binaryEntropy_short_lt : binaryEntropy (4/175) < 1/4 := by
  have log₂ : (2:ℝ)/3 < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog : -Real.log (4/175:ℝ) ≤ 6*Real.log 2 := by
    rw [← Real.log_inv]
    convert Real.log_le_log (show 0 < ((4/175:ℝ))⁻¹ by norm_num)
      (show ((4/175:ℝ))⁻¹ ≤ (2:ℝ)^6 by norm_num) using 1
    rw [Real.log_pow]
    norm_num
  have hlog' : Real.log ((1-(4/175:ℝ))⁻¹) ≤ (1-(4/175:ℝ))⁻¹-1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  rw [Real.log_inv] at hlog'
  unfold binaryEntropy
  apply (div_lt_iff₀ (by linarith : 0 < Real.log 2)).2
  norm_num at hlog' ⊢
  linarith

end E8
