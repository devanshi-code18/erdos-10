import E2.Blocks
import E2.Equiv

/-!
# Proposition 6.16(ii), part 1: digit generating functions and Chernoff counts

* `sum_wt_ee`: `Σ_{v<2^s} z^{wt v} e(x v) = Π_{i<s} (1 + z e(2^i x))`;
* `sum_wt_pow`: `Σ_{v<2^s} y^{wt v} = (1 + y)^s`;
* `tail_le`: for `0 < x ≤ 1`, `y ≥ 0`, `Σ_{v<2^m, wt v ≤ a} y^{wt v} ≤ x^{−a} (1 + x y)^m`.
Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Weight Erdos10.E2.Equiv Erdos10.E2.Blocks

theorem sum_range_two_pow_succ {M : Type*} [AddCommMonoid M] (s : ℕ) (f : ℕ → M) :
    ∑ v ∈ range (2 ^ (s + 1)), f v = ∑ v ∈ range (2 ^ s), (f v + f (v + 2 ^ s * 1)) := by
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl; intro v _; rw [mul_one, add_comm]

theorem sum_wt_ee (s : ℕ) (z : ℂ) (x : ℝ) :
    ∑ v ∈ range (2 ^ s), z ^ wt v * ee (x * v) = ∏ i ∈ range s, (1 + z * ee (2 ^ i * x)) := by
  induction s with
  | zero => simp [wt, ee]
  | succ s ih =>
    rw [sum_range_two_pow_succ, Finset.prod_range_succ, ← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    have hv' : v < 2 ^ s := Finset.mem_range.mp hv
    rw [wt_add_shift s v 1 hv']
    have h1 : wt 1 = 1 := by simp [wt]
    rw [h1, pow_add, pow_one]
    have : ee (x * ((v + 2 ^ s * 1 : ℕ) : ℝ)) = ee (x * v) * ee (2 ^ s * x) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [this]; ring

theorem sum_wt_pow (s : ℕ) (y : ℝ) : ∑ v ∈ range (2 ^ s), y ^ wt v = (1 + y) ^ s := by
  induction s with
  | zero => simp [wt]
  | succ s ih =>
    rw [sum_range_two_pow_succ, pow_succ, ← ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [wt_add_shift s v 1 (Finset.mem_range.mp hv)]
    have h1 : wt 1 = 1 := by simp [wt]
    rw [h1, pow_add, pow_one]; ring

/-- **Chernoff, counting form.** -/
theorem tail_le (m : ℕ) (y x a : ℝ) (hy : 0 ≤ y) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ∑ v ∈ (range (2 ^ m)).filter (fun v => (wt v : ℝ) ≤ a), y ^ wt v ≤ x ^ (-a) * (1 + x * y) ^ m := by
  calc ∑ v ∈ (range (2 ^ m)).filter (fun v => (wt v : ℝ) ≤ a), y ^ wt v
      ≤ ∑ v ∈ (range (2 ^ m)).filter (fun v => (wt v : ℝ) ≤ a), y ^ wt v * x ^ ((wt v : ℝ) - a) := by
        apply Finset.sum_le_sum
        intro v hv
        rw [Finset.mem_filter] at hv
        have : 1 ≤ x ^ ((wt v : ℝ) - a) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx0 hx1 (by linarith)
        nlinarith [pow_nonneg hy (wt v)]
    _ ≤ ∑ v ∈ range (2 ^ m), y ^ wt v * x ^ ((wt v : ℝ) - a) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun v _ _ => mul_nonneg (pow_nonneg hy _) (Real.rpow_nonneg hx0.le _))
    _ = x ^ (-a) * (1 + x * y) ^ m := by
        rw [← sum_wt_pow m (x * y), Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro v _
        rw [Real.rpow_sub hx0, Real.rpow_natCast, Real.rpow_neg hx0.le, mul_pow]
        field_simp

end Erdos10.E2.WG
