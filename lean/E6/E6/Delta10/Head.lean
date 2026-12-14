import E6.Delta10.HeadShard
import E6.Delta10.Tail

/-!
# The head of `Δ₁₀`: assembly of the shards

The odd squarefree moduli `1 < e ≤ 2^16` are split into eight shards `(b_i, b_{i+1}]`; each shard sum
is bounded by `headShard_bound` and a native evaluation of `headShard` (files `HeadS0` … `HeadS7`).
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- Shard boundaries. -/
def shardB : List ℕ := [0, 23170, 32768, 40132, 46341, 51811, 56756, 61303, 65536]

lemma sum_range_succ_eq_Ioc (f : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ range (n + 1), f e = f 0 + ∑ e ∈ Ioc 0 n, f e := by
  rw [range_eq_Ico, ← sum_Ico_consecutive f (Nat.zero_le 1) (by omega : 1 ≤ n + 1),
    show Ico 1 (n + 1) = Ioc 0 n from Finset.Ico_add_one_add_one_eq_Ioc 0 n]
  simp

lemma deltaTerm_zero (K : ℕ) : deltaTerm K 0 = 0 := by
  unfold deltaTerm; rw [if_neg (by simp)]

lemma shard_le (K a b N : ℕ) (h : headShard K (a + 1) b ≤ N) :
    ∑ e ∈ Ioc a b, deltaTerm K e ≤ (N : ℝ) / 10 ^ 22 := by
  rw [← Finset.Icc_add_one_left_eq_Ioc]
  refine (headShard_bound K (a + 1) b (by omega)).trans ?_
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact_mod_cast h

/-- **The head from eight shard bounds.** -/
theorem head_le_of_shards (N0 N1 N2 N3 N4 N5 N6 N7 : ℕ)
    (h0 : headShard 10 1 23170 ≤ N0) (h1 : headShard 10 23171 32768 ≤ N1)
    (h2 : headShard 10 32769 40132 ≤ N2) (h3 : headShard 10 40133 46341 ≤ N3)
    (h4 : headShard 10 46342 51811 ≤ N4) (h5 : headShard 10 51812 56756 ≤ N5)
    (h6 : headShard 10 56757 61303 ≤ N6) (h7 : headShard 10 61304 65536 ≤ N7) :
    ∑ e ∈ range (2 ^ 16 + 1), deltaTerm 10 e
      ≤ ((N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 : ℕ) : ℝ) / 10 ^ 22 := by
  rw [sum_range_succ_eq_Ioc, deltaTerm_zero, zero_add]
  have c : ∀ a b c : ℕ, a ≤ b → b ≤ c → ∑ e ∈ Ioc a c, deltaTerm 10 e
      = ∑ e ∈ Ioc a b, deltaTerm 10 e + ∑ e ∈ Ioc b c, deltaTerm 10 e :=
    fun a b c hab hbc => (sum_Ioc_consecutive _ hab hbc).symm
  rw [show (2 : ℕ) ^ 16 = 65536 by norm_num,
    c 0 61303 65536 (by norm_num) (by norm_num), c 0 56756 61303 (by norm_num) (by norm_num),
    c 0 51811 56756 (by norm_num) (by norm_num), c 0 46341 51811 (by norm_num) (by norm_num),
    c 0 40132 46341 (by norm_num) (by norm_num), c 0 32768 40132 (by norm_num) (by norm_num),
    c 0 23170 32768 (by norm_num) (by norm_num)]
  have s0 := shard_le 10 0 23170 N0 h0
  have s1 := shard_le 10 23170 32768 N1 h1
  have s2 := shard_le 10 32768 40132 N2 h2
  have s3 := shard_le 10 40132 46341 N3 h3
  have s4 := shard_le 10 46341 51811 N4 h4
  have s5 := shard_le 10 51811 56756 N5 h5
  have s6 := shard_le 10 56756 61303 N6 h6
  have s7 := shard_le 10 61303 65536 N7 h7
  push_cast
  rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div]
  linarith

end Erdos10.Delta10
