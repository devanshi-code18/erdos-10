import E6.Delta10.TailFar

/-!
# The tail of `Δ₁₀` beyond `2^16`, and the reduction of `Δ₁₀` to its head

`tail_partial`: for every `N`, `∑_{2^16 < e ≤ 2^{16+N}} deltaTerm 10 e ≤ 4.31977·10⁻⁶ + c₀/(16·156⁸)`.
`DeltaK_le_of_head`: `Δ₁₀ ≤ H + 4.31977·10⁻⁶ + c₀/(16·156⁸)` whenever `∑_{e ≤ 2^16} deltaTerm 10 e ≤ H`.
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

lemma sum_Ioc_pow_split (f : ℕ → ℝ) (a : ℕ) : ∀ N,
    ∑ e ∈ Ioc (2 ^ a) (2 ^ (a + N)), f e = ∑ i ∈ range N, ∑ e ∈ Ioc (2 ^ (a + i)) (2 ^ (a + i + 1)), f e := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ← ih, ← add_assoc a N 1]
    exact (sum_Ioc_consecutive f (Nat.pow_le_pow_right (by norm_num) (by omega))
      (Nat.pow_le_pow_right (by norm_num) (by omega))).symm

lemma block_nonneg (s : ℕ) : 0 ≤ ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm 10 e :=
  sum_nonneg (fun e _ => deltaTerm_nonneg 10 e)

/-- The tail constant. -/
noncomputable def tailBound : ℝ := 431977 / 100000000000 + (farC : ℝ) / (16 * 156 ^ 8)

theorem tail_partial (N : ℕ) : ∑ e ∈ Ioc (2 ^ 16) (2 ^ (16 + N)), deltaTerm 10 e ≤ tailBound := by
  rw [sum_Ioc_pow_split _ 16 N]
  have hfar0 : (0 : ℝ) ≤ (farC : ℝ) / (16 * 156 ^ 8) := by
    have : (0 : ℝ) ≤ farC := by unfold farC; positivity
    positivity
  unfold tailBound
  rcases le_or_gt N 65 with hN | hN
  · calc ∑ i ∈ range N, ∑ e ∈ Ioc (2 ^ (16 + i)) (2 ^ (16 + i + 1)), deltaTerm 10 e
        ≤ ∑ i ∈ range 65, ∑ e ∈ Ioc (2 ^ (16 + i)) (2 ^ (16 + i + 1)), deltaTerm 10 e :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN) (fun i _ _ => block_nonneg _)
      _ ≤ 431977 / 100000000000 := near_tail
      _ ≤ _ := by linarith
  · obtain ⟨n, rfl⟩ : ∃ n, N = 65 + n := ⟨N - 65, by omega⟩
    rw [sum_range_add]
    have hfar := far_tail n
    have e : ∀ i, 16 + (65 + i) = 81 + i := fun i => by omega
    simp only [e] at *
    have hnear := near_tail
    linarith

/-- **Reduction of `Δ₁₀` to its head.** -/
theorem DeltaK_le_of_head {H : ℝ} (hH : ∑ e ∈ range (2 ^ 16 + 1), deltaTerm 10 e ≤ H) :
    DeltaK 10 ≤ H + tailBound := by
  unfold DeltaK
  refine Real.tsum_le_of_sum_range_le (fun e => deltaTerm_nonneg 10 e) (fun M => ?_)
  have hM : M ≤ 2 ^ (16 + M) + 1 := by
    have := Nat.lt_two_pow_self (n := M)
    have : 2 ^ M ≤ 2 ^ (16 + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc ∑ e ∈ range M, deltaTerm 10 e ≤ ∑ e ∈ range (2 ^ (16 + M) + 1), deltaTerm 10 e :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hM) (fun e _ _ => deltaTerm_nonneg 10 e)
    _ = ∑ e ∈ range (2 ^ 16 + 1), deltaTerm 10 e + ∑ e ∈ Ioc (2 ^ 16) (2 ^ (16 + M)), deltaTerm 10 e := by
        rw [range_eq_Ico, range_eq_Ico, ← Finset.Ico_add_one_add_one_eq_Ioc,
          sum_Ico_consecutive _ (by omega) (by
            have : 2 ^ 16 ≤ 2 ^ (16 + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)]
    _ ≤ H + tailBound := add_le_add hH (tail_partial M)

end Erdos10.Delta10
