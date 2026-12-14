import E6.Delta10.TailGen
import E6.Delta10.K15.HeadS0
import E6.Delta10.K15.HeadS1
import E6.Delta10.K15.HeadS2
import E6.Delta10.K15.HeadS3
import E6.Delta10.K15.HeadS4
import E6.Delta10.K15.HeadS5
import E6.Delta10.K15.HeadS6
import E6.Delta10.K15.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_15 ≤ 3813545·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K15`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 15 (1165899/2500000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K15 : List ℕ := [31, 32, 34, 36, 38, 40, 42, 44, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K15 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K15 : nearDataOKg 16 65 155 bsel_K15 ksel_K15 = true := by decide +kernel

theorem nearQ_K15 : nearQg 15 16 65 155 bsel_K15 ksel_K15 ≤ 186901203 / 500000000000000 := by
  native_decide

lemma cmax_K15 : cmax 15 = 27766718151524352000 := by decide

/-- **`Δ_15 ≤ 3813545·10⁻¹³`.** -/
theorem DeltaK15_le : DeltaK 15 ≤ 3813545 / 10000000000000 := by
  have h := DeltaK_le_gen 15 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 15 _ _ _ _ _ _ _ _ headShard_K15_0 headShard_K15_1 headShard_K15_2
      headShard_K15_3 headShard_K15_4 headShard_K15_5 headShard_K15_6 headShard_K15_7)
    (near_tail_gen 15 16 65 155 bsel_K15 ksel_K15 _ nearData_K15 nearQ_K15)
  unfold farCg at h
  rw [cmax_K15] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 15`. -/
theorem deltaCap15 : DeltaCap 15 (1165899 / 2500000000000) := by
  unfold DeltaCap
  have := DeltaK15_le
  linarith

/-- The table entries at `k = 15` with the cap proved. -/
theorem table_k15_cert : uncondF (DeltaK 15) (325 / 100) 15 ≤ (430913 / 100000000 : ℝ) ∧
    uncondF (DeltaK 15) (40826 / 10000) 15 ≤ (270349 / 50000000 : ℝ) :=
  ⟨odd325_k15 (DeltaK_nonneg 15) deltaCap15, odd40826_k15 (DeltaK_nonneg 15) deltaCap15⟩

end Erdos10.Delta10
