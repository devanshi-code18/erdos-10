import E6.Delta10.TailGen
import E6.Delta10.K16.HeadS0
import E6.Delta10.K16.HeadS1
import E6.Delta10.K16.HeadS2
import E6.Delta10.K16.HeadS3
import E6.Delta10.K16.HeadS4
import E6.Delta10.K16.HeadS5
import E6.Delta10.K16.HeadS6
import E6.Delta10.K16.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_16 ≤ 2813280·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K16`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 16 (3451547/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K16 : List ℕ := [31, 33, 34, 36, 38, 40, 42, 44, 46, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K16 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K16 : nearDataOKg 16 65 155 bsel_K16 ksel_K16 = true := by decide +kernel

theorem nearQ_K16 : nearQg 16 16 65 155 bsel_K16 ksel_K16 ≤ 2779726993 / 10000000000000000 := by
  native_decide

lemma cmax_K16 : cmax 16 = 2221337452121948160000 := by decide

/-- **`Δ_16 ≤ 2813280·10⁻¹³`.** -/
theorem DeltaK16_le : DeltaK 16 ≤ 2813280 / 10000000000000 := by
  have h := DeltaK_le_gen 16 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 16 _ _ _ _ _ _ _ _ headShard_K16_0 headShard_K16_1 headShard_K16_2
      headShard_K16_3 headShard_K16_4 headShard_K16_5 headShard_K16_6 headShard_K16_7)
    (near_tail_gen 16 16 65 155 bsel_K16 ksel_K16 _ nearData_K16 nearQ_K16)
  unfold farCg at h
  rw [cmax_K16] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 16`. -/
theorem deltaCap16 : DeltaCap 16 (3451547 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK16_le
  linarith

/-- The table entries at `k = 16` with the cap proved. -/
theorem table_k16_cert : uncondF (DeltaK 16) (325 / 100) 16 ≤ (33621 / 12500000 : ℝ) ∧
    uncondF (DeltaK 16) (40826 / 10000) 16 ≤ (10551 / 3125000 : ℝ) :=
  ⟨odd325_k16 (DeltaK_nonneg 16) deltaCap16, odd40826_k16 (DeltaK_nonneg 16) deltaCap16⟩

end Erdos10.Delta10
