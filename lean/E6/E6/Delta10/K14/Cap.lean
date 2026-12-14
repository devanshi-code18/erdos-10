import E6.Delta10.TailGen
import E6.Delta10.K14.HeadS0
import E6.Delta10.K14.HeadS1
import E6.Delta10.K14.HeadS2
import E6.Delta10.K14.HeadS3
import E6.Delta10.K14.HeadS4
import E6.Delta10.K14.HeadS5
import E6.Delta10.K14.HeadS6
import E6.Delta10.K14.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_14 ≤ 5475301·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K14`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 14 (6711043/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K14 : List ℕ := [30, 32, 34, 36, 38, 40, 42, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K14 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K14 : nearDataOKg 16 65 155 bsel_K14 ksel_K14 = true := by decide +kernel

theorem nearQ_K14 : nearQg 14 16 65 155 bsel_K14 ksel_K14 ≤ 5296533741 / 10000000000000000 := by
  native_decide

lemma cmax_K14 : cmax 14 = 462778635858739200 := by decide

/-- **`Δ_14 ≤ 5475301·10⁻¹³`.** -/
theorem DeltaK14_le : DeltaK 14 ≤ 5475301 / 10000000000000 := by
  have h := DeltaK_le_gen 14 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 14 _ _ _ _ _ _ _ _ headShard_K14_0 headShard_K14_1 headShard_K14_2
      headShard_K14_3 headShard_K14_4 headShard_K14_5 headShard_K14_6 headShard_K14_7)
    (near_tail_gen 14 16 65 155 bsel_K14 ksel_K14 _ nearData_K14 nearQ_K14)
  unfold farCg at h
  rw [cmax_K14] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 14`. -/
theorem deltaCap14 : DeltaCap 14 (6711043 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK14_le
  linarith

/-- The table entries at `k = 14` with the cap proved. -/
theorem table_k14_cert : uncondF (DeltaK 14) (325 / 100) 14 ≤ (689699 / 100000000 : ℝ) ∧
    uncondF (DeltaK 14) (40826 / 10000) 14 ≤ (216211 / 25000000 : ℝ) :=
  ⟨odd325_k14 (DeltaK_nonneg 14) deltaCap14, odd40826_k14 (DeltaK_nonneg 14) deltaCap14⟩

end Erdos10.Delta10
