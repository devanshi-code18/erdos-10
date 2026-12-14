import E6.Delta10.TailGen
import E6.Delta10.K12.HeadS0
import E6.Delta10.K12.HeadS1
import E6.Delta10.K12.HeadS2
import E6.Delta10.K12.HeadS3
import E6.Delta10.K12.HeadS4
import E6.Delta10.K12.HeadS5
import E6.Delta10.K12.HeadS6
import E6.Delta10.K12.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_12 ≤ 13982768·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K12`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 12 (17704397/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K12 : List ℕ := [30, 32, 34, 36, 38, 40, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 64, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K12 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K12 : nearDataOKg 16 65 155 bsel_K12 ksel_K12 = true := by decide +kernel

theorem nearQ_K12 : nearQg 12 16 65 155 bsel_K12 ksel_K12 ≤ 1276864361 / 1000000000000000 := by
  native_decide

lemma cmax_K12 : cmax 12 = 158921234841600 := by decide

/-- **`Δ_12 ≤ 13982768·10⁻¹³`.** -/
theorem DeltaK12_le : DeltaK 12 ≤ 13982768 / 10000000000000 := by
  have h := DeltaK_le_gen 12 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 12 _ _ _ _ _ _ _ _ headShard_K12_0 headShard_K12_1 headShard_K12_2
      headShard_K12_3 headShard_K12_4 headShard_K12_5 headShard_K12_6 headShard_K12_7)
    (near_tail_gen 12 16 65 155 bsel_K12 ksel_K12 _ nearData_K12 nearQ_K12)
  unfold farCg at h
  rw [cmax_K12] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 12`. -/
theorem deltaCap12 : DeltaCap 12 (17704397 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK12_le
  linarith

/-- The table entries at `k = 12` with the cap proved. -/
theorem table_k12_cert : uncondF (DeltaK 12) (325 / 100) 12 ≤ (87851 / 5000000 : ℝ) ∧
    uncondF (DeltaK 12) (40826 / 10000) 12 ≤ (274651 / 12500000 : ℝ) :=
  ⟨odd325_k12 (DeltaK_nonneg 12) deltaCap12, odd40826_k12 (DeltaK_nonneg 12) deltaCap12⟩

end Erdos10.Delta10
