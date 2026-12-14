import E6.Delta10.TailGen
import E6.Delta10.K13.HeadS0
import E6.Delta10.K13.HeadS1
import E6.Delta10.K13.HeadS2
import E6.Delta10.K13.HeadS3
import E6.Delta10.K13.HeadS4
import E6.Delta10.K13.HeadS5
import E6.Delta10.K13.HeadS6
import E6.Delta10.K13.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_13 ≤ 8379645·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K13`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 13 (2083/2000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K13 : List ℕ := [30, 32, 34, 36, 38, 40, 42, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 63, 65, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K13 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K13 : nearDataOKg 16 65 155 bsel_K13 ksel_K13 = true := by decide +kernel

theorem nearQ_K13 : nearQg 13 16 65 155 bsel_K13 ksel_K13 ≤ 7930735691 / 10000000000000000 := by
  native_decide

lemma cmax_K13 : cmax 13 = 8263904211763200 := by decide

/-- **`Δ_13 ≤ 8379645·10⁻¹³`.** -/
theorem DeltaK13_le : DeltaK 13 ≤ 8379645 / 10000000000000 := by
  have h := DeltaK_le_gen 13 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 13 _ _ _ _ _ _ _ _ headShard_K13_0 headShard_K13_1 headShard_K13_2
      headShard_K13_3 headShard_K13_4 headShard_K13_5 headShard_K13_6 headShard_K13_7)
    (near_tail_gen 13 16 65 155 bsel_K13 ksel_K13 _ nearData_K13 nearQ_K13)
  unfold farCg at h
  rw [cmax_K13] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 13`. -/
theorem deltaCap13 : DeltaCap 13 (2083 / 2000000000) := by
  unfold DeltaCap
  have := DeltaK13_le
  linarith

/-- The table entries at `k = 13` with the cap proved. -/
theorem table_k13_cert : uncondF (DeltaK 13) (325 / 100) 13 ≤ (551093 / 50000000 : ℝ) ∧
    uncondF (DeltaK 13) (40826 / 10000) 13 ≤ (2209 / 160000 : ℝ) :=
  ⟨odd325_k13 (DeltaK_nonneg 13) deltaCap13, odd40826_k13 (DeltaK_nonneg 13) deltaCap13⟩

end Erdos10.Delta10
