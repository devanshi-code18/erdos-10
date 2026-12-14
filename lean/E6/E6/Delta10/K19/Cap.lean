import E6.Delta10.TailGen
import E6.Delta10.K19.HeadS0
import E6.Delta10.K19.HeadS1
import E6.Delta10.K19.HeadS2
import E6.Delta10.K19.HeadS3
import E6.Delta10.K19.HeadS4
import E6.Delta10.K19.HeadS5
import E6.Delta10.K19.HeadS6
import E6.Delta10.K19.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_19 ≤ 1469943·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K19`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 19 (1871299/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K19 : List ℕ := [31, 33, 35, 37, 38, 40, 42, 44, 46, 48, 50, 51, 53, 55, 57, 59, 61, 63, 65, 67, 69, 71, 73, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116,
  118, 120, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K19 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K19 : nearDataOKg 16 65 155 bsel_K19 ksel_K19 = true := by decide +kernel

theorem nearQ_K19 : nearQg 19 16 65 155 bsel_K19 ksel_K19 ≤ 293284337 / 2000000000000000 := by
  native_decide

lemma cmax_K19 : cmax 19 = 1614356993329625825280000000 := by decide

/-- **`Δ_19 ≤ 1469943·10⁻¹³`.** -/
theorem DeltaK19_le : DeltaK 19 ≤ 1469943 / 10000000000000 := by
  have h := DeltaK_le_gen 19 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 19 _ _ _ _ _ _ _ _ headShard_K19_0 headShard_K19_1 headShard_K19_2
      headShard_K19_3 headShard_K19_4 headShard_K19_5 headShard_K19_6 headShard_K19_7)
    (near_tail_gen 19 16 65 155 bsel_K19 ksel_K19 _ nearData_K19 nearQ_K19)
  unfold farCg at h
  rw [cmax_K19] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 19`. -/
theorem deltaCap19 : DeltaCap 19 (1871299 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK19_le
  linarith

/-- The table entries at `k = 19` with the cap proved. -/
theorem table_k19_cert : uncondF (DeltaK 19) (325 / 100) 19 ≤ (65229 / 100000000 : ℝ) ∧
    uncondF (DeltaK 19) (40826 / 10000) 19 ≤ (40961 / 50000000 : ℝ) :=
  ⟨odd325_k19 (DeltaK_nonneg 19) deltaCap19, odd40826_k19 (DeltaK_nonneg 19) deltaCap19⟩

end Erdos10.Delta10
