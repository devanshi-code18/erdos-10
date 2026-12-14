import E6.Delta10.TailGen
import E6.Delta10.K9.HeadS0
import E6.Delta10.K9.HeadS1
import E6.Delta10.K9.HeadS2
import E6.Delta10.K9.HeadS3
import E6.Delta10.K9.HeadS4
import E6.Delta10.K9.HeadS5
import E6.Delta10.K9.HeadS6
import E6.Delta10.K9.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_9 ≤ 133520588·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K9`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 9 (181427049/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K9 : List ℕ := [30, 32, 34, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 58, 60, 62, 64, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 101, 103, 105, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K9 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K9 : nearDataOKg 16 65 155 bsel_K9 ksel_K9 = true := by decide +kernel

theorem nearQ_K9 : nearQg 9 16 65 155 bsel_K9 ksel_K9 ≤ 4680943189 / 500000000000000 := by
  native_decide

lemma cmax_K9 : cmax 9 = 1881169920 := by decide

/-- **`Δ_9 ≤ 133520588·10⁻¹³`.** -/
theorem DeltaK9_le : DeltaK 9 ≤ 133520588 / 10000000000000 := by
  have h := DeltaK_le_gen 9 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 9 _ _ _ _ _ _ _ _ headShard_K9_0 headShard_K9_1 headShard_K9_2
      headShard_K9_3 headShard_K9_4 headShard_K9_5 headShard_K9_6 headShard_K9_7)
    (near_tail_gen 9 16 65 155 bsel_K9 ksel_K9 _ nearData_K9 nearQ_K9)
  unfold farCg at h
  rw [cmax_K9] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 9`. -/
theorem deltaCap9 : DeltaCap 9 (181427049 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK9_le
  linarith

/-- The table entries at `k = 9` with the cap proved. -/
theorem table_k9_cert : uncondF (DeltaK 9) (325 / 100) 9 ≤ (3441529 / 50000000 : ℝ) ∧
    uncondF (DeltaK 9) (40826 / 10000) 9 ≤ (424809 / 5000000 : ℝ) :=
  ⟨odd325_k9 (DeltaK_nonneg 9) deltaCap9, odd40826_k9 (DeltaK_nonneg 9) deltaCap9⟩

end Erdos10.Delta10
