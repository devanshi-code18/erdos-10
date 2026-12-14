import E6.Delta10.TailGen
import E6.Delta10.K11.HeadS0
import E6.Delta10.K11.HeadS1
import E6.Delta10.K11.HeadS2
import E6.Delta10.K11.HeadS3
import E6.Delta10.K11.HeadS4
import E6.Delta10.K11.HeadS5
import E6.Delta10.K11.HeadS6
import E6.Delta10.K11.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_11 ≤ 25937647·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K11`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 11 (33588049/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K11 : List ℕ := [30, 32, 34, 36, 38, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61, 62, 64, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 104, 105, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K11 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K11 : nearDataOKg 16 65 155 bsel_K11 ksel_K11 = true := by decide +kernel

theorem nearQ_K11 : nearQg 11 16 65 155 bsel_K11 ksel_K11 ≤ 2795327681 / 1250000000000000 := by
  native_decide

lemma cmax_K11 : cmax 11 = 3310859059200 := by decide

/-- **`Δ_11 ≤ 25937647·10⁻¹³`.** -/
theorem DeltaK11_le : DeltaK 11 ≤ 25937647 / 10000000000000 := by
  have h := DeltaK_le_gen 11 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 11 _ _ _ _ _ _ _ _ headShard_K11_0 headShard_K11_1 headShard_K11_2
      headShard_K11_3 headShard_K11_4 headShard_K11_5 headShard_K11_6 headShard_K11_7)
    (near_tail_gen 11 16 65 155 bsel_K11 ksel_K11 _ nearData_K11 nearQ_K11)
  unfold farCg at h
  rw [cmax_K11] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 11`. -/
theorem deltaCap11 : DeltaCap 11 (33588049 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK11_le
  linarith

/-- The table entries at `k = 11` with the cap proved. -/
theorem table_k11_cert : uncondF (DeltaK 11) (325 / 100) 11 ≤ (557993 / 20000000 : ℝ) ∧
    uncondF (DeltaK 11) (40826 / 10000) 11 ≤ (3479759 / 100000000 : ℝ) :=
  ⟨odd325_k11 (DeltaK_nonneg 11) deltaCap11, odd40826_k11 (DeltaK_nonneg 11) deltaCap11⟩

end Erdos10.Delta10
