import E6.Delta10.TailGen
import E6.Delta10.K8.HeadS0
import E6.Delta10.K8.HeadS1
import E6.Delta10.K8.HeadS2
import E6.Delta10.K8.HeadS3
import E6.Delta10.K8.HeadS4
import E6.Delta10.K8.HeadS5
import E6.Delta10.K8.HeadS6
import E6.Delta10.K8.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_8 ≤ 381213056·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^81` (65 dyadic blocks, one native
sum `nearQ_K8`), far tail `e > 2^81` (kernel). This discharges the named input
`DeltaCap 8 (451381/10000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K8 : List ℕ := [30, 32, 34, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 99, 101, 103, 105, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K8 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

set_option maxRecDepth 100000 in
theorem nearData_K8 : nearDataOKg 16 65 155 bsel_K8 ksel_K8 = true := by decide +kernel

theorem nearQ_K8 : nearQg 8 16 65 155 bsel_K8 ksel_K8 ≤ 232574546931 / 10000000000000000 := by
  native_decide

lemma cmax_K8 : cmax 8 = 52254720 := by decide

/-- **`Δ_8 ≤ 381213056·10⁻¹³`.** -/
theorem DeltaK8_le : DeltaK 8 ≤ 381213056 / 10000000000000 := by
  have h := DeltaK_le_gen 8 16 65 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 8 _ _ _ _ _ _ _ _ headShard_K8_0 headShard_K8_1 headShard_K8_2
      headShard_K8_3 headShard_K8_4 headShard_K8_5 headShard_K8_6 headShard_K8_7)
    (near_tail_gen 8 16 65 155 bsel_K8 ksel_K8 _ nearData_K8 nearQ_K8)
  unfold farCg at h
  rw [cmax_K8] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 8`. -/
theorem deltaCap8 : DeltaCap 8 (451381 / 10000000000) := by
  unfold DeltaCap
  have := DeltaK8_le
  linarith

/-- The table entries at `k = 8` with the cap proved. -/
theorem table_k8_cert : uncondF (DeltaK 8) (325 / 100) 8 ≤ (5302703 / 50000000 : ℝ) ∧
    uncondF (DeltaK 8) (40826 / 10000) 8 ≤ (6484543 / 50000000 : ℝ) :=
  ⟨odd325_k8 (DeltaK_nonneg 8) deltaCap8, odd40826_k8 (DeltaK_nonneg 8) deltaCap8⟩

end Erdos10.Delta10
