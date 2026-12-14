import E6.Delta10.TailGen
import E6.Delta10.K7.HeadS0
import E6.Delta10.K7.HeadS1
import E6.Delta10.K7.HeadS2
import E6.Delta10.K7.HeadS3
import E6.Delta10.K7.HeadS4
import E6.Delta10.K7.HeadS5
import E6.Delta10.K7.HeadS6
import E6.Delta10.K7.HeadS7
import E6.UncondNumerics
import E6.Uncond

/-!
# The cap `Δ_7 ≤ 1184860900·10⁻¹³`

Head `1 < e ≤ 2^16` (eight native shards), near tail `2^16 < e ≤ 2^161` (145 dyadic blocks, one native
sum `nearQ_K7`), far tail `e > 2^161` (kernel). This discharges the named input
`DeltaCap 7 (1350735213/10000000000000)` of the table `tab:fixed-uncond`.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond

/-- Block lengths `b_s`, `s = 16 + j`. -/
def bsel_K7 : List ℕ := [30, 32, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74,
  76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 95, 97, 99, 101, 103, 105, 107, 109, 111, 113, 115,
  117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151, 153,
  155, 157, 159, 161, 163, 165, 167, 169, 171, 173, 175, 177, 178, 180, 182, 184, 186, 188, 190,
  192, 194, 196, 198, 200, 202, 204, 206, 208, 210, 212, 214, 216, 218, 220, 222, 224, 226, 228,
  230, 232, 234, 236, 238, 240, 242, 244, 246, 248, 250, 252, 254, 256, 258, 260, 262, 264, 266,
  268, 270, 272, 274, 276, 278, 280, 282, 284, 286, 288, 290, 292, 294, 296, 298, 300, 302, 304,
  306, 308, 310, 312, 314]

/-- Primorial indices `k_s`, `s = 16 + j`. -/
def ksel_K7 : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10, 11, 11, 11, 11,
  11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15,
  16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 19, 19, 19, 19, 19, 19,
  19, 20, 20, 20, 20, 20, 20, 21, 21, 21, 21, 21, 21, 22, 22, 22, 22, 22, 22, 22, 23, 23, 23, 23,
  23, 23, 24, 24, 24, 24, 24, 24, 24, 25, 25, 25, 25, 25, 25, 25, 26, 26, 26, 26, 26, 26, 27, 27,
  27, 27, 27, 27, 27, 28, 28, 28, 28, 28, 28, 28, 29, 29, 29, 29, 29, 29, 29, 30]

set_option maxRecDepth 100000 in
theorem nearData_K7 : nearDataOKg 16 145 314 bsel_K7 ksel_K7 = true := by decide +kernel

theorem nearQ_K7 : nearQg 7 16 145 314 bsel_K7 ksel_K7 ≤ 136344506187 / 2000000000000000 := by
  native_decide

lemma cmax_K7 : cmax 7 = 1632960 := by decide

/-- **`Δ_7 ≤ 1184860900·10⁻¹³`.** -/
theorem DeltaK7_le : DeltaK 7 ≤ 1184860900 / 10000000000000 := by
  have h := DeltaK_le_gen 7 16 145 (by norm_num) (by norm_num)
    (head_le_of_shards_gen 7 _ _ _ _ _ _ _ _ headShard_K7_0 headShard_K7_1 headShard_K7_2
      headShard_K7_3 headShard_K7_4 headShard_K7_5 headShard_K7_6 headShard_K7_7)
    (near_tail_gen 7 16 145 314 bsel_K7 ksel_K7 _ nearData_K7 nearQ_K7)
  unfold farCg at h
  rw [cmax_K7] at h
  push_cast at h
  norm_num at h
  linarith

/-- The cap of the table at `k = 7`. -/
theorem deltaCap7 : DeltaCap 7 (1350735213 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK7_le
  linarith

/-- The table entries at `k = 7` with the cap proved. -/
theorem table_k7_cert : uncondF (DeltaK 7) (325 / 100) 7 ≤ (7998807 / 50000000 : ℝ) ∧
    uncondF (DeltaK 7) (40826 / 10000) 7 ≤ (19302527 / 100000000 : ℝ) :=
  ⟨odd325_k7 (DeltaK_nonneg 7) deltaCap7, odd40826_k7 (DeltaK_nonneg 7) deltaCap7⟩

end Erdos10.Delta10
