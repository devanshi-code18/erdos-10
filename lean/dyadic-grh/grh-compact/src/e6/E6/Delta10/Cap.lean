import E6.Delta10.Head
import E6.Delta10.HeadS0
import E6.Delta10.HeadS1
import E6.Delta10.HeadS2
import E6.Delta10.HeadS3
import E6.Delta10.HeadS4
import E6.Delta10.HeadS5
import E6.Delta10.HeadS6
import E6.Delta10.HeadS7
import E6.Uncond325

/-!
# The cap `Δ₁₀ ≤ 54676982·10⁻¹³`

`Δ₁₀ = ∑_e deltaTerm 10 e` (E6's `DeltaK 10`) is bounded by
* the head `1 < e ≤ 2^16`: exact values `P(e)/φ(e)²`, rounded up at scale `10^22`
  (`head_le`: eight native shards, `headShard_bound`);
* the tail `e > 2^16`: Gallagher's large sieve over dyadic blocks (`DeltaK_le_of_head`, `tailBound`).

This discharges the numerical input `DeltaCap 10 (72522426·10⁻¹³)` of Theorem 8.12 at `k = 10`.
-/

open Finset Filter
open scoped Classical

namespace Erdos10.Delta10

open Erdos10.Variance Erdos10.Uncond Erdos10.Explicit

/-- The scaled head total `∑_{1 < e ≤ 2^16} ⌈10^22 P(e)/φ(e)²⌉`. -/
def headN : ℕ := 10735589874614779 + 4681361288854 + 20549586009 + 175542670341 + 13341952914 + 50307898355 + 7122266016 + 3982844256603

theorem head_le : ∑ e ∈ range (2 ^ 16 + 1), deltaTerm 10 e ≤ (headN : ℝ) / 10 ^ 22 :=
  head_le_of_shards _ _ _ _ _ _ _ _ headShard_0 headShard_1 headShard_2 headShard_3 headShard_4
    headShard_5 headShard_6 headShard_7

lemma cmax_ten : cmax 10 = 75246796800 := by decide

/-- **`Δ₁₀ ≤ 54676982·10⁻¹³`.** -/
theorem DeltaK10_le : DeltaK 10 ≤ 54676982 / 10000000000000 := by
  have h := DeltaK_le_of_head head_le
  have ht : tailBound = 431977 / 100000000000 + ((farC : ℚ) : ℝ) / (16 * 156 ^ 8) := rfl
  rw [ht] at h
  unfold farC at h
  rw [cmax_ten] at h
  unfold headN at h
  push_cast at h
  norm_num at h
  linarith

theorem deltaCap10_sharp : DeltaCap 10 (54676982 / 10000000000000) := DeltaK10_le

/-- The cap used by Theorem 8.12 at `k = 10`. -/
theorem deltaCap10 : DeltaCap 10 (72522426 / 10000000000000) := by
  unfold DeltaCap
  have := DeltaK10_le
  linarith

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`, with the cap proved: `≤ 4.4031%`.** -/
theorem thm_fixed_uncond_k10_325_cert (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : SecondMomentBound 10 ε₀ (325 / 100)) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44031 / 1000000 + ε) * (X / 2) :=
  thm_fixed_uncond_k10_325 ε₀ hε₀ h1 h2 deltaCap10

/-- **Theorem 8.12 at `k = 10`, published inputs only, with the cap proved: `≤ 5.4692%`.** -/
theorem thm_fixed_uncond_k10_PR_cert (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : PRIILemma9 10 ε₀) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (54692 / 1000000 + ε) * (X / 2) :=
  thm_fixed_uncond_k10_PR ε₀ hε₀ h1 h2 deltaCap10

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`, from the circle-method inputs, with the cap proved.** -/
theorem thm_fixed_uncond_k10_cert (ε₀ : ℝ) (hε₀ : ε₀ < 1) (A₁ : ℝ)
    (hA : A₁ ≤ 25569 / 10000) (h1 : FirstMomentInput 10 ε₀)
    (hMaj : MajorArcInput 10 ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44031 / 1000000 + ε) * (X / 2) :=
  thm_fixed_uncond_k10 ε₀ hε₀ A₁ hA h1 hMaj hSeed hPair hSing hDiag hMin hLarge deltaCap10

/-! ## Sharper headlines from the proved cap -/

/-- `F(Δ, c, 10)` at the proved cap: `≤ 4.4029%` (`c = 3.25`) and `≤ 5.4691%` (`c = 4.0826`). -/
theorem headline_k10_sharp {Δ : ℝ} (h0 : 0 ≤ Δ) (h : Δ ≤ (54676982 / 10000000000000 : ℝ)) :
    uncondF Δ (325 / 100) 10 ≤ 44029 / 1000000 ∧ uncondF Δ (40826 / 10000) 10 ≤ 54691 / 1000000 := by
  constructor
  · refine table_step 10 h0 h (by norm_num) ?_
    unfold uncondF rhoU; norm_num
  · refine table_step 10 h0 h (by norm_num) ?_
    unfold uncondF rhoU; norm_num

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`, with the proved cap: `≤ 4.4029%`.** -/
theorem thm_fixed_uncond_k10_325_sharp (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : SecondMomentBound 10 ε₀ (325 / 100)) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44029 / 1000000 + ε) * (X / 2) := by
  intro ε hε
  have hn := (headline_k10_sharp (DeltaK_nonneg 10) DeltaK10_le).1
  filter_upwards [thm_fixed_uncond_of 10 ε₀ hε₀ _ (by norm_num) h1 h2 ε hε,
    eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- **Theorem 8.12 at `k = 10`, published inputs only, with the proved cap: `≤ 5.4691%`.** -/
theorem thm_fixed_uncond_k10_PR_sharp (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : PRIILemma9 10 ε₀) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (54691 / 1000000 + ε) * (X / 2) := by
  intro ε hε
  have hn := (headline_k10_sharp (DeltaK_nonneg 10) DeltaK10_le).2
  filter_upwards [thm_fixed_uncond_PR 10 ε₀ hε₀ h1 h2 ε hε, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`, from the circle-method inputs, with the proved cap:
`≤ 4.4029%`.** -/
theorem thm_fixed_uncond_k10_sharp (ε₀ : ℝ) (hε₀ : ε₀ < 1) (A₁ : ℝ)
    (hA : A₁ ≤ 25569 / 10000) (h1 : FirstMomentInput 10 ε₀)
    (hMaj : MajorArcInput 10 ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44029 / 1000000 + ε) * (X / 2) :=
  thm_fixed_uncond_k10_325_sharp ε₀ hε₀ h1
    (secondMoment_325 10 (by norm_num) ε₀ A₁ hA hMaj hSeed hPair hSing hDiag hMin hLarge)

end Erdos10.Delta10
