module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Exact arithmetic for the fixed carry-convolution witness. -/

public section

namespace E5.Carry

open Real

-- The partial sums use z = (x - 1) / (x + 1). All endpoints are exact rationals.
private theorem log_125_div_91_lower :
    (11661084737 / 36733201920 : ℝ) ≤ log (125 / 91) := by
  have h := sum_range_le_log_div (x := (17 / 108 : ℝ)) (by norm_num) (by norm_num) 3
  rw [show (1 + 17 / 108) / (1 - 17 / 108) = (125 / 91 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem log_1000_div_909_lower :
    (1991284568 / 20870797287 : ℝ) ≤ log (1000 / 909) := by
  have h := sum_range_le_log_div (x := (91 / 1909 : ℝ)) (by norm_num) (by norm_num) 2
  rw [show (1 + 91 / 1909) / (1 - 91 / 1909) = (1000 / 909 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

-- Five terms and the geometric remainder bound at z = 1/3.
private theorem log_two_upper : log 2 ≤ (17190739 / 24800580 : ℝ) := by
  have h := log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 5
  rw [show (1 + 1 / 3) / (1 - 1 / 3) = (2 : ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

/-- Binary entropy in bits at the fixed input density, with rational slack. -/
theorem carryEntropy_091 : (43977 / 100000 : ℝ) < binEntropy (91 / 1000) / log 2 := by
  have h2 : 0 < log (2 : ℝ) := log_pos (by norm_num)
  apply (lt_div_iff₀ h2).2
  have hx : log ((91 / 1000 : ℝ)⁻¹) = 3 * log 2 + log (125 / 91) := by
    rw [show (91 / 1000 : ℝ)⁻¹ = 2 ^ (3 : ℕ) * (125 / 91) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have hy : -log (909 / 1000 : ℝ) = log (1000 / 909) := by
    rw [← log_inv, show (909 / 1000 : ℝ)⁻¹ = 1000 / 909 by norm_num]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_inv] at hx ⊢
  rw [show (1 - 91 / 1000 : ℝ) = 909 / 1000 by norm_num]
  linarith only [hx, hy, log_125_div_91_lower, log_1000_div_909_lower, log_two_upper]

/-- Positive slack in the character prime estimate's exponent comparison. -/
theorem carryGRHSlack_091 :
    (43471 / 5000000000 : ℝ) <
      1 / 2 - (16023 / 50000) * (2 - binEntropy (91 / 1000) / log 2) := by
  linarith only [carryEntropy_091]

local notation "witnessU" => (91 / 1000 : ℝ)
local notation "witnessRho" => (16023 / 50000 : ℝ)
local notation "witnessEta" => (1 / 100000 : ℝ)
local notation "witnessV" =>
  (2 * witnessU - witnessU ^ 2 / ((1 - witnessU) ^ 2 + witnessU ^ 2))
local notation "witnessCost" =>
  (witnessRho * (witnessV + witnessEta) + (1 - 2 * witnessRho) * (1 / 2 + witnessEta))

/-- Exact carry-adjusted output density. -/
theorem carryRate_091 : witnessV = (35902321 / 208640500 : ℝ) := by
  norm_num

/-- Exact cost with both tail tolerances, before floors and parity adjustments. -/
theorem carryTailCost_091_eq : witnessCost = (489659909533137 / 2086405000000000 : ℝ) := by
  rw [carryRate_091]
  norm_num

/-- The exact cost leaves strict room below the advertised budget. -/
theorem carryTailCost_091 : witnessCost < (2347 / 10000 : ℝ) := by
  rw [carryTailCost_091_eq]
  norm_num

end E5.Carry
