import E5.CarryMarkovInterface

/-! # Rational constants for the fourth-order carry witness -/

namespace E5.Carry.Markov

open Real

noncomputable def entropyLower4 : ℝ := 444661472391/10^12 * Real.log 2
noncomputable def collisionExponent4 : ℝ := (444661472391/10^12-1/10^9) * Real.log 2
noncomputable def outputUpper4 : ℝ := 174448124667/10^12
noncomputable def blockRate4 : ℝ := 8036835563/25000000000
noncomputable def tailMargin4 : ℝ := 1/10^9

lemma collisionExponent4_nonneg : 0 ≤ collisionExponent4 := by
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  unfold collisionExponent4
  exact mul_nonneg (by norm_num) hlog

lemma collisionExponent4_le_log_two : collisionExponent4 ≤ Real.log 2 := by
  have hlog : 0 ≤ Real.log (2:ℝ) := Real.log_nonneg (by norm_num)
  unfold collisionExponent4
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (by norm_num : (444661472391/10^12-1/10^9:ℝ)≤1) hlog

lemma collisionExponent4_lt : collisionExponent4 < entropyLower4 := by
  unfold collisionExponent4 entropyLower4
  exact mul_lt_mul_of_pos_right (by norm_num) (Real.log_pos (by norm_num))

lemma blockRate4_pos : 0 < blockRate4 := by norm_num [blockRate4]
lemma blockRate4_le : blockRate4 ≤ 1/3 := by norm_num [blockRate4]
lemma tailMargin4_pos : 0 < tailMargin4 := by norm_num [tailMargin4]
lemma tailMargin4_lt : tailMargin4 < 1/2 := by norm_num [tailMargin4]

lemma entropy_slack4 : blockRate4*(2*Real.log 2-collisionExponent4)<Real.log 2/2 := by
  have hlog : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  unfold blockRate4 collisionExponent4
  rw [show (2*Real.log 2-(444661472391/10^12-1/10^9)*Real.log 2:ℝ) =
    (2-(444661472391/10^12-1/10^9))*Real.log 2 by ring, ← mul_assoc,
    show Real.log 2/2=(1/2)*Real.log 2 by ring]
  exact mul_lt_mul_of_pos_right (by norm_num) hlog

lemma tail_cost4 : 1/2+tailMargin4+(outputUpper4+tailMargin4-2*(1/2+tailMargin4))*blockRate4 <
    (23460702/100000000:ℝ) := by
  norm_num [tailMargin4,outputUpper4,blockRate4]

end E5.Carry.Markov
