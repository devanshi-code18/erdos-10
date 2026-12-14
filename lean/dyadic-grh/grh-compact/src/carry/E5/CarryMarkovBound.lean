import E5.CarryMarkovCore
import E5.CarryMarkovBudget
import E5.CarryMarkovWitness
import E5.CarryMarkovLaw

/-! # The checked fourth-order carry bound from the dyadic character estimate -/

namespace E5.Carry.Markov

/-- Analytic extraction and the rational witness are separate from the Markov tails. -/
theorem carryBound_023460702_of_grhchar2 (hG : E5.Cyl.GRHchar2) :
    CarryBound (23460702/100000000) := by
  have hEntropy : collisionExponent4 < source4.entropy :=
    collisionExponent4_lt.trans source4_entropy_lower
  have hOutput : source4.outputRate ≤ outputUpper4 := source4_output_upper.le
  have hLaw := sourceLaw_of_binarySource source4 collisionExponent4_nonneg hEntropy hOutput tailMargin4_pos
  exact carryBound_of_wordLaw (dyadicPrimeCharInterval_of_grhchar2 hG) hLaw
    collisionExponent4_nonneg collisionExponent4_le_log_two blockRate4_pos blockRate4_le
    tailMargin4_pos tailMargin4_lt (by norm_num) entropy_slack4 tail_cost4

lemma bound_mono {c c' : ℝ} (hc : c≤c') (h : CarryBound c) : CarryBound c' := by
  obtain ⟨N,hN⟩ := h
  refine ⟨max N 1,fun n hn => ?_⟩
  obtain ⟨p,hp,hwin,hpn,hw⟩ := hN n ((le_max_left _ _).trans hn)
  have hn' : (1:ℝ)≤n := by exact_mod_cast ((le_max_right N 1).trans hn)
  have hlog : 0≤Real.logb 2 (n:ℝ) := by
    unfold Real.logb
    exact div_nonneg (Real.log_nonneg hn') (Real.log_nonneg (by norm_num))
  exact ⟨p,hp,hwin,hpn,hw.trans (mul_le_mul_of_nonneg_right hc hlog)⟩

theorem carryBound_0234608_of_grhchar2 (hG : E5.Cyl.GRHchar2) : CarryBound (234608/1000000) :=
  bound_mono (by norm_num) (carryBound_023460702_of_grhchar2 hG)

end E5.Carry.Markov
