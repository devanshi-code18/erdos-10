import Main
import DyadicGRH.ZeroData
import DyadicGRH.Assembly

/-! # The growing binary budget, with no analytic hypotheses -/

namespace DyadicGRH

/-- The uniform dyadic estimate follows from the checked Riemann hypotheses. -/
theorem grhchar2_of_grhLean : E5.Cyl.GRHchar2 :=
  grhchar2_of_zeroData riemannHypothesis LFunction_eq_zero_re LFunction_ne_zero_of_half_lt_re
    (primitiveZeroData_of_grh LFunction_eq_zero_re LFunction_ne_zero_of_half_lt_re)

/-- The eventual binary Hamming weight budget `0.2347 log₂ n`. -/
theorem carryBound_02347 : E5.Carry.CarryBound (2347/10000) :=
  E5.Carry.carryBound_02347_of_charPNT grhchar2_of_grhLean

/-- For every sufficiently large `n`, the remainder after some prime `p > 7n/8`
can be written as a sum of at most `0.2347 log₂ n` powers of two. -/
theorem eventually_prime_add_powers_02347 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (p : ℕ) (l : List ℕ), p.Prime ∧ 7*n < 8*p ∧
      n=p+(l.map (fun j => (2:ℕ)^j)).sum ∧ (l.length:ℝ) ≤ (2347/10000:ℝ)*Real.logb 2 (n:ℝ) :=
  E5.Carry.eventually_prime_add_powers_02347 grhchar2_of_grhLean

end DyadicGRH
