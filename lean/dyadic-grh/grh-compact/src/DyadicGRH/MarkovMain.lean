import DyadicGRH.Main
import E5.CarryMarkovBound

/-! # The finite-memory growing binary budget with no analytic hypotheses -/

namespace DyadicGRH

/-- The exact fourth-order certified coefficient. -/
theorem carryBound_023460702 : E5.Carry.CarryBound (23460702/100000000) :=
  E5.Carry.Markov.carryBound_023460702_of_grhchar2 grhchar2_of_grhLean

/-- The requested convenient rounded-up coefficient. -/
theorem carryBound_0234608 : E5.Carry.CarryBound (234608/1000000) :=
  E5.Carry.Markov.carryBound_0234608_of_grhchar2 grhchar2_of_grhLean

/-- The exact coefficient, in prime-plus-powers form. -/
theorem eventually_prime_add_powers_023460702 :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (p : ℕ) (l : List ℕ), p.Prime ∧ 7*n < 8*p ∧
      n=p+(l.map (fun j => (2:ℕ)^j)).sum ∧ (l.length:ℝ) ≤ (23460702/100000000:ℝ)*Real.logb 2 (n:ℝ) := by
  obtain ⟨N,hN⟩ := carryBound_023460702
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨p,hp,hwin,hpn,hwt⟩ := hN n hn
  obtain ⟨l,hl,hs⟩ := E5.Carry.exists_binary_exponents (n-p)
  exact ⟨p,l,hp,hwin,by omega,by simpa only [hl] using hwt⟩

end DyadicGRH
