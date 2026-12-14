import E5.CarryMarkovFourier
import E5.CarryWindow

/-! # Trimming the middle and high digit tails with arbitrary word weights -/

namespace E5.Carry.Markov

open Finset

noncomputable section

/-- A strict weighted mass surplus over both tails gives a light prime. -/
theorem exists_light_prime_of_law {n L r : ℕ} (hn : n < 2^(L+1)) (hL : 2*r≤L)
    (hN : 1≤n) (μ : WordLaw r) {v η α : ℝ} (hα₁ : 1/2≤α) (hα₂ : α<1)
    (hgap : (2:ℝ)^(L-2*r)*Real.log (n:ℝ)*
        pairAvg μ (fun t => if (v+η)*(r:ℝ)<(E4.wt t:ℝ) then 1 else 0) +
        Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) <
      pairAvg μ (primeMass n r (windowLo n) n)) :
    ∃ p ∈ Ioc (windowLo n) n, p.Prime ∧ (E4.wt (n-p):ℝ)≤(v+η)*r+α*(L-2*r:ℕ) := by
  classical
  by_contra hnone
  let B := (2:ℝ)^(L-2*r)*Real.log (n:ℝ)
  let E := Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ)
  let bad (t : ℕ) : ℝ := if (v+η)*(r:ℝ)<(E4.wt t:ℝ) then 1 else 0
  have hE : 0≤E := mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by exact_mod_cast hN))
  have hup (t : ℕ) (ht : t<base r) : primeMass n r (windowLo n) n t ≤ B*bad t+E := by
    by_cases hmid : (v+η)*r < (E4.wt t:ℝ)
    · dsimp only [bad]
      rw [ite_eq_left hmid,mul_one]
      exact (window_mass_le hn hL hN ht).trans (le_add_of_nonneg_right hE)
    · dsimp only [bad]
      rw [ite_eq_right hmid,mul_zero,zero_add]
      refine window_mass_high_le hn hL hN ht hα₁ hα₂ (fun p hp => ?_)
      apply lt_of_not_ge
      intro hgood
      obtain ⟨hpI,hpp,_⟩ := mem_windowPrimes hp
      apply hnone
      refine ⟨p,hpI,hpp,?_⟩
      rw [(remainder_decomp hn hL ht hp).2.2]
      push_cast
      exact add_le_add (le_of_not_gt hmid) hgood
  apply (not_le_of_gt hgap)
  calc
    _ ≤ pairAvg μ (fun t => B*bad t+E) := pairAvg_nonneg_mono μ hup
    _ = _ := pairAvg_const_linear μ B E _

end
end E5.Carry.Markov
