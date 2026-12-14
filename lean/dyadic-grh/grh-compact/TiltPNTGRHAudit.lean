import E5.TiltPNTGRH
import E5.TiltAdditiveGRH

open E5 Real Finset ArithmeticFunction
open scoped Classical Topology

#check E5.lemmaGcharRestricted_grhLean
#check E5.lemmaGRestricted_grhLean
#check E5.thm_A3_grhLean
#check E5.thm_A3c_grhLean
#check E5.cor_6_15_v24_grhLean
#check E5.cor_6_16_GRH_grhLean

-- Check the expanded restricted statement, in the same form as the paper.
example : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x →
    ∀ χ : DirichletCharacter ℂ q, ∀ β : ℝ, |β| * √(x : ℝ) ≤ 16 →
      ‖(∑ n ∈ Icc 1 x, (vonMangoldt n : ℂ) * χ (n : ZMod q) * ee ((n : ℝ) * β)) -
        (if χ = 1 then ∑ n ∈ Icc 1 x, ee ((n : ℝ) * β) else 0)‖ ≤
        C * √(x : ℝ) * √(1 + |β| * (x : ℝ)) * Real.log ((q : ℝ) * (x : ℝ)) ^ 2 :=
  lemmaGcharRestricted_grhLean

example : ∃ C : ℝ, ∀ x : ℕ, 2 ≤ x → ∀ q : ℕ, 1 ≤ q → q ≤ x →
    ∀ a : ℤ, Int.gcd a q = 1 → ∀ β : ℝ, |β| * √(x : ℝ) ≤ 16 →
      ‖(∑ n ∈ Icc 1 x, (vonMangoldt n : ℂ) * ee ((n : ℝ) * ((a : ℝ) / q + β))) -
        (moebius q : ℂ) / (q.totient : ℂ) * ∑ n ∈ Icc 1 x, ee ((n : ℝ) * β)‖ ≤
      C * √(q : ℝ) * √(x : ℝ) * √(1 + |β| * (x : ℝ)) * Real.log ((q : ℝ) * (x : ℝ)) ^ 2 :=
  lemmaGRestricted_grhLean

example : TiltPNT (4159/10000) (5841/10000) := thm_A3_grhLean
example : TiltPNTc (4159/10000) (5841/10000) := thm_A3c_grhLean

set_option pp.fullNames true

#print axioms E5.certF_ok
#print axioms E5.certG_ok
#print axioms E5.lemmaGcharRestricted_of_twists
#print axioms E5.lemmaGcharRestricted_grhLean
#print axioms E5.lemmaGRestricted_grhLean
#print axioms E5.thm_A3_grhLean
#print axioms E5.thm_A3c_grhLean
#print axioms E5.cor_6_15_v24_grhLean
#print axioms E5.cor_6_16_GRH_grhLean
