import E5.A3Tthm
import E5.TiltCharacterGRH

/-! # Tilted prime number theorems using the restricted GRH bridge -/

namespace E5
open Real Finset Filter
open scoped Classical Topology

/-- The real tilted prime number theorem on the original slack window. -/
theorem thm_A3_grhLean : TiltPNT (4159 / 10000) (5841 / 10000) :=
  thm_A3_of_restricted lemmaGcharRestricted_grhLean

/-- The complex tilted prime number theorem on the same slack window. -/
theorem thm_A3c_grhLean : TiltPNTc (4159 / 10000) (5841 / 10000) :=
  thm_A3c_of_restricted lemmaGcharRestricted_grhLean

/-- The original upper and lower digit-count large deviations. -/
theorem cor_6_15_v24_grhLean :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L →
      (∀ lam : ℝ, 1 / 2 < lam → lam ≤ 584 / 1000 →
        |Real.logb 2 (countGe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) ∧
      (∀ lam : ℝ, 416 / 1000 ≤ lam → lam < 1 / 2 →
        |Real.logb 2 (countLe L lam) - L * H2 lam| ≤ C * √(L * Real.log L)) :=
  cor_6_15_v24_of_restricted lemmaGcharRestricted_grhLean

/-- The original tilted central limit theorem, with no analytic premise. -/
theorem cor_6_16_GRH_grhLean (q : ℝ) (hq1 : 416 / 1000 ≤ q) (hq2 : q ≤ 584 / 1000)
    (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun L : ℕ => (∑ p ∈ (primesBelow L).filter (fun p => L * q + a * √(L * q * (1 - q)) ≤ (s2 p : ℝ) ∧
        (s2 p : ℝ) ≤ L * q + b * √(L * q * (1 - q))), Real.log p * (q / (1 - q)) ^ s2 p) / mainT L (q / (1 - q)))
      atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Icc a b)).toReal)) :=
  cor_6_16_GRH_of_restricted lemmaGcharRestricted_grhLean q hq1 hq2 a b hab

end E5
