import E5.Fixed.GRHLean

open E5 MeasureTheory

#check grhSup_fixedResidual
#check prop_8_10_consequently_of_selection
#check prop_8_10_consequently_grhLean

example : ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ lam : ℝ, 73 / 100 ≤ lam →
    ∫⁻ α in levelSet L lam, ENNReal.ofReal (‖fixedResidual L α‖ ^ 2) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((1 - 1 / 100 : ℝ) * L)) :=
  prop_8_10_consequently_grhLean

set_option pp.fullNames true

#print axioms E5.boxes05_ok
#print axioms E5.boxes06_ok
#print axioms E5.boxes07_ok
#print axioms E5.boxes072_ok
#print axioms E5.boxes08_ok
#print axioms E5.boxes073_ok
#print axioms E5.grhSup_of_selection
#print axioms E5.grhSup_fixedResidual
#print axioms E5.prop_8_10_consequently
#print axioms E5.prop_8_10_consequently_of_selection
#print axioms E5.prop_8_10_consequently_grhLean
