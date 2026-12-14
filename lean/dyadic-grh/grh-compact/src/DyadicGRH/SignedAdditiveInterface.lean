import Mathlib

/-! The all-modulus additive estimate needed for the signed fixed-budget density argument.
The estimate is stated for prefixes, so subtracting two instances yields any required prime window. -/

namespace DyadicGRH

noncomputable section

open Finset

def signedPhase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

def signedPrefixLambda (Y α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊Y⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * signedPhase ((m : ℝ) * α)

def signedPrefixV (Y β : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊Y⌋₊, signedPhase ((m : ℝ) * β)

/-- Uniform prefix estimate on Dirichlet approximation arcs at height `√X`. -/
def SignedAdditiveGRH : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ Y : ℝ, 0 ≤ Y → Y ≤ 2 * X →
    ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt X → ∀ a : ℤ, Int.gcd a q = 1 →
      ∀ β : ℝ, |β| ≤ 1 / ((q : ℝ) * Real.sqrt X) →
        ‖signedPrefixLambda Y ((a : ℝ) / q + β) -
            (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)) : ℂ) * signedPrefixV Y β‖ ≤
          C * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2

end
end DyadicGRH
