import Mathlib
import Statements

/-!
# Uniform zero-side data for the dyadic prime number estimate

The rectangle used for the primitive nonprincipal characters has real sides `1/10` and `2`.
The principal character is handled separately by the zeta explicit formula. The only zeros
inside this rectangle can be on `Re s = 1/2`, by the public Dirichlet GRH statements.
-/

namespace DyadicGRH

open Complex Finset

noncomputable section

abbrev dyadic (k : ℕ) : ℕ := 2^k

/-- The zeros on the critical line with imaginary part in the closed interval `[a,b]`. -/
def lineZeros {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (a b : ℝ) : Set ℂ :=
  {s | s.re = 1/2 ∧ a ≤ s.im ∧ s.im ≤ b ∧ χ.LFunction s = 0}

/-- Multiplicity at a zero of the primitive nonprincipal Dirichlet L-function. -/
def zeroMult {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction s

/-- The logarithmic derivative of the Dirichlet L-function. -/
def dLogL {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) : ℂ :=
  deriv χ.LFunction s / χ.LFunction s

/-- The uniform logarithmic scale in both conductor and height. -/
def zeroScale (q : ℕ) (t : ℝ) : ℝ := Real.log ((q : ℝ) * (|t|+2))

/-- For primitive nonprincipal dyadic characters, the unit-strip zero count with multiplicity. -/
def PrimitiveLocalCount : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 0 < k → ∀ χ : DirichletCharacter ℂ (dyadic k),
    χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ, ∃ S : Finset ℂ,
      (↑S : Set ℂ) = lineZeros χ t (t+1) ∧
      (∑ s ∈ S, (zeroMult χ s : ℝ)) ≤ C * zeroScale (dyadic k) t

/-- Uniform left edge estimate. The real part `1/10` stays away from all zeros under GRH. -/
def PrimitiveLeftEdge : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 0 < k → ∀ χ : DirichletCharacter ℂ (dyadic k),
    χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
      ‖dLogL χ ((1/10 : ℂ)+(t : ℂ)*I)‖ ≤ C * zeroScale (dyadic k) t

/-- A common safe positive and negative height for the two horizontal edges. -/
def PrimitiveHorizontal : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : ℕ), 0 < k → ∀ χ : DirichletCharacter ℂ (dyadic k),
    χ.IsPrimitive → χ ≠ 1 → ∀ U : ℝ, 3 ≤ U → ∃ T : ℝ, U ≤ T ∧ T ≤ U+1 ∧
      (∀ s ∈ lineZeros χ (-T) T, s.im ≠ T ∧ s.im ≠ -T) ∧
      (∀ σ : ℝ, 1/10 ≤ σ → σ ≤ 2 →
        ‖dLogL χ ((σ : ℂ)+(T : ℂ)*I)‖ ≤ C * (zeroScale (dyadic k) T)^2 ∧
        ‖dLogL χ ((σ : ℂ)-(T : ℂ)*I)‖ ≤ C * (zeroScale (dyadic k) T)^2)

/-- The zero data used by the truncated Perron and contour argument. -/
structure PrimitiveZeroData : Prop where
  localCount : PrimitiveLocalCount
  leftEdge : PrimitiveLeftEdge
  horizontal : PrimitiveHorizontal

end
end DyadicGRH
