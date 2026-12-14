import E6.SignedArcs
import DyadicGRH.SignedAdditiveInterface

/-! # Prime-window model for the additive GRH input -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Classical Topology

noncomputable section

def modelRange (w : Layout) (X : ℝ) : Finset ℕ :=
  match w with
  | .window => Ioc ⌊X-10*((2^bitLength X:ℕ):ℝ)⌋₊ ⌊2*X⌋₊
  | .prefix => Icc 1 ⌊X⌋₊

def V (w : Layout) (X β : ℝ) : ℂ := ∑ n∈modelRange w X, phase ((n:ℝ)*β)

def arcCoeff (q : ℕ) : ℂ := (((ArithmeticFunction.moebius q:ℝ)/(Nat.totient q:ℝ)):ℂ)

def PrimeAdditiveEstimate (w : Layout) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ q : ℕ, 1≤q → (q:ℝ)≤Real.sqrt X → ∀ a : ℤ, Int.gcd a q=1 →
    ∀ β : ℝ, |β|≤1/((q:ℝ)*Real.sqrt X) →
      ‖S w X ((a:ℝ)/q+β)-arcCoeff q*V w X β‖≤
        C*Real.sqrt ((q:ℝ)*X)*Real.sqrt (1 + |β| * X)*Real.log X^2

/-- Reduced arc centers on `[0,1]`; for `q=1` both 0 and 1 occur. -/
def arcCenters (X : ℝ) : Finset (ℕ×ℕ) :=
  ((Icc 1 ⌊cutoff X⌋₊) ×ˢ (range (⌊cutoff X⌋₊+1))).filter
    (fun p => p.2≤p.1 ∧ Nat.Coprime p.2 p.1)

def center (u : ℕ×ℕ) : ℝ := (u.2:ℝ)/u.1

def arcCell (X : ℝ) (u : ℕ×ℕ) : Set ℝ := unitInterval ∩ arc X u.1 u.2

def arcBeta (X : ℝ) (u : ℕ×ℕ) : Set ℝ := {β | center u+β∈arcCell X u}

def modelError (w : Layout) (X : ℝ) : ℝ :=
  ∑ u∈arcCenters X, ∫ β in arcBeta X u,
    ‖S w X (center u+β)-arcCoeff u.1*V w X β‖^2

def MajorErrorBound (w : Layout) : Prop :=
  ∀ ε > 0, ∀ᶠ X : ℝ in atTop, modelError w X≤ε*X

end
end Erdos10.Explicit.Signed
