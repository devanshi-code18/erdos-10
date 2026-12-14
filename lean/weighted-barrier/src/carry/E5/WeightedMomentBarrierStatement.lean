import E4.Optim
import E4.Weight

/-! # Proposed exact interface for the weighted short-interval moment barrier

This file defines the target propositions for scoping only. It proves no barrier.
-/

namespace Erdos10.WeightedBarrier

open Filter Finset MeasureTheory
open scoped Classical Topology

noncomputable section

abbrev Weights := ℕ → ℝ

def unitWeights : Weights := fun _ => 1

def BoundedWeights (w : Weights) : Prop :=
  ∀ p : ℕ, p.Prime → 0 ≤ w p ∧ w p ≤ 2

/-- `μ_w((x,y])` for real endpoints, using only actual primes. -/
def mass (w : Weights) (x y : ℝ) : ℝ :=
  ∑ p ∈ (range (⌊y⌋₊ + 1)).filter (fun n : ℕ => n.Prime ∧ x < (n : ℝ)),
    w p * Real.log (p : ℝ)

def PointwiseInput (w : Weights) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ x : ℝ in atTop,
    |mass w 0 x - x| ≤ C * Real.sqrt x * (Real.log (2*x))^2

/-- A single constant and threshold work for all real `1 ≤ h ≤ X`. -/
def Selberg2Input (w : Weights) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ h : ℝ, 1 ≤ h → h ≤ X →
    (∫ x in Set.Icc X (2*X), (mass w x (x+h) - h)^2) ≤ C*X*h*(Real.log X)^2

def tiltSum (w : Weights) (L : ℕ) (z : ℂ) : ℂ :=
  ∑ p ∈ (range (2^L)).filter Nat.Prime, ((w p * Real.log (p : ℝ) : ℝ) : ℂ) * z ^ E4.wt p

def tiltMain (L : ℕ) (z : ℂ) : ℂ := (2*z/(1+z))*(1+z)^L

def tiltArg (ρ φ : ℝ) : ℂ := (ρ : ℂ)*Complex.exp ((φ : ℂ)*Complex.I)

def TiltRange (T : ℝ) (L : ℕ) (ρ φ : ℝ) : Prop :=
  0 < ρ ∧ (416/1000 : ℝ) ≤ ρ/(1+ρ) ∧ ρ/(1+ρ) ≤ 584/1000 ∧
    |φ| ≤ T / Real.sqrt (L : ℝ)

/-- The complex global input; `φ = 0` is the real global input. -/
def TiltInput (w : Weights) : Prop :=
  ∀ A T : ℝ, 0 < A → 0 < T → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop,
    ∀ ρ φ : ℝ, TiltRange T L ρ φ →
      ‖tiltSum w L (tiltArg ρ φ) - tiltMain L (tiltArg ρ φ)‖ ≤
        C*(L : ℝ)^(-A)*‖tiltMain L (tiltArg ρ φ)‖

def CylinderRange (L : ℕ) (P : Finset ℕ) (v : ℕ→Bool) : Prop :=
  P ⊆ range L ∧ 0 ∈ P ∧ L-1 ∈ P ∧ v 0 = true ∧ v (L-1) = true ∧
    (P.card : ℝ) ≤ (21/10000 : ℝ)*(L : ℝ)

/-- Same cylinder as `E5.Transfer.cyl`, without importing the full transfer proof. -/
def cylinder (L : ℕ) (P : Finset ℕ) (v : ℕ→Bool) : Finset ℕ :=
  (range (2^L)).filter (fun p => ∀ i ∈ P, p.testBit i = v i)

/-- The Swaenepoel input is a weighted cardinality, not logarithmic mass. -/
def cylinderCount (w : Weights) (L : ℕ) (P : Finset ℕ) (v : ℕ→Bool) : ℝ :=
  ∑ p ∈ (cylinder L P v).filter Nat.Prime, w p

def cylinderMain (L : ℕ) (P : Finset ℕ) (v : ℕ→Bool) : ℝ :=
  2*((cylinder L P v).card : ℝ)/((L : ℝ)*Real.log 2)

def CylinderInput (w : Weights) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℕ in atTop, ∀ P : Finset ℕ, ∀ v : ℕ→Bool,
    CylinderRange L P v →
      |cylinderCount w L P v - cylinderMain L P v| ≤ ε*cylinderMain L P v

structure InputClass (w : Weights) : Prop where
  bounded : BoundedWeights w
  pointwise : PointwiseInput w
  selberg : Selberg2Input w
  tilts : TiltInput w
  cylinders : CylinderInput w

def TiltPerturbation (w : Weights) : Prop :=
  ∀ T : ℝ, 0 < T → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop,
    ∀ ρ φ : ℝ, TiltRange T L ρ φ →
      ‖tiltSum w L (tiltArg ρ φ) - tiltSum unitWeights L (tiltArg ρ φ)‖ ≤
        C*Real.exp (-δ*(L : ℝ))*‖tiltMain L (tiltArg ρ φ)‖

def CylinderPerturbation (w : Weights) : Prop :=
  ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧ ∀ᶠ L : ℕ in atTop, ∀ P : Finset ℕ, ∀ v : ℕ→Bool,
    CylinderRange L P v →
      |cylinderCount w L P v - cylinderCount unitWeights L P v| ≤
        C*Real.exp (-δ*(L : ℝ))*((cylinder L P v).card : ℝ)/(L : ℝ)

def MersenneExcluded (w : Weights) (c : ℝ) : Prop :=
  ∀ᶠ L : ℕ in atTop, ∀ p : ℕ, p.Prime → p ≤ 2^L-1 → 0 < w p →
    c*(L : ℝ) < (E4.wt (2^L-1-p) : ℝ)

/-- The exact target for v89 Proposition 6.13, including preservation (iii).
The nonpositive `c` cases can follow from the positive case by monotonicity. -/
def WeightedMomentBarrierStatement : Prop :=
  PointwiseInput unitWeights → Selberg2Input unitWeights →
    ∀ c : ℝ, c < E4.cRH → ∃ w : Weights,
      BoundedWeights w ∧ MersenneExcluded w c ∧ PointwiseInput w ∧ Selberg2Input w ∧
        TiltPerturbation w ∧ CylinderPerturbation w

def BudgetEventually (w : Weights) (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ p : ℕ, p.Prime ∧ p ≤ n ∧ 0 < w p ∧
    (E4.wt (n-p) : ℝ) ≤ c*Real.logb 2 (n : ℝ)

/-- No budget strictly below `cRH` follows from the full weight-robust input class.
The ordinary prime input is needed only to ensure the baseline has the named estimates. -/
def NoBlackBoxBelowStatement : Prop :=
  InputClass unitWeights → ∀ c : ℝ, c < E4.cRH →
    ¬ (∀ w : Weights, InputClass w → BudgetEventually w c)

/-- The sharpness clause is an infimum, not attainment at the endpoint. -/
def SharpnessStatement : Prop :=
  InputClass unitWeights → IsLeast
    { c : ℝ | ∀ ε : ℝ, 0 < ε → ∀ w : Weights, InputClass w → BudgetEventually w (c+ε) }
    E4.cRH

end
end Erdos10.WeightedBarrier
