import Mathlib

/-! # Definitions and published inputs for the signed one-prime count -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory
open scoped Topology BigOperators

noncomputable section

def correction : ℝ := 119/200

def signedPoly (z : ℂ) : ℂ := z^9*(z-(correction:ℂ))/(1-(correction:ℂ))

def region (lam : ℝ) (z : ℂ) : Prop :=
  let d := lam^2/2
  z.re≤(d+Real.sqrt (d^2+4*d))/2 ∧ Complex.normSq z≤d/(1+d-z.re)

def deviationRate (lam : ℝ) : ℝ :=
  (1+lam)/2*Real.log (1+lam)+(1-lam)/2*Real.log (1-lam)

def phase (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- Normalized `z_L(α)`: exponents are `1,…,L`, with no zero exponent. -/
def dyadic (L : ℕ) (α : ℝ) : ℂ := (∑ i ∈ range L, phase ((2^(i+1):ℕ)*α))/(L:ℂ)

def exceptional (lam : ℝ) (L : ℕ) : Set ℝ :=
  {α | α∈Set.Icc (0:ℝ) 1 ∧ ¬ region lam (dyadic L α)}

/-- Li–Liu, arXiv:2610.15784v1, Proposition 5.2. Both parameters are fixed before
choosing the implied constant; the bound holds at every positive integer length. -/
def LiLiuProp52 : Prop :=
  ∀ lam : ℝ, 0 < lam → lam < 1 → ∀ ρ : ℝ, 0 < ρ → ρ < deviationRate lam →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℕ, 0 < L →
      volume.real (exceptional lam L) ≤ C * Real.exp (-ρ * (L:ℝ))

def allPrimes (N : ℕ) : Finset ℕ := (range (N+1)).filter Nat.Prime

def pairCount (N h : ℕ) : ℕ :=
  (((allPrimes N) ×ˢ (allPrimes N)).filter (fun pp => pp.1=pp.2+h)).card

def twinConstant : ℝ := ∏' p : ℕ,
  if p.Prime ∧ 2<p then 1-1/((p:ℝ)-1)^2 else 1

def singularSeries (h : ℕ) : ℝ :=
  2*twinConstant*∏ p ∈ h.primeFactors.filter (2<·), ((p:ℝ)-1)/((p:ℝ)-2)

/-- Johnston–Trudgian, arXiv:2605.17825v2, Proposition 2, in the positive even
shift range used here. Both primes are bounded by the single prefix endpoint `N`.
`singularSeries h / 2` is their `C₀ ∏_{p|h,p>2}(p−1)/(p−2)`. -/
def JohnstonTrudgianProp2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ h : ℕ, 0 < h → h < N → Even h →
    (pairCount N h:ℝ) ≤ (67814/10000+ε)*(singularSeries h/2)*(N:ℝ)/(Real.log (N:ℝ))^2

end
end Erdos10.Explicit.Signed
