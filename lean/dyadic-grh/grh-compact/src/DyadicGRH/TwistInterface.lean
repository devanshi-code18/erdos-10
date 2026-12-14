import DyadicGRH.SignedAdditiveInterface

/-!
# Per-character interface for the additive-twist GRH bridge

* `NonprincipalTwistBound` (E0): twisted prime sums for every nonprincipal `χ mod q`.
* `PrincipalTwistBound` (E3): the principal character, compared with the plain exponential sum.
* `signedAdditiveGRH_of_twists : NonprincipalTwistBound → PrincipalTwistBound → SignedAdditiveGRH` (E3):
  Gauss-sum expansion `e(am/q) = φ(q)⁻¹ Σ_χ τ(χ) χ̄(am)` for `(m, q) = 1`, Parseval
  `Σ_χ |τ(χ)|² = φ(q)²`, Cauchy–Schwarz, the `(m, q) > 1` terms, and the small-`X`/range bookkeeping.

Error shape, for `Y ≥ 2`, every real `β` and `ℓ = log(qY)`:
`√Y·√(1 + |β|Y)·ℓ² + Y^{1/10}·(1 + |β|Y)·ℓ²`.
The second term comes from the contour at `Re s = 1/10`; on the arcs of `SignedAdditiveGRH`
(`q ≤ √X`, `|β| ≤ 1/(q√X)`, `Y ≤ 2X`) it is `≪ √X·√(1 + |β|X)`.
-/

namespace DyadicGRH

noncomputable section

open Finset

/-- `Σ_{1 ≤ m ≤ Y} Λ(m) χ(m) e(mβ)`. -/
def twistedSum {q : ℕ} (χ : DirichletCharacter ℂ q) (Y β : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 ⌊Y⌋₊, (ArithmeticFunction.vonMangoldt m : ℂ) * χ (m : ZMod q) * signedPhase ((m : ℝ) * β)

/-- The error envelope `√Y·√(1+|β|Y)·log²(qY) + Y^{1/10}·(1+|β|Y)·log²(qY)`. -/
def twistEnvelope (q : ℕ) (Y β : ℝ) : ℝ :=
  Real.sqrt Y * Real.sqrt (1 + |β| * Y) * Real.log ((q : ℝ) * Y) ^ 2 +
    Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * Real.log ((q : ℝ) * Y) ^ 2

/-- **(E0)** Nonprincipal characters, under GRH. -/
def NonprincipalTwistBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
    ∀ Y : ℝ, 2 ≤ Y → ∀ β : ℝ, ‖twistedSum χ Y β‖ ≤ C * twistEnvelope q Y β

/-- **(E3)** The principal character, under RH. -/
def PrincipalTwistBound : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 1 ≤ q → ∀ Y : ℝ, 2 ≤ Y → ∀ β : ℝ,
    ‖twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β‖ ≤ C * twistEnvelope q Y β

end

end DyadicGRH
