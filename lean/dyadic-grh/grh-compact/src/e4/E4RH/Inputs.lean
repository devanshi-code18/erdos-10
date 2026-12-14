import Mathlib
import PrimeNumberTheoremAnd.IEANTN.ZetaDefinitions

/-!
# Named classical inputs for deriving Selberg's mean value from RH

Zeros are counted with multiplicity through PNT+'s `riemannZeta.zeroes_rect`, `riemannZeta.order`
and `riemannZeta.zeroes_sum` (`∑' ρ ∈ zeroes_rect I J, f ρ * order ρ`).

* `LocalZeroCount` (S1): `N(T+1) - N(T) ≪ log(|T|+2)` for the nontrivial zeros
  (Titchmarsh, *The Theory of the Riemann Zeta-Function*, Thm 9.2;
  Davenport, *Multiplicative Number Theory*, Ch. 15).
* `TruncatedExplicitFormula` (S4): for `x ≥ 2`, `T ≥ 2`,
  `ψ(x) = x - Σ_{|γ| ≤ T} x^ρ/ρ + O(x log²(xT)/T + log x)`
  (Davenport Ch. 17; Montgomery–Vaughan, *Multiplicative Number Theory I*, Thm 12.5).
-/

namespace E4RH

open Real Complex

/-- **(S1) Local zero count.** The nontrivial zeros with imaginary part in `[T, T+1]`, counted
with multiplicity, number at most `A log(|T| + 2)`. Titchmarsh Thm 9.2; Davenport Ch. 15. -/
def LocalZeroCount : Prop :=
  ∃ A : ℝ, ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)

/-- **(S4) Truncated explicit formula.** For `x ≥ 2` and `T ≥ 2`,
`|ψ(x) - x + Σ_{0<β<1, |γ| ≤ T} x^ρ/ρ| ≤ C (x log²(xT)/T + log x)`, zeros with multiplicity.
Davenport Ch. 17 (eqs. (9)–(10)); Montgomery–Vaughan Thm 12.5 (there for `ψ₀`; `ψ - ψ₀`, the
constant `log 2π` and `½ log(1 - x⁻²)` are `O(log x)`). -/
def TruncatedExplicitFormula : Prop :=
  ∃ C : ℝ, ∀ x T : ℝ, 2 ≤ x → 2 ≤ T →
    ‖((Chebyshev.psi x : ℝ) : ℂ) - x +
        riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc (-T) T) (fun ρ => (x : ℂ) ^ ρ / ρ)‖ ≤
      C * (x * Real.log (x * T) ^ 2 / T + Real.log x)

end E4RH
