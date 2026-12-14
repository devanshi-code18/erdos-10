import Mathlib.Analysis.Analytic.Order
import Mathlib.Data.PNat.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Literature inputs for the growing-budget argument

These five propositions are the named hypotheses (I1)–(I5) in `sections/growing.tex`.
This module does not assert them. Positive existential constants express the uniform
inequalities; the informal claim that the constants are effective is not a Lean
certificate of an algorithm or of numerical values.
-/

namespace E8

open scoped BigOperators

/-- The paper's exponential notation `e(x) = exp(2πix)`. -/
noncomputable def circleExp (x : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I)

/-- Summation over the natural numbers `n ≤ y`; the term at zero vanishes. -/
noncomputable def mangoldtExponentialSum (α y : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊y⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) *
    circleExp ((n : ℝ) * α)

/-- (I1), `vaughan1997`, Theorem 3.1. The same constant works for every cutoff
`y ≥ 1` and every integer numerator and positive denominator satisfying the reduced
approximation condition. The logarithm is natural. -/
def I1 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (y α : ℝ) (a : ℤ) (q : ℕ+),
      1 ≤ y → Nat.Coprime a.natAbs (q : ℕ) →
      |α - (a : ℝ) / ((q : ℕ) : ℝ)| ≤ (((q : ℕ) : ℝ) ^ 2)⁻¹ →
      ‖mangoldtExponentialSum α y‖ ≤
        C * (y / Real.sqrt ((q : ℕ) : ℝ) + y ^ (4 / 5 : ℝ) +
          Real.sqrt (y * ((q : ℕ) : ℝ))) * Real.log (2 * y) ^ 4

/-- Primes `p ≤ 3X` for which the integer `p + d` is a positive prime.
`Int.toNat` sends negative values to zero, so it does not count negative primes.
There is no upper bound on `p + d` in the filter. -/
noncomputable def shiftedPrimePairs (X : ℝ) (d : ℤ) : Finset ℕ := by
  classical
  exact (Finset.range (⌊3 * X⌋₊ + 1)).filter fun p =>
    p.Prime ∧ ((p : ℤ) + d).toNat.Prime

/-- (I2), the two-dimensional Selberg upper-bound sieve, `halberstamrichert1974`.
`X ≥ 2` fixes the large-`X` convention in the paper's big-O statement. The product
is over distinct prime divisors of `|d|`, including 2 when it divides `d`. -/
def I2 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (X : ℝ) (d : ℤ), 2 ≤ X → d ≠ 0 → (d.natAbs : ℝ) ≤ 3 * X →
      ((shiftedPrimePairs X d).card : ℝ) ≤ C * X / Real.log X ^ 2 *
        ∏ p ∈ d.natAbs.primeFactors, (1 + 2 / (p : ℝ))

/-- A nontrivial Dirichlet zero, in the open critical strip. In particular the
trivial zero at zero for even nonprincipal characters is not in an explicit sum
with denominator `ρ`, and the pole at 1 is not treated as a zero. -/
def IsDirichletZero {r : ℕ+} (χ : DirichletCharacter ℂ (r : ℕ)) (ρ : ℂ) : Prop :=
  0 < ρ.re ∧ ρ.re < 1 ∧ χ.LFunction ρ = 0

/-- The actual complex-analytic zero multiplicity, not a parameter supplied by I3
or I4. This natural-valued version is only used at nontrivial zeros. -/
noncomputable def dirichletZeroMultiplicity {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt χ.LFunction ρ

/-- Every zero used by I3/I4 has positive finite analytic order. This is proved
using analyticity off 1, connectedness of the punctured plane, and nonvanishing
at 2, so Mathlib's natural-order convention at infinite order cannot erase a zero. -/
theorem dirichletZeroMultiplicity_pos {r : ℕ+}
    {χ : DirichletCharacter ℂ (r : ℕ)} {ρ : ℂ} (h : IsDirichletZero χ ρ) :
    0 < dirichletZeroMultiplicity χ ρ := by
  have hρ : ρ ∈ ({1}ᶜ : Set ℂ) := by
    intro heq
    have h1 : ρ = 1 := heq
    simpa [h1] using h.2.1
  have h2 : (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) := by simp
  have hA : AnalyticOnNhd ℂ χ.LFunction ({1}ᶜ : Set ℂ) :=
    DifferentiableOn.analyticOnNhd
      (fun z hz => (χ.differentiableAt_LFunction z (.inl hz)).differentiableWithinAt)
      isOpen_compl_singleton
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) _).isPreconnected
  have h2' : analyticOrderAt χ.LFunction (2 : ℂ) = 0 :=
    analyticOrderAt_eq_zero.mpr <| .inr <|
      χ.LFunction_ne_zero_of_one_le_re (.inr (by simp)) (by simp)
  have hfin : analyticOrderAt χ.LFunction ρ ≠ ⊤ :=
    hA.analyticOrderAt_ne_top_of_isPreconnected hpc h2 hρ (by simp [h2'])
  have hnz : analyticOrderAt χ.LFunction ρ ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hA ρ hρ, h.2.2⟩
  exact ENat.toNat_pos hnz hfin

/-- The sharp, inclusive height cutoff in `growing.tex`, with no lower height
cutoff (real nontrivial zeros are included). -/
def truncatedDirichletZeros {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (T : ℝ) : Set ℂ :=
  {ρ | IsDirichletZero χ ρ ∧ |ρ.im| ≤ T}

/-- `ψ(t,χ)` with the unstarred endpoint convention from the paper. -/
noncomputable def characterPsi {r : ℕ+}
    (χ : DirichletCharacter ℂ (r : ℕ)) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (⌊t⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℂ) * χ (n : ZMod (r : ℕ))

/-- (I3), the paper's form of the truncated explicit formula (`kedlaya`). The absolute error constant
is uniform in `r, χ, t, T`. The additive constant depends only on `χ` and is chosen
before both cutoffs. The finite-set witness makes the ordinary finite sum explicit;
each distinct zero is weighted by its analytic order.

Source: Kedlaya, *Notes on analytic number theory*, §11.1 (the explicit formula for
`ψ(x, χ)`, primitive `χ` of level `N`, stated there for integer `x` and `T ≤ x`, with error
`O(x T⁻¹ log²(Nx))` uniform in `N` apart from `b(χ)`); for real `x`, the proof of
Theorem 10.1 (von Mangoldt's formula, real `x ≥ 2`) with Lemma 10.2 (truncated Perron
integral, real `y`), which §11.1 says carries over to `L(s, χ)`. The only change at real
`x` is the Perron truncation term `(log x) · min{1, x/(T⟨x⟩)}` of Theorem 10.1, whose
estimate uses only `|χ(n)Λ(n)| ≤ Λ(n)`; for `2 ≤ T ≤ t` it is at most
`log t ≤ (t/T) log²(rt)`. The same bound absorbs `-(1-a) log t` for even `χ`, the
trivial-zero series, the endpoint weight `Λ(t)/2`, and the zeros with `|Im ρ| = T`
(`O(log(rT))` of them by Kedlaya's Lemma 11.1, each of size at most `t/T`). At conductor one
this is Theorem 10.1 itself. The zero-count-per-unit-height statement (Kedlaya's
Lemma 11.1) is not part of the displayed I3 formula; it is I6. -/
def I3 : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (r : ℕ+) (χ : DirichletCharacter ℂ (r : ℕ)), χ.IsPrimitive →
      ∃ B : ℂ, ∀ (t T : ℝ), 2 ≤ T → T ≤ t →
        ∃ hZ : (truncatedDirichletZeros χ T).Finite,
          ‖characterPsi χ t -
            ((if (r : ℕ) = 1 then (t : ℂ) else 0) -
              (∑ ρ ∈ hZ.toFinset, (dirichletZeroMultiplicity χ ρ : ℂ) *
                Complex.cpow (t : ℂ) ρ / ρ) + B)‖ ≤
            C * (t / T) * Real.log (((r : ℕ) : ℝ) * t) ^ 2

/-- A zero occurrence is a conductor, a character, a location, and a zero-based
index less than the multiplicity. Equal locations for different characters count
separately, just as in the product of L-functions. -/
abbrev DirichletZeroOccurrence := Σ r : ℕ+, DirichletCharacter ℂ (r : ℕ) × ℂ × ℕ

/-- Closed real-part and height thresholds as printed in the paper. -/
def densityZeroOccurrences (σ Q : ℝ) : Set DirichletZeroOccurrence :=
  { z | ((z.1 : ℕ) : ℝ) ≤ Q ∧ z.2.1.IsPrimitive ∧ IsDirichletZero z.2.1 z.2.2.1 ∧
    σ ≤ z.2.2.1.re ∧ |z.2.2.1.im| ≤ Q ∧
    z.2.2.2 < dirichletZeroMultiplicity z.2.1 z.2.2.1 }

/-- (I4), Jutila as quoted by Thorner–Zaman, `thornerzaman2024`, (1.4):
`N(σ, Q) ≤ c(ε) Q^{(6+ε)(1-σ)}` for `σ ≥ 4/5`, `Q ≥ 3`, where `N(σ, Q)` counts zeros
with `Re ρ > σ`. Here zeros with `Re ρ ≥ σ` are counted, and only for `4/5 < σ`. This
follows from (1.4): apply it at `σ' = 4/5` when `σ` is close to `4/5`, and otherwise at
some `σ' ∈ [4/5, σ)` with `(6 + ε/2)(1-σ') ≤ (6+ε)(1-σ)`. The endpoint `σ = 4/5` is
excluded because (1.4) does not count zeros on the line `Re ρ = 4/5`. There is no
exception for a real zero. Extended cardinality of
zero occurrences cannot silently truncate an infinite set; rounding down the
nonnegative real bound preserves the integer count inequality. -/
def I4 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (σ Q : ℝ), (4 / 5 : ℝ) < σ → 3 ≤ Q →
      (densityZeroOccurrences σ Q).encard ≤
        (⌊C * Q ^ ((6 + ε) * (1 - σ))⌋₊ : ℕ∞)

/-- (I5), the bounded-height zero-free region of ζ and absence of real zeros
on `(0,1)`. For the region see N. D. Elkies, Math 229, *A zerofree region for
ζ(s)*, https://people.math.harvard.edu/~elkies/M229.20/free.pdf . The real
nonvanishing also follows from the alternating zeta series. The width is
uniform over zeros at the given height bound; the paper gives no formula for it.
The pole at 1 is explicitly excluded, rather than relying on Mathlib's
 totalized value there. -/
def I5 : Prop :=
  (∀ H : ℝ, 0 ≤ H → ∃ δ : ℝ, 0 < δ ∧
    ∀ ρ : ℂ, ρ ≠ 1 → |ρ.im| ≤ H → riemannZeta ρ = 0 →
      ρ.re ≤ 1 - δ) ∧
  (∀ σ : ℝ, 0 < σ → σ < 1 → riemannZeta (σ : ℂ) ≠ 0)

end E8
