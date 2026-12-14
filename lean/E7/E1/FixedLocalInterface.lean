module
public import E1.Effectivity
@[expose] public section

open Finset MeasureTheory Filter Topology Set
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- Positive exponents in the `[1,L]^k` box of Section 8. The sums index
ordered tuples, so equal shifts retain their representation multiplicities. -/
def fixedShift (k L : ℕ) (a : Fin k→Fin L) : ℕ := ∑ i,2^((a i).val+1)

/-- The paper's `⌊log₂(X/(4k))⌋`, truncated at zero before the asymptotic range. -/
def exponentBoxLength (k X : ℕ) : ℕ := Nat.log 2 (X/(4*k))

/-- Product defining the twin-prime constant `C₂` (odd primes only). -/
def twinConstant : ℝ := ∏' p : OddPrime, (1-1/((p.val:ℝ)-1)^2)

/-- Hardy–Littlewood singular series for the nonzero even differences of
Section 8. The diagonal is excluded separately before evaluating this formula. -/
def fixedSingularSeries (h : ℤ) : ℝ := 2*twinConstant*
  ∑ q∈h.natAbs.divisors.filter (fun q => Odd q ∧ Squarefree q), Erdos10.Variance.ww q

def distinctPairs (k L : ℕ) : Finset ((Fin k→Fin L)×(Fin k→Fin L)) :=
  univ.filter (fun aa => fixedShift k L aa.1 ≠ fixedShift k L aa.2)

/-- Hypothesis 8.2, one-sided Hardy–Littlewood averaged over the actual
ordered shifts. The inner interval is written in the target variable `n`,
so `m = n-s(a)` ranges over the shifted interval of length `X`. All diagonal
pairs (`s(a)=s(a')`, not just `a=a'`) are omitted. -/
def AveragedHardyLittlewood : Prop := ∀ k : ℕ, 2≤k → ∀ ε : ℝ, 0<ε →
  ∀ᶠ X : ℕ in atTop,
    let L := exponentBoxLength k X
    (∑ aa∈distinctPairs k L, ∑ n∈Ioc X (2*X),
       ArithmeticFunction.vonMangoldt (n-fixedShift k L aa.1) *
         ArithmeticFunction.vonMangoldt (n-fixedShift k L aa.2)) ≤
    (1+ε)*(X:ℝ)*∑ aa∈distinctPairs k L,fixedSingularSeries
      ((fixedShift k L aa.1:ℤ)-(fixedShift k L aa.2:ℤ))

/-- Representability by an odd prime and at most `k` powers of two. Repeated
exponents and the empty sum are allowed. -/
def oddPrimeRepresented (k n : ℕ) : Prop := ∃ p j : ℕ, p.Prime ∧ Odd p ∧ j≤k ∧
  ∃ a : Fin j→ℕ, n=p+∑ i,2^(a i)

/-- The paper's `F_k(X)` on exactly `(X,2X]` and odd targets. -/
def oddFailures (k X : ℕ) : Finset ℕ := (Finset.Ioc X (2*X)).filter (fun n => Odd n ∧ ¬oddPrimeRepresented k n)

/-- `|F_k(X)|/(X/2)`, with the usual asymptotic normalization for odd integers. -/
def dyadicOddFailureDensity (k X : ℕ) : ℝ := 2*((oddFailures k X).card:ℝ)/(X:ℝ)

/-- The two arithmetic density conclusions of Theorem 8.3 needed by 8.17.
The lower estimate is unconditional. The upper estimate is quantified over
the exact averaged Hardy–Littlewood Hypothesis 8.2 above. Measurable a.e.
convergence of the common `densityLimit` is already a proved theorem in E1;
8.3(c), (d), and L² convergence are not part of this interface. -/
def FixedLocal83Interface : Prop :=
  (∀ (k : ℕ), 2≤k → ∀ ε : ℝ, 0<ε →
    ∀ᶠ X : ℕ in atTop, piCov k-ε≤dyadicOddFailureDensity k X) ∧
  (AveragedHardyLittlewood → ∀ k : ℕ, 2≤k → ∀ ε : ℝ, 0<ε →
    ∀ᶠ X : ℕ in atTop,
      dyadicOddFailureDensity k X≤residueMeasure.real {r | densityLimit k r=0}+ε)

/-- The local comparison plus the proved atom identity give the exact
limit of the dyadic failure densities, not just an upper bound. -/
theorem fixed_density_dyadic (hm : MertensReciprocal) (hl : MertensLogPrime)
    (hLocal : FixedLocal83Interface) (hHL : AveragedHardyLittlewood) (k : ℕ) (hk : 2≤k) :
    Tendsto (dyadicOddFailureDensity k) atTop (𝓝 (piCov k)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := fixed_romanoff hm hl k (by omega)
  filter_upwards [hLocal.1 k hk (ε/2) (by positivity),hLocal.2 hHL k hk (ε/2) (by positivity)] with X hLo hHi
  rw [h] at hHi
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith only [hLo,hHi,hε]

end Erdos10.E1
