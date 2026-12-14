import Mathlib

/-!
Vendored verbatim from cluster E1 (`E1/Mertens.lean`) so that
all clusters share one Mertens input. Only the `module`/`public` header syntax is dropped.
-/

open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Mertens' second theorem, standard bounded-error form for the reciprocal
sum over primes (Mertens, J. Reine Angew. Math. 78 (1874), 46–62). -/
def MertensReciprocal : Prop := ∃ C : ℝ, 0≤C ∧ ∀ x : ℝ, 2≤x →
    |(∑ p∈Nat.primesLE ⌊x⌋₊, (1:ℝ)/p)-Real.log (Real.log x)| ≤ C

end Erdos10.E1
