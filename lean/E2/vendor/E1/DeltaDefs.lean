import E6.Variance

/-!
E1's definitions of the summands of `Δ_k` and of `Δ_k` itself, copied verbatim from
`E1/VarianceBridge.lean` (E1 final bundle, commit `8168dc2`; the file's `module`/`public section`
header is dropped, the bodies are unchanged).
-/

open Finset Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Erdos10.E1

/-- Exactly the nonnegative `e`-summand in Theorem V; the filter is full
support (`gcd(m,e)=1`). -/
def deltaTerm (k e : ℕ) : ℝ := Erdos10.Variance.cc e *
  ∑ m∈(Finset.range e).filter (fun m => Nat.Coprime m e), ‖Erdos10.Variance.phi e (m:ZMod e)‖^(2*k)

def deltaFactorTerm (k : ℕ) (Q : Finset ℕ) : ℝ :=
  if Q.Nonempty ∧ ∀ q∈Q,q.Prime ∧ 2<q then deltaTerm k (Erdos10.Variance.PP Q) else 0

/-- Global variance constant in the paper: the E6 summands over all nonempty
finite odd-prime factor sets, equivalently over odd squarefree moduli > 1. -/
def delta (k : ℕ) : ℝ := ∑' Q : Finset ℕ, deltaFactorTerm k Q

end Erdos10.E1
