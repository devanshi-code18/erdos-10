import E6.GRH
import E6.PRWindowTuples

/-! # Shared exact normalizations for the Ramanujan model of Theorem 8.8 -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance
open scoped Classical Topology
noncomputable section

/-- The main arithmetic quantity for both the model square and the mixed moment.
The odd moduli, full ordered-tuple exponent length and original cutoff are kept. -/
def fixedRQArithmetic (k : ℕ) (δ X : ℝ) : ℝ :=
  ∑ q∈Erdos10.GRH.Qset (X^((1:ℝ)/4-δ)), ∑ b∈Erdos10.GRH.cop q,
    (Erdos10.GRH.cq q)^2*‖dyadic (Lx k X) ((b:ℝ)/q)‖^(2*k)

def fixedTupleCount (k : ℕ) (X : ℝ) : ℝ := (tupleShifts k X).length

def fixedRQNorm (k : ℕ) (δ X : ℝ) (n : ℕ) : ℝ := RQ k δ X n/fixedTupleCount k X

def fixedRNorm (k : ℕ) (X : ℝ) (n : ℕ) : ℝ := Rsum (tupleShifts k X) n/fixedTupleCount k X

def fixedRQSquare (k : ℕ) (δ X : ℝ) : ℝ := (∑ n∈targets X,(fixedRQNorm k δ X n)^2)/X

def fixedRQM (k : ℕ) (δ X : ℝ) : ℝ := (∑ n∈targets X,fixedRNorm k X n*fixedRQNorm k δ X n)/X

lemma fixedTupleCount_eq (k : ℕ) (X : ℝ) : fixedTupleCount k X=(Lx k X:ℝ)^k := by
  simp [fixedTupleCount,tupleShifts_length]

lemma eventually_fixedTupleCount_pos (k : ℕ) : ∀ᶠ X : ℝ in atTop,0<fixedTupleCount k X := by
  filter_upwards [eventually_tupleShifts_length k] with X hX
  unfold fixedTupleCount
  exact_mod_cast (show 0<(tupleShifts k X).length by omega)

end
end Erdos10.Explicit.Signed
