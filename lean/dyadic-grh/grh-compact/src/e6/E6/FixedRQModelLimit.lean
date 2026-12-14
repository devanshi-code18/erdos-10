import E6.FixedRQArithmetic
import E6.FixedRQDeduction
import E6.FixedGRHConsequences

/-! # Exact limiting moments of the original window model -/

namespace Erdos10.Explicit.Signed
open Filter Erdos10.Variance
open scoped Topology
noncomputable section

/-- The exact Ramanujan model square has the original arithmetic main term. -/
theorem fixed_model_square_limit {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/5000) :
    Tendsto (fixedRQSquare k δ) atTop (nhds (2*(1+DeltaK k))) :=
  fixedRQSquare_limit (by omega : 0<k) hδ (by linarith) (tendsto_fixedRQArithmetic hk hδ hδ')

/-- The exact mixed moment, with the additive estimate from the public pin, has the same limit. -/
theorem fixed_mixed_moment_limit {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/5000) :
    Tendsto (fixedRQM k δ) atTop (nhds (2*(1+DeltaK k))) :=
  fixedRQM_limit DyadicGRH.signedAdditiveGRH_grhLean (by omega : 0<k) hδ.le (tendsto_fixedRQArithmetic hk hδ hδ')

/-- The original main-term input is arithmetic and does not require a GRH premise. -/
theorem fixed_mainTermInput {k : ℕ} (hk : 2≤k) {δ : ℝ} (hδ : 0<δ) (hδ' : δ≤1/5000) :
    MainTermInput k δ (1+DeltaK k) :=
  mainTerm_of_model_limit (fixed_model_square_limit hk hδ hδ')

end
end Erdos10.Explicit.Signed
