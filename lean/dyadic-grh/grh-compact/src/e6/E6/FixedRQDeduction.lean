import E6.FixedRQMixed
import E6.PRWindowDeduction

/-! # Polarization of the exact original window variance -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Variance
open scoped Classical Topology
noncomputable section

def fixedRSquare (k : ℕ) (X : ℝ) : ℝ := (∑ n∈targets X,(fixedRNorm k X n)^2)/X

def fixedDifferenceSquare (k : ℕ) (δ X : ℝ) : ℝ :=
  (∑ n∈targets X,(fixedRNorm k X n-fixedRQNorm k δ X n)^2)/X

lemma fixedRSquare_eq (k : ℕ) (X : ℝ) : fixedRSquare k X=
    (∑ n∈targets X,(Rsum (tupleShifts k X) n)^2)/(X*(fixedTupleCount k X)^2) := by
  unfold fixedRSquare fixedRNorm
  simp_rw [div_pow]
  rw [← sum_div,div_div,mul_comm ((fixedTupleCount k X)^2) X]

lemma fixedRQSquare_eq (k : ℕ) (δ X : ℝ) : fixedRQSquare k δ X=
    (∑ n∈targets X,(RQ k δ X n)^2)/(X*(fixedTupleCount k X)^2) := by
  unfold fixedRQSquare fixedRQNorm
  simp_rw [div_pow]
  rw [← sum_div,div_div,mul_comm ((fixedTupleCount k X)^2) X]

lemma fixedDifferenceSquare_eq (k : ℕ) (δ X : ℝ) : fixedDifferenceSquare k δ X=
    (∑ n∈targets X,(Rsum (tupleShifts k X) n-RQ k δ X n)^2)/(X*(fixedTupleCount k X)^2) := by
  unfold fixedDifferenceSquare fixedRNorm fixedRQNorm
  simp_rw [← sub_div,div_pow]
  rw [← sum_div,div_div,mul_comm ((fixedTupleCount k X)^2) X]

lemma fixedDifferenceSquare_polarization (k : ℕ) (δ X : ℝ) :
    fixedDifferenceSquare k δ X=fixedRSquare k X-2*fixedRQM k δ X+fixedRQSquare k δ X := by
  unfold fixedDifferenceSquare fixedRSquare fixedRQM fixedRQSquare
  rw [← mul_div_assoc,← sub_div,← add_div,Finset.mul_sum,← sum_sub_distrib,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro n _
  ring

lemma fixedRQSquare_limit {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0<δ) (hδ₄ : δ<1/4) {d : ℝ}
    (h : Tendsto (fixedRQArithmetic k δ) atTop (nhds d)) :
    Tendsto (fixedRQSquare k δ) atTop (nhds (2*d)) := by
  have ht := (FixedRQ.rqSquare_compares hk hδ hδ₄).add (h.const_mul 2)
  simpa only [zero_add,sub_add_cancel] using ht

lemma fixedRQM_limit (hAdd : DyadicGRH.SignedAdditiveGRH) {k : ℕ} (hk : 0<k) {δ : ℝ} (hδ : 0≤δ) {d : ℝ}
    (h : Tendsto (fixedRQArithmetic k δ) atTop (nhds d)) :
    Tendsto (fixedRQM k δ) atTop (nhds (2*d)) := by
  have ht := (FixedRQ.rqMixed_compares hAdd hk hδ).add (h.const_mul 2)
  simpa only [zero_add,sub_add_cancel] using ht

lemma mainTerm_of_model_limit {k : ℕ} {δ C : ℝ} (h : Tendsto (fixedRQSquare k δ) atTop (nhds (2*C))) :
    MainTermInput k δ C := by
  intro ε hε
  have ht := (tendsto_order.1 h).2 (2*C+ε) (by linarith)
  filter_upwards [ht,eventually_fixedTupleCount_pos k,eventually_ge_atTop (1:ℝ)] with X hN hM hX
  rw [fixedRQSquare_eq] at hN
  have hx : 0<X := by linarith
  have h := (div_lt_iff₀ (show 0<X*(fixedTupleCount k X)^2 by positivity)).mp hN
  refine h.le.trans_eq ?_
  unfold fixedTupleCount
  ring

lemma normalized_pure_bound {k : ℕ} {d : ℝ} (h : PintzRuzsaInput k d (tupleShifts k)) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop, fixedRSquare k X≤prWindowCoeff k d+ε := by
  intro ε hε
  filter_upwards [h ε hε,eventually_fixedTupleCount_pos k,eventually_ge_atTop (1:ℝ)] with X h hN hX
  have hx : 0<X := by linarith
  rw [fixedRSquare_eq,div_le_iff₀ (show 0<X*(fixedTupleCount k X)^2 by positivity)]
  unfold prWindowCoeff fixedTupleCount
  convert h using 1 <;> ring

lemma variance_of_polarized_moments {k : ℕ} {δ d v : ℝ} (hP : PintzRuzsaInput k d (tupleShifts k))
    (hQ : Tendsto (fixedRQSquare k δ) atTop (nhds (2*(1+d))))
    (hM : Tendsto (fixedRQM k δ) atTop (nhds (2*(1+d))))
    (hv : (814/100:ℝ)*rhoPR^(2*k-2)≤v) : GRHVarianceInput k δ v := by
  intro ε hε
  let η := ε/4
  have hη : 0<η := by dsimp [η]; positivity
  have hQ' := (tendsto_order.1 hQ).2 (2*(1+d)+η) (by linarith)
  have hM' := (tendsto_order.1 hM).1 (2*(1+d)-η) (by linarith)
  filter_upwards [hQ',hM',normalized_pure_bound hP η hη,eventually_fixedTupleCount_pos k,
    eventually_ge_atTop (1:ℝ)] with X hQ hM hR hN hX
  have hx : 0<X := by linarith
  have hp : fixedDifferenceSquare k δ X≤v+ε := by
    rw [fixedDifferenceSquare_polarization]
    dsimp [η] at hQ hM hR
    unfold prWindowCoeff at hR
    linarith only [hQ,hM,hR,hv]
  rw [fixedDifferenceSquare_eq] at hp
  have h := (div_le_iff₀ (show 0<X*(fixedTupleCount k X)^2 by positivity)).mp hp
  refine h.trans_eq ?_
  unfold fixedTupleCount
  ring

lemma rho_term_le_variance (k : ℕ) {cR : ℝ} (hR : 2≤cR) :
    (814/100:ℝ)*rhoPR^(2*k-2)≤(3/4:ℝ)^(2*k-2)*(375/100*cR+65/100) := by
  have hp : rhoPR^(2*k-2)≤(3/4:ℝ)^(2*k-2) := by
    apply pow_le_pow_left₀ <;> norm_num [rhoPR]
  have hC : (814/100:ℝ)≤375/100*cR+65/100 := by linarith
  have h0 : 0≤rhoPR^(2*k-2) := pow_nonneg (by norm_num [rhoPR]) _
  have h := mul_le_mul hC hp h0 (by linarith : 0≤375/100*cR+65/100)
  simpa only [mul_comm (375/100*cR+65/100)] using h

/-- A drop-in bridge for both exact 8.8 moment inputs, given the checked arithmetic
limit and the original pure window bound. -/
theorem fixedMomentInputs_of_polarization (hAdd : DyadicGRH.SignedAdditiveGRH)
    {k : ℕ} (hk : 0<k) {δ cR : ℝ} (hδ : 0<δ) (hδ₄ : δ<1/4) (hcR : 2≤cR)
    (hA : Tendsto (fixedRQArithmetic k δ) atTop (nhds (1+DeltaK k)))
    (hP : PintzRuzsaInput k (DeltaK k) (tupleShifts k)) :
    MainTermInput k δ (1+DeltaK k) ∧
    GRHVarianceInput k δ ((3/4:ℝ)^(2*k-2)*(375/100*cR+65/100)) := by
  have hQ := fixedRQSquare_limit hk hδ hδ₄ hA
  have hM := fixedRQM_limit hAdd hk hδ.le hA
  exact ⟨mainTerm_of_model_limit hQ,variance_of_polarized_moments hP hQ hM (rho_term_le_variance k hcR)⟩

end
end Erdos10.Explicit.Signed
