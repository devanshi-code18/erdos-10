module
public import E1.VarianceBridge
@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- The explicit Rosser–Schoenfeld prime-order input used in EFFECTIVITY §3:
the reciprocal-prime and nth-prime estimates applied to the Mersenne
product, including the `(q-2)⁻¹` rather than `q⁻¹` weight correction.
This is an intermediate arithmetic obligation, not a new axiom. -/
def ExplicitPrimeOrderLogBound : Prop := ∀ τ : ℕ, 16≤τ →
    shortPrimeWeight 1 τ ≤ Real.log (2*Real.log τ + Real.log (Real.log τ)+2) + 6/5

private lemma log_upper_of_taylor {x n : ℝ} {m : ℕ} (hx : 0≤x) (hn : 0<n)
    (hS : n≤∑ j∈Finset.range m,x^j/j.factorial) : Real.log n≤x := by
  have h := Real.log_le_log hn (hS.trans (Real.sum_le_exp_of_nonneg hx m))
  rwa [Real.log_exp] at h

private lemma log2_upper : Real.log (2:ℝ)≤0.69315 := by
  apply log_upper_of_taylor (m := 10) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma log14_upper : Real.log (14:ℝ)≤2.63906 := by
  apply log_upper_of_taylor (m := 17) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma log15_upper : Real.log (15:ℝ)≤2.70806 := by
  apply log_upper_of_taylor (m := 17) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial]

private lemma exp_six_fifths_upper : Real.exp (6/5:ℝ)≤3.3202 := by
  have h := Real.exp_bound' (x := (1/5:ℝ)) (by norm_num) (by norm_num) (n := 8) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hp := Real.exp_one_lt_d9
  rw [show (6/5:ℝ)=1+1/5 by norm_num,Real.exp_add]
  have hh := mul_le_mul hp.le h (Real.exp_nonneg _) (by norm_num)
  norm_num at hh
  linarith only [hh]

private lemma exp_eight_fifths_upper : Real.exp (8/5:ℝ)≤5 := by
  have he : Real.exp 1 < (2.72:ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have h := pow_le_pow_left₀ (Real.exp_nonneg _) he.le 8
  have hEq : Real.exp (8/5:ℝ)^5 = Real.exp 1^8 := by
    rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
    congr 1
    norm_num
  apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : (5:ℕ)≠0)).mp
  rw [hEq]
  exact h.trans (by norm_num)

private lemma log_tangent (x a : ℝ) (hx : 0<x) (ha : 0<a) : Real.log x ≤ Real.log a+x/a-1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  linarith only [h]

private lemma explicit_linear (j : ℕ) (hj : 3≤j) :
    Real.exp (6/5:ℝ)*(2*Real.log ((2:ℝ)^(j+1))+Real.log (Real.log ((2:ℝ)^(j+1)))+2) ≤
      (119/25:ℝ)*(j:ℝ)+17 := by
  let U := Real.log ((2:ℝ)^(j+1))
  have hU : 0<U := Real.log_pos (one_lt_pow₀ (by norm_num) (by omega))
  have hN : 0≤2*U+Real.log U+2 := by
    have h : 1≤U := by
      unfold U
      rw [Real.log_pow,Nat.cast_succ]
      have hj' : (3:ℝ)≤j := by exact_mod_cast hj
      have hl : 1/2≤Real.log 2 := by
        have h := Real.log_le_sub_one_of_pos (show 0<(1/2:ℝ) by norm_num)
        rw [one_div,Real.log_inv] at h
        linarith
      have hh := mul_le_mul_of_nonneg_right (show 0≤(j:ℝ)+1 by positivity) (show 0≤Real.log 2 by linarith)
      nlinarith only [mul_le_mul_of_nonneg_left hl (show 0≤(j:ℝ)+1 by positivity),hj']
    exact add_nonneg (add_nonneg (by positivity) (Real.log_nonneg h)) (by norm_num)
  have hCast : U≤0.69315*((j:ℝ)+1) := by
    unfold U
    rw [Real.log_pow,Nat.cast_succ,mul_comm]
    exact mul_le_mul_of_nonneg_right log2_upper (by positivity)
  change Real.exp (6/5:ℝ)*(2*U+Real.log U+2) ≤ _
  calc
    _ ≤ 3.3202*(2*U+Real.log U+2) := mul_le_mul_of_nonneg_right exp_six_fifths_upper hN
    _ ≤ _ := by
      by_cases hj' : j≤20
      · have h := log_tangent U 14 hU (by norm_num)
        have h20 : (j:ℝ)≤20 := by exact_mod_cast hj'
        nlinarith only [h,h20,hCast,log14_upper]
      · have h := log_tangent U 15 hU (by norm_num)
        have h20 : (20:ℝ)≤j := by exact_mod_cast (show 20≤j by omega)
        nlinarith only [h,h20,hCast,log15_upper]

private lemma small_order_subset {τ : ℕ} (hτ : τ=4 ∨ τ=8) :
    tailPrimesBelow 1 τ ⊆ (if τ=4 then ({3,7}:Finset ℕ) else {3,5,7,31,127}) := by
  intro q hq
  obtain ⟨hT,hs⟩ := mem_tailPrimesBelow.mp hq
  have hPos : 2≤tailOrder 1 q := tailOrder_ge_two hT
  have hEq : tailOrder 1 q=ordTwo q := by unfold tailOrder ordTwo; rw [show headPeriod 1=1 by decide,pow_one]
  have hd := divides_power_minus_one (ordTwo_pos hT.1 hT.2.1) (pow_orderOf_eq_one (2:ZMod q))
  let d := ordTwo q
  have he : 0<(2:ℕ)^d-1 := by
    have hh := one_lt_pow₀ (by decide : (1:ℕ)<2) (ordTwo_pos hT.1 hT.2.1).ne'
    dsimp [d] at *
    omega
  have hF : q∈((2:ℕ)^d-1).primeFactors := hT.1.mem_primeFactors hd he.ne'
  rw [hEq] at hPos hs
  have hD : 2≤d := hPos
  have hD' : d<τ := hs
  rcases hτ with rfl|rfl
  · simp only [ite_true]
    have h : ((2:ℕ)^d-1).primeFactors ⊆ ({3,7}:Finset ℕ) := by
      interval_cases d <;> decide +kernel
    exact h hF
  · simp only [show (8:ℕ)≠4 by decide,ite_false]
    have h : ((2:ℕ)^d-1).primeFactors ⊆ ({3,5,7,31,127}:Finset ℕ) := by
      interval_cases d <;> decide +kernel
    exact h hF

private lemma short_four : shortPrimeWeight 1 4≤6/5 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (small_order_subset (τ := 4) (Or.inl rfl))
    (f := primeWeight) (fun q hq _ => primeWeight_nonneg (by
      have h' : q=3 ∨ q=7 := by simpa using hq
      omega))
  unfold shortPrimeWeight
  refine h.trans ?_
  norm_num [primeWeight,Finset.sum_insert]

private lemma short_eight : shortPrimeWeight 1 8≤8/5 := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (small_order_subset (τ := 8) (Or.inr rfl))
    (f := primeWeight) (fun q hq _ => primeWeight_nonneg (by
      have h' : q=3 ∨ q=5 ∨ q=7 ∨ q=31 ∨ q=127 := by simpa using hq
      omega))
  unfold shortPrimeWeight
  refine h.trans ?_
  norm_num [primeWeight,Finset.sum_insert]

/-- Exact envelope reduction. The numerical constants, including the close
large-order comparison near j=20 and the two small cutoffs, are kernel-checked. -/
theorem explicit_order_envelope_of_log_bound (h : ExplicitPrimeOrderLogBound) : ExplicitOrderEnvelope := by
  intro b
  by_cases h0 : b=0
  · subst b
    have hh := (Real.exp_le_exp.mpr short_four).trans exp_six_fifths_upper
    change Real.exp (shortPrimeWeight 1 4)-1≤3
    linarith only [hh]
  by_cases h1 : b=1
  · subst b
    have hh := (Real.exp_le_exp.mpr short_eight).trans exp_eight_fifths_upper
    change Real.exp (shortPrimeWeight 1 8)-1≤4
    linarith only [hh]
  have hb : 3≤b+1 := by omega
  have h16 : 16≤(2:ℕ)^(b+2) := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (by omega : 4≤b+2)
  have hτ : (16:ℝ)≤(((2:ℕ)^(b+2):ℕ):ℝ) := by exact_mod_cast h16
  have hU : 1≤Real.log (((2:ℕ)^(b+2):ℕ):ℝ) := by
    have hE : Real.exp 1 < 16 := Real.exp_one_lt_d9.trans (by norm_num)
    have hh := Real.log_lt_log (Real.exp_pos _) hE
    rw [Real.log_exp] at hh
    exact hh.le.trans (Real.log_le_log (by norm_num : (0:ℝ)<16) hτ)
  have hE := Real.exp_le_exp.mpr (h _ h16)
  have hpos : 0 < 2*Real.log (((2:ℕ)^(b+2):ℕ):ℝ)+Real.log (Real.log (((2:ℕ)^(b+2):ℕ):ℝ))+2 := by
    linarith only [hU,Real.log_nonneg hU]
  rw [Real.exp_add,Real.exp_log hpos] at hE
  have hh := explicit_linear (b+1) hb
  have hE' : Real.exp (shortPrimeWeight 1 (2^(b+2))) ≤ (119/25:ℝ)*((b+1:ℕ):ℝ)+17 := by
    refine hE.trans ?_
    rw [Nat.cast_pow,Nat.cast_two,show b+2=b+1+1 by omega,mul_comm]
    exact hh
  unfold explicitEnvelope explicitEnvelopeQ
  simp only [ite_eq_right h0,ite_eq_right h1]
  push_cast at hE' ⊢
  linarith only [hE']

end Erdos10.E1
