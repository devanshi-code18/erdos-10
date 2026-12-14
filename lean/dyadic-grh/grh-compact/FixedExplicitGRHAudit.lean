import E6.FixedExplicitCertified

open Filter Finset Erdos10.Explicit Erdos10.Explicit.Signed Erdos10.Variance
open scoped Classical Topology

#check Erdos10.GRH.prop_fixed_grh_i_grhLean
#check Erdos10.GRH.prop_fixed_grh_ii_grhLean
#check fixed_mainTermInput
#check fixed_varianceInput_grhLean
#check thm_fixed_explicit_grhLean
#check thm_fixed_explicit_all_grhLean
#check cor_fixed_classes_grhLean

#print axioms Erdos10.GRH.prop_fixed_grh_i_grhLean
#print axioms Erdos10.GRH.prop_fixed_grh_ii_grhLean
#print axioms Erdos10.Explicit.Signed.tendsto_fixedRQArithmetic
#print axioms Erdos10.Explicit.Signed.prWindow_length_transfer_general
#print axioms Erdos10.Explicit.Signed.FixedRQ.rqSquare_compares
#print axioms Erdos10.Explicit.Signed.FixedRQ.rqMixed_compares
#print axioms Erdos10.Explicit.Signed.fixed_model_square_limit
#print axioms Erdos10.Explicit.Signed.fixed_mixed_moment_limit
#print axioms Erdos10.Explicit.Signed.fixed_pureMoment_grhLean
#print axioms Erdos10.Explicit.Signed.fixed_mainTermInput
#print axioms Erdos10.Explicit.Signed.fixed_varianceInput_grhLean
#print axioms Erdos10.Explicit.Signed.thm_fixed_explicit_grhLean
#print axioms Erdos10.Explicit.Signed.thm_fixed_explicit_all_grhLean
#print axioms Erdos10.Explicit.Signed.cor_fixed_classes_grhLean
#print axioms Erdos10.Explicit.Signed.thm_fixed_explicit_grhLean_cert
#print axioms Erdos10.Explicit.Signed.cor_fixed_classes_grhLean_cert
#print axioms Erdos10.Delta10.DeltaK10_le

section Table

private def OddBound (k : ℕ) (a : ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    (((targets X).filter fun n=>¬IsRep k n).card:ℝ)≤(a+ε)*(X/2)

private lemma bound_mono {k : ℕ} {a b : ℝ} (hab : a≤b) (h : OddBound k a) : OddBound k b := by
  intro ε hε
  filter_upwards [h ε hε,eventually_ge_atTop (0:ℝ)] with X hX hX₀
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

private lemma C10up_pos : 0<C10up := by norm_num [C10up]

variable (hA : Aone≤a1cap) (hPR : PRCor1Printed) (hS : SelbergWindowInput) (h10 : DeltaK 10≤10979/10000000)

example : OddBound 10 (2799/10000) :=
  bound_mono (B10_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 10 (by decide) hA hPR hS h10)
example : OddBound 15 (8032/100000) :=
  bound_mono (B15_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 15 (by decide) hA hPR hS h10)
example : OddBound 20 (208/10000) :=
  bound_mono (B20_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 20 (by decide) hA hPR hS h10)
example : OddBound 25 (5826/1000000) :=
  bound_mono (B25_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 25 (by decide) hA hPR hS h10)
example : OddBound 30 (2222/1000000) :=
  bound_mono (B30_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 30 (by decide) hA hPR hS h10)
example : OddBound 31 (1941/1000000) :=
  bound_mono (B31_le C10up_pos le_rfl) (thm_fixed_explicit_grhLean 31 (by decide) hA hPR hS h10)

end Table
