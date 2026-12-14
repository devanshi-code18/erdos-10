import E6.SignedMinor

/-! # Localizing the two principal major arcs at `z=1` -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory
open scoped Classical

noncomputable section

/-- The principal arcs have mass at most `2X+o(X)`, and there `z` converges to 1
in the measure with weight `|S|²/X`. No signed polynomial appears in this input. -/
structure PrincipalLocalization (w : Layout) : Prop where
  mass : ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in principal X, ‖S w X α‖^2 ≤ (2+ε)*X
  close : ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in principal X, ‖S w X α‖^2*‖z X α-1‖ ≤ ε*X

lemma pow_sub_one_le (v : ℂ) (hv : ‖v‖ ≤ 1) (j : ℕ) :
    ‖v^j-1‖ ≤ (j:ℝ)*‖v-1‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hr : v^(j+1)-1 = v*(v^j-1)+(v-1) := by rw [pow_succ]; ring
    rw [hr]
    calc
      _ ≤ ‖v*(v^j-1)‖+‖v-1‖ := norm_add_le _ _
      _ = ‖v‖*‖v^j-1‖+‖v-1‖ := by rw [norm_mul]
      _ ≤ 1*((j:ℝ)*‖v-1‖)+‖v-1‖ := by
        exact add_le_add_left (mul_le_mul hv ih (norm_nonneg _) zero_le_one) _
      _ = _ := by push_cast; ring

lemma signedPoly_sub_one_le (v : ℂ) (hv : ‖v‖ ≤ 1) : ‖signedPoly v-1‖ ≤ 38*‖v-1‖ := by
  have ha : 0 ≤ correction := by norm_num [correction]
  have hd : 0 < 1-correction := by norm_num [correction]
  have hdc : (1:ℂ)-(correction:ℂ)≠0 := by norm_num [correction]
  have hr : signedPoly v-1 = ((v^10-1)-(correction:ℂ)*(v^9-1))/(1-(correction:ℂ)) := by
    unfold signedPoly
    field_simp [hdc]
    ring
  have hden : ‖(1:ℂ)-(correction:ℂ)‖=1-correction := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  rw [hr,norm_div,hden]
  apply (div_le_iff₀ hd).2
  have htri : ‖(v^10-1)-(correction:ℂ)*(v^9-1)‖≤‖v^10-1‖+correction*‖v^9-1‖ := by
    calc
      _ ≤ ‖v^10-1‖+‖(correction:ℂ)*(v^9-1)‖ := norm_sub_le _ _
      _ = _ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have h := htri.trans (add_le_add (pow_sub_one_le v hv 10)
    (mul_le_mul_of_nonneg_left (pow_sub_one_le v hv 9) ha))
  norm_num [correction] at h ⊢
  linarith only [h,norm_nonneg (v-1)]

lemma signedPoly_interval_bound (v : ℂ) (hv : ‖v‖≤1) : ‖signedPoly v‖^2≤1+190*‖v-1‖ := by
  have hb : ‖signedPoly v‖-1≤38*‖v-1‖ := by
    have he : signedPoly v-1+(1:ℂ)=signedPoly v := sub_add_cancel _ _
    have h := norm_add_le (signedPoly v-1) (1:ℂ)
    rw [he,norm_one] at h
    linarith only [h,signedPoly_sub_one_le v hv]
  have h := norm_signedPoly_le v hv
  have h' := mul_le_mul hb (show ‖signedPoly v‖+1≤5 by linarith) (by positivity) (by positivity)
  nlinarith only [h']

theorem principal_major_of_localization (w : Layout) (h : PrincipalLocalization w) : PrincipalMajorInput w := by
  intro ε hε
  have hη : 0<ε/191 := by positivity
  filter_upwards [h.mass _ hη,h.close _ hη] with X hmass hclose
  have hsub : principal X ⊆ unitInterval := arcRange_subset _ _
  have hm : MeasurableSet (principal X) := arcRange_measurable _ _
  let f (α : ℝ) := ‖S w X α‖^2
  let g (α : ℝ) := ‖S w X α‖^2*‖z X α-1‖
  have hf : IntegrableOn f (principal X) := ((cont_S w X).norm.pow 2).integrableOn_Icc.mono_set hsub
  have hg : IntegrableOn g (principal X) := (((cont_S w X).norm.pow 2).mul
    (((cont_z X).sub continuous_const).norm)).integrableOn_Icc.mono_set hsub
  calc
    _ ≤ ∫ α in principal X, f α + 190*g α := by
      apply setIntegral_mono_on (signed_integrable w X hsub) (hf.add (hg.const_mul _)) hm
      intro α _
      have hpoly := signedPoly_interval_bound (z X α) (norm_dyadic_le _ _)
      have H := mul_le_mul_of_nonneg_left hpoly (sq_nonneg ‖S w X α‖)
      dsimp [f,g,signedDensity]
      nlinarith only [H]
    _ = (∫ α in principal X, f α) + 190*(∫ α in principal X, g α) := by
      rw [integral_add hf (hg.const_mul _),integral_const_mul]
    _ ≤ _ := by
      dsimp [f,g]
      linarith only [hmass,hclose,show (2+ε/191)*X+190*((ε/191)*X)=(2+ε)*X by ring]

end
end Erdos10.Explicit.Signed
