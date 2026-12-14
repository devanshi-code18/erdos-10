import E6.SignedArcs
import E6.SignedRegion

/-! # Exceptional set and minor-arc integral split -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Topology Classical

noncomputable section

lemma norm_dyadic_le (L : ℕ) (α : ℝ) : ‖dyadic L α‖ ≤ 1 := by
  unfold dyadic
  rw [norm_div,Complex.norm_natCast]
  by_cases hL : L=0
  · simp [hL]
  have hr : 0<(L:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hL
  apply (div_le_iff₀ hr).2
  rw [one_mul]
  apply (norm_sum_le _ _).trans
  simp [phase_eq_ex',norm_ex]

lemma norm_signedPoly_le (ζ : ℂ) (hζ : ‖ζ‖≤1) : ‖signedPoly ζ‖≤4 := by
  have hc : 0≤correction := by norm_num [correction]
  have hd : 0<1-correction := by norm_num [correction]
  have hpow : ‖ζ‖^9≤1 := pow_le_one₀ (norm_nonneg _) hζ
  have htri : ‖ζ-(correction:ℂ)‖≤1+correction := by
    calc
      _ ≤ ‖ζ‖+‖(correction:ℂ)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]; linarith
  unfold signedPoly
  rw [norm_div,norm_mul,norm_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]
  apply (div_le_iff₀ hd).2
  have h := mul_le_mul hpow htri (norm_nonneg _) zero_le_one
  norm_num [correction] at h ⊢
  linarith

lemma regionSet_measurable (lam : ℝ) (L : ℕ) : MeasurableSet {α : ℝ | region lam (dyadic L α)} := by
  let d := lam^2/2
  have hre : Measurable (fun α => (dyadic L α).re) :=
    (Complex.continuous_re.comp (cont_dyadic _)).measurable
  have hnorm : Measurable (fun α => Complex.normSq (dyadic L α)) := by
    simp only [Complex.normSq_eq_norm_sq]
    exact ((cont_dyadic L).norm.pow _).measurable
  change MeasurableSet ({α : ℝ | (dyadic L α).re≤(d+Real.sqrt (d^2+4*d))/2} ∩
    {α : ℝ | Complex.normSq (dyadic L α)≤d/(1+d-(dyadic L α).re)})
  exact (measurableSet_le hre measurable_const).inter
    (measurableSet_le hnorm (measurable_const.div (measurable_const.sub hre)))

lemma exceptional_measurable (lam : ℝ) (L : ℕ) : MeasurableSet (exceptional lam L) :=
  measurableSet_Icc.inter (regionSet_measurable lam L).compl

lemma mono_one_nonneg (w : Layout) (X α : ℝ) : 0 ≤ monomialDensity w X 1 α := by
  unfold monomialDensity; positivity

/-- The contribution over the minor arcs is split using the *complex* large-value set. -/
lemma signed_integral_split (w : Layout) (X B : ℝ) (hB0 : 0≤B)
    (hB : ∀ α ∈ minor X, ‖S w X α‖^2 ≤ B) :
    (∫ α in unitInterval,signedDensity w X α) ≤ (∫ α in major X,signedDensity w X α)+
      mCap*(∫ α in minor X,monomialDensity w X 1 α)+
      volume.real (exceptional (25/32) (bitLength X))*(16*B) := by
  let E := exceptional (25/32) (bitLength X)
  have hE : MeasurableSet E := exceptional_measurable _ _
  have hmj : MeasurableSet (major X) := arcRange_measurable _ _
  have hm : MeasurableSet (minor X) := measurableSet_Icc.diff hmj
  have hmI : minor X⊆unitInterval := Set.sdiff_subset
  have hsplit := integral_inter_add_sdiff hmj (signed_integrable w X (show unitInterval⊆unitInterval from le_rfl))
  change (∫ α in unitInterval∩major X,signedDensity w X α)+
    (∫ α in minor X,signedDensity w X α)=(∫ α in unitInterval,signedDensity w X α) at hsplit
  rw [Set.inter_eq_right.mpr (show major X ⊆ unitInterval from arcRange_subset _ _)] at hsplit
  have hsplit₂ := integral_inter_add_sdiff hE (signed_integrable w X hmI)
  have hoff : (∫ α in minor X\E,signedDensity w X α) ≤ mCap*(∫ α in minor X,monomialDensity w X 1 α) := by
    have hi : minor X\E⊆unitInterval := Set.sdiff_subset.trans hmI
    calc
      _ ≤ ∫ α in minor X\E,mCap*monomialDensity w X 1 α := by
        apply setIntegral_mono_on (signed_integrable w X hi)
          ((mono_integrable w X 1 hi).const_mul _) (hm.diff hE)
        intro α hα
        have hz : region (25/32) (z X α) := by
          by_contra hn
          exact hα.2 ⟨hmI hα.1,hn⟩
        have h := signedPoly_norm_sq_le _ hz
        unfold signedDensity monomialDensity mCap
        rw [Nat.mul_one,← mul_left_comm]
        exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = mCap*(∫ α in minor X\E,monomialDensity w X 1 α) := integral_const_mul _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num [mCap])
        exact setIntegral_mono_set (mono_integrable w X 1 hmI)
          (Eventually.of_forall (mono_one_nonneg w X)) (Eventually.of_forall Set.sdiff_subset)
  have hon : (∫ α in minor X∩E,signedDensity w X α) ≤ volume.real E*(16*B) := by
    have hi : minor X∩E⊆unitInterval := Set.inter_subset_left.trans hmI
    have hf : volume (minor X∩E)≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono hi)
    have hfE : volume E≠⊤ := ne_top_of_le_ne_top measure_Icc_lt_top.ne (measure_mono (fun _ h => h.1))
    calc
      _ ≤ ∫ α in minor X∩E,(16*B) := by
        apply setIntegral_mono_on (signed_integrable w X hi) (integrableOn_const hf) (hm.inter hE)
        intro α hα
        have hp := pow_le_pow_left₀ (norm_nonneg _) (norm_signedPoly_le (z X α) (norm_dyadic_le _ _)) 2
        have hs := mul_le_mul (hB α hα.1) hp (sq_nonneg _) hB0
        norm_num at hs
        unfold signedDensity
        simpa only [mul_comm B 16] using hs
      _ = volume.real (minor X∩E)*(16*B) := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (measureReal_mono Set.inter_subset_right hfE) (by positivity)
  linarith only [hsplit,hsplit₂,hoff,hon]

end
end Erdos10.Explicit.Signed
