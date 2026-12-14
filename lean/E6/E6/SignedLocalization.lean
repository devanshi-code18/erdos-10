import E6.SignedPrincipal
import E6.SignedScale

/-! # The elementary part of principal-arc localization -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory Erdos10.Uncond
open scoped Classical Topology

noncomputable section

/-- The three pieces of the principal arcs in `[0,1]`, narrowed to radius `T/X`.
The centers 0 and 1 are the two pieces of the same arc on the circle. -/
def nearPrincipal (X T : ℝ) : Set ℝ :=
  {α | min |α| (min |α-1/2| |α-1|) ≤ T/X}

lemma nearPrincipal_measurable (X T : ℝ) : MeasurableSet (nearPrincipal X T) := by
  apply measurableSet_le _ measurable_const
  exact (continuous_id.abs.min (((continuous_id.sub continuous_const).abs).min
    ((continuous_id.sub continuous_const).abs))).measurable

/-- An analytic input entirely about the prime exponential sum: normalized mass on
`q=1,2`, and tightness on the `1/X` scale. It has no dyadic-shift or signed-count hypothesis. -/
structure PrincipalRawInput (w : Layout) : Prop where
  mass : ∀ ε > 0, ∀ᶠ X : ℝ in atTop, ∫ α in principal X, ‖S w X α‖^2 ≤ (2+ε)*X
  tight : ∀ ε > 0, ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ X : ℝ in atTop,
    ∫ α in principal X \ nearPrincipal X T, ‖S w X α‖^2 ≤ ε*X

lemma eventually_shift_small (c : ℝ) (hc : 0 < c) :
    ∀ᶠ X : ℝ in atTop, ((2^bitLength X:ℕ):ℝ) ≤ c*X := by
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (1/c) (by norm_num : (1:ℝ)<2)
  filter_upwards [eventually_logb_ge (N^2+1)] with X ⟨hlog,hX⟩
  have hN' : (N:ℝ)^2+1≤Real.logb 2 X := by exact_mod_cast hlog
  have h₁ : 1≤Real.logb 2 X := by nlinarith
  have hN₂ : (N:ℝ)≤Real.sqrt (Real.logb 2 X) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (by linarith)]
    linarith
  push_cast
  rw [← Real.rpow_natCast]
  calc
    _ ≤ (2:ℝ)^(Real.logb 2 X-(N:ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [bitLength_le X h₁])
    _ = X/(2:ℝ)^N := by
      rw [Real.rpow_sub (by norm_num),Real.rpow_logb (by norm_num) (by norm_num) hX,Real.rpow_natCast]
    _ ≤ c*X := by
      have h := (div_lt_iff₀ hc).1 hN
      apply (div_le_iff₀ (by positivity : 0<(2:ℝ)^N)).2
      nlinarith only [mul_le_mul_of_nonneg_right h.le hX.le]

lemma phase_int (k : ℤ) : phase (k:ℝ)=1 := by
  unfold phase
  have he : (2*Real.pi*Complex.I*((k:ℝ):ℂ)) = (k:ℂ)*(2*Real.pi*Complex.I) := by push_cast; ring
  rw [he,Complex.exp_int_mul_two_pi_mul_I]

lemma phase_sub_one_le (t : ℝ) (h : 2*Real.pi*|t|≤1) : ‖phase t-1‖≤2*(2*Real.pi*|t|) := by
  have hn : ‖2*Real.pi*Complex.I*(t:ℂ)‖ = 2*Real.pi*|t| := by
    rw [norm_mul,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    norm_num
  unfold phase
  calc
    _ ≤ 2*‖2*Real.pi*Complex.I*(t:ℂ)‖ := Complex.norm_exp_sub_one_le (hn.trans_le h)
    _ = _ := by rw [hn]

lemma phase_at_halfInteger (i : ℕ) (b : ℤ) (α : ℝ) :
    phase (((2^(i+1):ℕ):ℝ)*α) = phase (((2^(i+1):ℕ):ℝ)*(α-(b:ℝ)/2)) := by
  have he : (((2^(i+1):ℕ):ℝ)*α) =
      (((2^(i+1):ℕ):ℝ)*(α-(b:ℝ)/2)) + (((2:ℤ)^i*b:ℤ):ℝ) := by
    push_cast
    rw [pow_succ]
    ring
  -- Use the periodicity identity through the existing finite Fourier conventions.
  conv_lhs => rw [he,phase_eq_ex',ex_add,← phase_eq_ex',← phase_eq_ex',phase_int,mul_one]

lemma nearPrincipal_center {X T α : ℝ} (h : α∈nearPrincipal X T) :
    ∃ b : ℤ, |α-(b:ℝ)/2|≤T/X := by
  change min |α| (min |α-1/2| |α-1|)≤T/X at h
  rcases min_le_iff.mp h with h₀|h'
  · exact ⟨0,by simpa using h₀⟩
  rcases min_le_iff.mp h' with h₁|h₂
  · exact ⟨1,by simpa using h₁⟩
  · exact ⟨2,by norm_num; exact h₂⟩

theorem dyadic_near_principal (T : ℝ) (hT : 0≤T) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℝ in atTop, ∀ α∈nearPrincipal X T, ‖z X α-1‖≤ε := by
  let c := min 1 (ε/2)/(2*Real.pi*(T+1))
  have hc : 0 < c := div_pos (lt_min (by norm_num) (by positivity))
    (by positivity : 0<2*Real.pi*(T+1))
  filter_upwards [eventually_shift_small c hc,eventually_bitLength_pos,eventually_gt_atTop (0:ℝ)]
    with X hscale hL hX
  intro α hα
  obtain ⟨b,hb⟩ := nearPrincipal_center hα
  let L := bitLength X
  let e (i : ℕ) := phase (((2^(i+1):ℕ):ℝ)*α)
  have hi (i : ℕ) (hi : i∈range L) : ‖e i-1‖≤ε := by
    have hj : (i+1)≤L := Nat.succ_le_of_lt (mem_range.mp hi)
    have hν : ((2^(i+1):ℕ):ℝ)≤((2^L:ℕ):ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide : 0<2) hj
    have ht : 2*Real.pi*|((2^(i+1):ℕ):ℝ)*(α-(b:ℝ)/2)| ≤ min 1 (ε/2) := by
      rw [abs_mul,abs_of_nonneg (by positivity : (0:ℝ)≤((2^(i+1):ℕ):ℝ))]
      calc
        _ ≤ 2*Real.pi*((c*X)*(T/X)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul (hν.trans hscale) hb (abs_nonneg _) (by positivity)
        _ = 2*Real.pi*c*T := by field_simp [hX.ne']
        _ ≤ 2*Real.pi*c*(T+1) := by gcongr; linarith
        _ = _ := by dsimp [c]; field_simp [Real.pi_ne_zero,show T+1≠0 by linarith]
    dsimp [e]
    rw [phase_at_halfInteger i b α]
    have hs := phase_sub_one_le _ (ht.trans (min_le_left _ _))
    linarith only [hs,ht.trans (min_le_right (1:ℝ) (ε/2))]
  have hLr : 0 < (L:ℝ) := by exact_mod_cast hL
  have hLc : (L:ℂ)≠0 := by exact_mod_cast (show L≠0 from Nat.ne_of_gt hL)
  have hsum : z X α-1 = (∑ i∈range L,(e i-1))/(L:ℂ) := by
    unfold z dyadic
    change (∑ i∈range L,e i)/(L:ℂ)-1 = _
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,sub_div,div_self hLc]
  rw [hsum,norm_div,Complex.norm_natCast]
  apply (div_le_iff₀ hLr).2
  calc
    _ ≤ ∑ i∈range L,‖e i-1‖ := norm_sum_le _ _
    _ ≤ ∑ _∈range L,ε := sum_le_sum hi
    _ = _ := by simp [nsmul_eq_mul,mul_comm]

theorem principal_localization_of_raw (w : Layout) (h : PrincipalRawInput w) : PrincipalLocalization w := by
  refine ⟨h.mass,?_⟩
  intro ε hε
  let δ := ε/8
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨T,hT,ht⟩ := h.tight δ hδ
  filter_upwards [h.mass 1 (by norm_num),ht,dyadic_near_principal T hT hδ,eventually_ge_atTop (0:ℝ)]
    with X hm ht hclose hX
  let P := principal X
  let N := nearPrincipal X T
  let f (α : ℝ) := ‖S w X α‖^2
  let g (α : ℝ) := f α*‖z X α-1‖
  have hP : P⊆unitInterval := arcRange_subset _ _
  have hMP : MeasurableSet P := arcRange_measurable _ _
  have hMN : MeasurableSet N := nearPrincipal_measurable _ _
  have hf : IntegrableOn f P := ((cont_S w X).norm.pow 2).integrableOn_Icc.mono_set hP
  have hg : IntegrableOn g P := (((cont_S w X).norm.pow 2).mul
    ((cont_z X).sub continuous_const).norm).integrableOn_Icc.mono_set hP
  have hi : (∫ α in P∩N,g α)≤δ*(∫ α in P,f α) := by
    calc
      _ ≤ ∫ α in P∩N,δ*f α := by
        apply setIntegral_mono_on (hg.mono_set Set.inter_subset_left)
          ((hf.mono_set Set.inter_subset_left).const_mul _) (hMP.inter hMN)
        intro α ha
        dsimp [g]; rw [mul_comm δ]
        exact mul_le_mul_of_nonneg_left (hclose α ha.2) (sq_nonneg _)
      _ = δ*(∫ α in P∩N,f α) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_mono_set hf
        (Eventually.of_forall (fun _ => sq_nonneg _)) (Eventually.of_forall Set.inter_subset_left)) hδ.le
  have ho : (∫ α in P\N,g α)≤2*(∫ α in P\N,f α) := by
    calc
      _ ≤ ∫ α in P\N,2*f α := by
        apply setIntegral_mono_on (hg.mono_set Set.sdiff_subset)
          ((hf.mono_set Set.sdiff_subset).const_mul _) (hMP.diff hMN)
        intro α _
        have hn : ‖z X α-1‖≤2 := by
          have ht := (norm_sub_le (z X α) 1).trans (add_le_add_left (norm_dyadic_le _ _) (‖(1:ℂ)‖))
          simpa only [norm_one,show (1:ℝ)+1=2 by norm_num] using ht
        dsimp [g]; rw [mul_comm 2]
        exact mul_le_mul_of_nonneg_left hn (sq_nonneg _)
      _ = _ := integral_const_mul _ _
  have hs := integral_inter_add_sdiff hMN hg
  have hm' : (∫ α in P,f α)≤3*X := by convert hm using 1 <;> norm_num
  have ht' : (∫ α in P\N,f α)≤δ*X := ht
  have hmain := mul_le_mul_of_nonneg_left hm' hδ.le
  dsimp [δ] at hi ho hs hmain ht' ⊢
  change ∫ α in P,g α ≤ ε*X
  nlinarith only [hi,ho,hs,hmain,ht',mul_nonneg hε.le hX]

end
end Erdos10.Explicit.Signed
