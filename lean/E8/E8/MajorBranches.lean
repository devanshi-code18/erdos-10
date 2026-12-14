import E8.NonParityPatch
import E8.MajorArcError
import E8.PatchAssembly

/-! # Major branches with the paper's retained zero family -/
namespace E8
open Finset Set Filter MeasureTheory ConductorEnergy LowBlock

noncomputable def principalKernel (w : Archimedes.Cutoff) (Y : ℝ) (q : ℕ) (β : ℝ) : ℂ :=
  principalCoeff q * archWindowI w.w Y β

noncomputable def upperBranch (w : Archimedes.Cutoff) (Y : ℝ) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) (β : ℝ) : ℂ :=
  if 2<j.1 then (principalKernel w Y j.1 β - retainedKernel w Y j.1 j.2 Z β) *
    paperWeight L h H R H₁ (E5.pt j+β) else 0

noncomputable def gapBranch (w : Archimedes.Cutoff) (Y : ℝ) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) (β : ℝ) : ℂ :=
  (Romanoff.primeSum w.w Y (E5.pt j+β) - Romanoff.modelSum w.w Y (E5.pt j+β) -
      (if 2<j.1 then principalKernel w Y j.1 β else 0) + retainedKernel w Y j.1 j.2 Z β) *
    paperWeight L h H R H₁ (E5.pt j+β)

lemma upperBranch_cont (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) : Continuous (upperBranch w Y Z L h H R H₁ j) := by
  unfold upperBranch
  split_ifs
  · exact ((continuous_const.mul (archWindowI_cont w hY)).sub (continuous_retainedKernel w hY _ _ _)).mul
      ((continuous_paperWeight _ _ _ _ _).comp (continuous_const.add continuous_id))
  · exact continuous_const

lemma gapBranch_cont (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) : Continuous (gapBranch w Y Z L h H R H₁ j) := by
  have hp : Continuous (fun β => if 2<j.1 then principalKernel w Y j.1 β else 0) := by
    split_ifs
    · exact continuous_const.mul (archWindowI_cont w hY)
    · exact continuous_const
  have h : Continuous (fun β : ℝ => Romanoff.primeSum w.w Y (E5.pt j+β)-
      Romanoff.modelSum w.w Y (E5.pt j+β)) :=
    ((Romanoff.polynomial_continuous _ _).sub (Romanoff.polynomial_continuous _ _)).comp
      (continuous_const.add continuous_id)
  exact ((h.sub hp).add (continuous_retainedKernel w hY _ _ _)).mul
    ((continuous_paperWeight _ _ _ _ _).comp (continuous_const.add continuous_id))

/-- A single uniform envelope handles all deterministic parity-model remainders. -/
theorem parity_model_mismatch (w : Archimedes.Cutoff) : ∃ D : ℝ, 0<D ∧
    ∀ {Y P : ℝ}, 1≤Y → 2≤P → 8*P≤Y → ∀ j∈paperArcs P,
    ∀ β∈Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖Romanoff.modelSum w.w Y (E5.pt j+β) -
        (if 2<j.1 then 0 else principalKernel w Y j.1 β)‖ ≤ D*(1+2*P) := by
  obtain ⟨D,hD,_,hNP,hP⟩ := ParityModel.parity_model_bounds w
  refine ⟨D,hD,?_⟩
  intro Y P hY hP2 hYP j hj β hβ
  have hY' : 0<Y := by linarith
  have hP' : 0<P := by linarith
  obtain ⟨hqr,hqP⟩ := arcIndex_bounds hP' hj
  obtain ⟨⟨hq,_⟩,ha,hcop⟩ := arcIndex_mem.mp hj
  have hb : |β|≤arcRadius Y P j.1 := abs_le.mpr hβ
  have hYM : Y*|β|≤2*P := by
    have H := mul_le_mul_of_nonneg_left hb hY'.le
    have hq1 : (1:ℝ)≤j.1 := by exact_mod_cast hq
    have hYY : Y ≤ (j.1:ℝ)*Y := by nlinarith [mul_le_mul_of_nonneg_right hq1 hY'.le]
    have hR : arcRadius Y P j.1 ≤ 2*P/Y := div_le_div_of_nonneg_left (by positivity) hY' hYY
    calc
      _ ≤ Y*(2*P/Y) := mul_le_mul_of_nonneg_left (hb.trans hR) hY'.le
      _ = _ := by field_simp
  rw [← parityModel_eq_modelSum w hY']
  split_ifs with hnp
  · rw [sub_zero]
    exact (hNP Y P β j.1 j.2 hY hYP hnp hcop hb).trans
      (mul_le_mul_of_nonneg_left (by linarith) hD.le)
  · have he : j.1=1 ∨ j.1=2 := by omega
    cases j with
    | mk q a =>
      change q=1 ∨ q=2 at he
      rcases he with rfl | rfl
      · have ha0 : a=0 := by simpa using ha
        subst a
        simpa [E5.pt,principalKernel,archWindowI_eq] using (hP Y β hY).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) hD.le)
      · have ha1 : a=1 := by
          change a<2 at ha
          change a.Coprime 2 at hcop
          have he : a≠0 := fun h => by subst a; norm_num at hcop
          omega
        subst a
        simpa [E5.pt,principalKernel,archWindowI_eq] using (hP Y β hY).2.trans
          (mul_le_mul_of_nonneg_left (by linarith) hD.le)

/-- Quantitative major error after integrating the actual corrected local expression. -/
theorem gapPatch_energy (w : Archimedes.Cutoff) : ∃ D : ℝ, 0<D ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ (P C : ℝ), P=Y^(3/50:ℝ) → 2≤P → 8*P≤Y → 4*P^2<Y → 0≤C →
    ∀ (Z : Finset DirichletZeroOccurrence) (L h H R H₁ : ℕ) (p : ℝ),
    (∀ j∈paperArcs P, ∀ β∈Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖Romanoff.primeSum w.w Y (E5.pt j+β) -
        (principalKernel w Y j.1 β - retainedKernel w Y j.1 j.2 Z β)‖ ≤ C*Y^(233/250:ℝ)*Real.log Y^2) →
    (∫ x in Set.Ioc p (p+1), ‖patchHigh Y P L (paperArcs P) (gapBranch w Y Z L h H R H₁) x‖^2) ≤
      (4*(C+3*D)^2)*Y^(1-7/1000:ℝ) := by
  obtain ⟨D,hD,hmodel⟩ := parity_model_mismatch w
  refine ⟨D,hD,?_⟩
  filter_upwards [major_error_absorb_log,eventually_ge_atTop (Real.exp 2)] with Y ⟨hY,hAr⟩ hY2
  intro P C hP hP2 hPY hs hC Z L h H R H₁ p hF
  have hlog : 2≤Real.log Y := by simpa using Real.log_le_log (Real.exp_pos 2) hY2
  have hY₁ : 1≤Y := by
    calc
      1 = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp 2 := Real.exp_le_exp.mpr (by norm_num)
      _ ≤ Y := hY2
  have hpS : P≤Y^(233/250:ℝ) := hP ▸ Real.rpow_le_rpow_of_exponent_le hY₁ (by norm_num)
  have hn : (1:ℝ)≤Real.log Y^2 := one_le_pow₀ (by linarith)
  have hB (j : ArcIndex) (hj : j∈paperArcs P) (β : ℝ)
      (hb : β∈Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1)) :
      ‖gapBranch w Y Z L h H R H₁ j β‖≤(C+3*D)*Y^(233/250:ℝ)*Real.log Y^2 := by
    have hv := hmodel hY₁ hP2 hPY j hj β hb
    have hdiff : ‖gapBranch w Y Z L h H R H₁ j β‖ ≤
        ‖Romanoff.primeSum w.w Y (E5.pt j+β) -
          (principalKernel w Y j.1 β - retainedKernel w Y j.1 j.2 Z β)‖ +
          ‖Romanoff.modelSum w.w Y (E5.pt j+β) -
          (if 2<j.1 then 0 else principalKernel w Y j.1 β)‖ := by
      have HH := paperWeight_norm_le L h H R H₁ (E5.pt j+β)
      unfold gapBranch
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) HH).trans ?_
      have he : Romanoff.primeSum w.w Y (E5.pt j+β) - Romanoff.modelSum w.w Y (E5.pt j+β) -
          (if 2<j.1 then principalKernel w Y j.1 β else 0) + retainedKernel w Y j.1 j.2 Z β =
          (Romanoff.primeSum w.w Y (E5.pt j+β) -
            (principalKernel w Y j.1 β - retainedKernel w Y j.1 j.2 Z β)) -
          (Romanoff.modelSum w.w Y (E5.pt j+β) - (if 2<j.1 then 0 else principalKernel w Y j.1 β)) := by
        split_ifs <;> ring
      rw [he]
      exact norm_sub_le _ _
    refine hdiff.trans ((add_le_add (hF j hj β hb) hv).trans ?_)
    have h₂ : 1+2*P≤3*Y^(233/250:ℝ) := by linarith
    have hv₂ := mul_le_mul_of_nonneg_left h₂ hD.le
    have h₃ : D*(3*Y^(233/250:ℝ)) ≤ D*(3*Y^(233/250:ℝ))*Real.log Y^2 :=
      le_mul_of_one_le_right (by positivity) hn
    linarith
  let K := (C+3*D)*Y^(233/250:ℝ)*Real.log Y^2
  refine (patchHigh_power_le L _ _ (fun j _ => gapBranch_cont w hY Z L h H R H₁ j)
    hY (by linarith) hs (subset_refl _) 2 (by decide)).trans ?_
  let G := fun j : ArcIndex => ((fun β : ℝ => E5.pt j+β) ⁻¹' highDigit L).indicator (gapBranch w Y Z L h H R H₁ j)
  have hTerm (j : ArcIndex) (hj : j∈paperArcs P) :
      (∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1), ‖G j β‖^2) ≤
        K^2*(4*P/((j.1:ℝ)*Y)) := by
    apply local_arc_error_le Y P j K (G j) hY (by linarith) hj (by dsimp [K]; positivity)
    intro β hb
    by_cases hf : E5.pt j+β∈highDigit L
    · have hm : β∈(fun t : ℝ => E5.pt j+t) ⁻¹' highDigit L := hf
      dsimp only [G]
      rw [indicator_of_mem hm]
      exact hB j hj β hb
    · have hm : β∉ (fun t : ℝ => E5.pt j+t) ⁻¹' highDigit L := hf
      dsimp only [G]
      rw [indicator_of_notMem hm,norm_zero]
      dsimp [K]
      positivity
  refine (sum_le_sum hTerm).trans ?_
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (all_arc_lengths_le hY (by linarith)) (sq_nonneg _)).trans ?_
  rw [hP]
  exact hAr (C+3*D)

lemma complex_norm_sub_sq (u v : ℂ) : ‖u-v‖^2 ≤ 2*(‖u‖^2+‖v‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2).trans (by nlinarith [sq_nonneg (‖u‖-‖v‖)])

lemma major_energy_sub_le (A : Major) (F G : ℕ→ℕ→ℝ→ℂ)
    (hF : ∀ q a, Continuous (F q a)) (hG : ∀ q a, Continuous (G q a)) :
    A.energy (fun q a β => F q a β-G q a β) ≤ 2*(A.energy F+A.energy G) := by
  unfold Major.energy
  rw [← sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro q _
  unfold Major.slice
  let f (a : ℕ) (β : ℝ) := (A.gate q a).indicator (fun β => ‖F q a β‖^2) β
  let g (a : ℕ) (β : ℝ) := (A.gate q a).indicator (fun β => ‖G q a β‖^2) β
  have hf : IntegrableOn (fun β => ∑ a ∈ Major.reduced q, f a β) (A.window q) := by
    apply integrable_finsetSum
    intro a _
    exact ((hF q a).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.indicator (A.measurableSet_gate q a)
  have hg : IntegrableOn (fun β => ∑ a ∈ Major.reduced q, g a β) (A.window q) := by
    apply integrable_finsetSum
    intro a _
    exact ((hG q a).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.indicator (A.measurableSet_gate q a)
  change _ ≤ 2*((∫ β in A.window q, ∑ a ∈ Major.reduced q,f a β) + ∫ β in A.window q,∑ a ∈ Major.reduced q,g a β)
  rw [← integral_add hf hg,← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ (fun _ => sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
  · exact (hf.add hg).const_mul 2
  · filter_upwards [] with β
    rw [← sum_add_distrib,mul_sum]
    apply sum_le_sum
    intro a _
    by_cases hb : β∈A.gate q a
    · simpa [f,g,indicator_of_mem hb] using complex_norm_sub_sq (F q a β) (G q a β)
    · simp [f,g,indicator_of_notMem hb]

lemma patchHigh_filter_eq (Y P : ℝ) (L : ℕ) (S : Finset ArcIndex) (f : ArcIndex→ℝ→ℂ)
    (p : ArcIndex→Prop) [DecidablePred p] :
    patchHigh Y P L (S.filter p) f = patchHigh Y P L S (fun j => if p j then f j else 0) := by
  funext x
  unfold patchHigh
  by_cases hx : x∈highDigit L
  · simp only [indicator_of_mem hx,arcPatch,sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : p j <;> simp [hj,arcLocal]
  · simp [indicator_of_notMem hx]

/-- The complete non-parity piece (principal and retained zeros), with a
uniform `Y H^(-1/4)` bound for a uniform I4 mass bound `D`. -/
theorem upperPatch_energy (D : ℝ) : ∃ C : ℝ, 0≤C ∧
    ∀ (A : Major) (hs : A.s=entropyExponent) (hC : A.C=4) (hP : 0<A.P) (hsize : 4*A.P^2<A.Y)
      (w : Archimedes.Cutoff) (Z : Finset DirichletZeroOccurrence) (T : ℝ) (h R H₁ : ℕ) (p : ℝ),
      (↑Z : Set DirichletZeroOccurrence) ⊆ retainedZeroOccurrences A.P T →
      (∑ z ∈ Z, A.Y^(occurrenceRealPart z-1)) ≤ D →
      (∫ x in Set.Ioc p (p+1), ‖patchHigh A.Y A.P A.L (paperArcs A.P)
        (upperBranch w A.Y Z A.L h A.H R H₁) x‖^2) ≤ C*A.Y*(A.H:ℝ)^(-(1/4:ℝ)) := by
  obtain ⟨B,hB,hRet⟩ := retainedEnergy_uniform
  let K := ∑' q, principalWeight entropyExponent q
  have hK : 0≤K := tsum_nonneg (principalWeight_nonneg _)
  refine ⟨2*Real.sqrt 12*(K*(5/2)+B*10*D^2),by positivity,?_⟩
  intro A hs hC hP hSize w Z T h R H₁ p hZ hD
  let F (q a : ℕ) (β : ℝ) := Q₀ A.H ((a:ℝ)/q+β) * principalKernel w A.Y q β
  let G (q a : ℕ) (β : ℝ) := Q₀ A.H ((a:ℝ)/q+β) * retainedKernel w A.Y q a Z β
  let M (x : ℝ) := (lacunary x A.L)^h * ParityArc.W R H₁ x
  have hFc (q a : ℕ) : Continuous (F q a) :=
    ((continuous_Q₀ _).comp (continuous_const.add continuous_id)).mul
      (continuous_const.mul (archWindowI_cont w A.Y_pos))
  have hGc (q a : ℕ) : Continuous (G q a) :=
    ((continuous_Q₀ _).comp (continuous_const.add continuous_id)).mul
      (continuous_retainedKernel w A.Y_pos q a Z)
  have hM : Continuous M := ((continuous_lacunary _).pow _).mul (ParityArc.W_continuous _ _)
  have hM1 (x : ℝ) : ‖M x‖≤1 := by
    rw [show ‖M x‖ = ‖lacunary x A.L‖^h * ‖ParityArc.W R H₁ x‖ by simp [M,norm_mul]]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (normalized_norm_le_one _ _) (n:=h))
      (ParityArc.norm_W_le_one _ _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have he := nonParity_patch_single A (p:=p) hP hSize (fun q a β => F q a β-G q a β)
    (fun q a => (hFc q a).sub (hGc q a)) M hM hM1
  have hgate (j : ArcIndex) : (fun β => E5.pt j+β) ⁻¹' highDigit A.L = A.gate j.1 j.2 := by
    rfl
  have hpatch : patchHigh A.Y A.P A.L (paperArcs A.P) (upperBranch w A.Y Z A.L h A.H R H₁) =
      arcPatch A.Y A.P (nonParityArcs A.P) (fun j β => (A.gate j.1 j.2).indicator
        (fun β => (F j.1 j.2 β-G j.1 j.2 β)*M (E5.pt j+β)) β) := by
    let p0 (j : ArcIndex) (β : ℝ) := (principalKernel w A.Y j.1 β-retainedKernel w A.Y j.1 j.2 Z β)*
      paperWeight A.L h A.H R H₁ (E5.pt j+β)
    have hp0 : upperBranch w A.Y Z A.L h A.H R H₁ = (fun j => if 2<j.1 then p0 j else 0) := by
      funext j β
      by_cases hq : 2<j.1 <;> simp [upperBranch,hq,p0]
    rw [hp0,← patchHigh_filter_eq A.Y A.P A.L (paperArcs A.P) p0 (fun j => 2<j.1),patchHigh_eq]
    congr 1
    funext j β
    rw [hgate j]
    by_cases hj : β∈A.gate j.1 j.2
    · simp only [indicator_of_mem hj,F,G,M,paperWeight,E5.pt,p0]
      ring
    · simp [indicator_of_notMem hj]
  rw [hpatch]
  refine he.trans ((major_energy_sub_le A F G hFc hGc).trans ?_)
  have hPterm : A.energy F ≤ A.scale*K*((5/2)*A.Y) := by
    have heq : F = packet A.H (fun q _ => principalCoeff q) (archWindowI w.w A.Y) := by
      funext q a β
      unfold F packet principalKernel
      ring
    rw [heq]
    simpa [K,hs] using concrete_principal_energy A w
  have hZterm := hRet A hs w Z T D hZ hD
  refine (mul_le_mul_of_nonneg_left (add_le_add hPterm hZterm) (by norm_num)).trans_eq ?_
  unfold Major.scale
  rw [hC,show (3:ℝ)*4=12 by norm_num]
  ring

end E8
