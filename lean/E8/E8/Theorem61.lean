import E8.AssembledSection6
import E8.ParityLocal

/-! # The exponential-decay theorem for growing budgets -/
namespace E8
open Set Finset MeasureTheory Filter FinalShell Assembly

abbrev qZero : ArcIndex := ⟨1,0⟩
abbrev qHalf : ArcIndex := ⟨2,1⟩

lemma parity_indices {P : ℝ} (hP : 2≤P) :
    (paperArcs P).filter (fun j => j.1≤2) = {qZero,qHalf} := by
  classical
  ext j
  rcases j with ⟨q,a⟩
  rw [Finset.mem_filter,arcIndex_mem]
  change ((1≤q ∧ q≤⌊P⌋₊) ∧ a<q ∧ a.Coprime q) ∧ q≤2 ↔
    (⟨q,a⟩ : ArcIndex)∈({qZero,qHalf} : Finset ArcIndex)
  constructor
  · rintro ⟨⟨⟨hq,_⟩,ha,hcop⟩,h⟩
    rcases (show q=1 ∨ q=2 by omega) with rfl | rfl
    · have har : a=0 := by omega
      subst a
      simp
    · have hn : a≠0 := fun e => by subst a; norm_num at hcop
      have har : a=1 := by omega
      subst a
      simp
  · intro h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    have hf : 2≤⌊P⌋₊ := Nat.le_floor (by exact hP)
    rcases h with e | e
    · cases e
      exact ⟨⟨⟨by decide,(by decide : (1:ℕ)≤2).trans hf⟩,by decide,by decide⟩,by decide⟩
    · cases e
      exact ⟨⟨⟨by decide,hf⟩,by decide,by decide⟩,by decide⟩

lemma parity_sum_arcs {P : ℝ} (hP : 2≤P) (f : ArcIndex→ℝ) (hf : ∀ j, 2<j.1 → f j=0) :
    (∑ j∈paperArcs P, f j) = f qZero+f qHalf := by
  have h : (∑ j ∈ (paperArcs P).filter (fun j => j.1≤2), f j) = ∑ j∈paperArcs P, f j := by
    apply sum_subset (filter_subset _ _)
    intro j hj hnot
    apply hf j
    by_contra! H
    exact hnot (mem_filter.mpr ⟨hj,H⟩)
  rw [← h,parity_indices hP,sum_insert (by decide : qZero∉({qHalf} : Finset ArcIndex)),sum_singleton]

lemma retainedKernel_at_parity (w : Archimedes.Cutoff) (Y P T β : ℝ) {q a : ℕ}
    (hq : q=1 ∨ q=2) (Z : Finset DirichletZeroOccurrence)
    (hZ : (↑Z : Set DirichletZeroOccurrence)⊆retainedZeroOccurrences P T) :
    retainedKernel w Y q a Z β = retainedKernel w Y q a (Z.filter (fun z => (z.1:ℕ)=1)) β := by
  unfold retainedKernel
  symm
  apply sum_subset (filter_subset _ _)
  intro z hz hn
  have hd : ¬(z.1:ℕ)∣q := by
    intro hD
    have hh : z ∈ ParityConcrete.retainedAtDenominator P T q := ⟨hZ hz,hD⟩
    rw [ParityConcrete.retainedAt_parity_eq P T hq] at hh
    exact hn (mem_filter.mpr ⟨hz,hh.2⟩)
  simp [retainedCoeff,Gauss.zeroCoeff,hd]

lemma parity_high_eq_local (w : Archimedes.Cutoff) {Y P T : ℝ} (hY : 0<Y)
    (hm : ∀ t, t<1/2 ∨ 3<t → w.w t=0) (Z : Finset DirichletZeroOccurrence)
    (hZ : (↑Z : Set DirichletZeroOccurrence)⊆retainedZeroOccurrences P T)
    (L h H R H₁ : ℕ) (hR : Even R) (j : ArcIndex)
    (hq : j.1=1 ∨ j.1=2) (ha : j.2.Coprime j.1) (hc : ParityLocal.point j.1 = E5.pt j) (β : ℝ) :
    ((fun t => E5.pt j+t) ⁻¹' highDigit L).indicator (parityBranch w Y (zeroAbove H₁ Z) L h H R H₁ j) β =
      ParityLocal.parityHigh w.w Y j.1 L h H R H₁ digitEta (Z.filter (fun z => (z.1:ℕ)=1)) β := by
  classical
  have hn : ¬2<j.1 := by omega
  have hsub : (↑(zeroAbove H₁ Z) : Set DirichletZeroOccurrence)⊆retainedZeroOccurrences P T :=
    fun z hz => hZ (mem_filter.mp hz).1
  rw [ParityLocal.parityHigh_eq_archWindow hY hm hq ha L h H R H₁ hR digitEta _
    (fun z hz => (mem_filter.mp hz).2) β,hc]
  have hf : (zeroAbove H₁ Z).filter (fun z => (z.1:ℕ)=1) =
      ParityConcrete.highFamily (Z.filter (fun z => (z.1:ℕ)=1)) H₁ := by
    unfold zeroAbove ParityConcrete.highFamily
    ext z
    constructor
    · intro hz
      obtain ⟨hhz,h1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hhz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,h1⟩,hh⟩
    · intro hz
      obtain ⟨hhz,hh⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,h1⟩ := Finset.mem_filter.mp hhz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,hh⟩,h1⟩
  have he := retainedKernel_at_parity w Y P T β hq _ hsub (a:=j.2)
  rw [hf] at he
  by_cases hh : E5.pt j+β∈highDigit L
  · have hpre : β∈(fun t => E5.pt j+t) ⁻¹' highDigit L := hh
    rw [indicator_of_mem hpre,parityBranch,if_neg hn,he]
    have hm : E5.pt j+β∈ParityLocal.highSet L digitEta := hh
    simp [ParityLocal.highCutoff,indicator_of_mem hm,ParityLocal.paperWeight,retainedKernel,
      retainedCoeff,ParityConcrete.location,paperWeight]
  · have hpre : β∉(fun t => E5.pt j+t) ⁻¹' highDigit L := hh
    have hm : E5.pt j+β∉ParityLocal.highSet L digitEta := hh
    simp [indicator_of_notMem hpre,ParityLocal.highCutoff,indicator_of_notMem hm]

lemma parity_low_eq_local (w : Archimedes.Cutoff) {Y P T : ℝ} (hY : 0<Y)
    (hm : ∀ t, t<1/2 ∨ 3<t → w.w t=0) (Z : Finset DirichletZeroOccurrence)
    (hZ : (↑Z : Set DirichletZeroOccurrence)⊆retainedZeroOccurrences P T)
    (L h H R H₁ : ℕ) (hR : Even R) (j : ArcIndex)
    (hq : j.1=1 ∨ j.1=2) (ha : j.2.Coprime j.1) (hc : ParityLocal.point j.1 = E5.pt j) (β : ℝ) :
    ((fun t => E5.pt j+t) ⁻¹' highDigit L).indicator (parityBranch w Y (zeroBelow H₁ Z) L h H R H₁ j) β =
      ParityLocal.parityLow w.w Y j.1 L h H R H₁ digitEta (Z.filter (fun z => (z.1:ℕ)=1)) β := by
  classical
  have hn : ¬2<j.1 := by omega
  have hsub : (↑(zeroBelow H₁ Z) : Set DirichletZeroOccurrence)⊆retainedZeroOccurrences P T :=
    fun z hz => hZ (mem_filter.mp hz).1
  rw [ParityLocal.parityLow_eq_archWindow hY hm hq ha L h H R H₁ hR digitEta _
    (fun z hz => (mem_filter.mp hz).2) β,hc]
  have hf : (zeroBelow H₁ Z).filter (fun z => (z.1:ℕ)=1) =
      ParityConcrete.lowFamily (Z.filter (fun z => (z.1:ℕ)=1)) H₁ := by
    unfold zeroBelow ParityConcrete.lowFamily
    ext z
    constructor
    · intro hz
      obtain ⟨hhz,h1⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,hh⟩ := Finset.mem_filter.mp hhz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,h1⟩,hh⟩
    · intro hz
      obtain ⟨hhz,hh⟩ := Finset.mem_filter.mp hz
      obtain ⟨hz,h1⟩ := Finset.mem_filter.mp hhz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,hh⟩,h1⟩
  have he := retainedKernel_at_parity w Y P T β hq _ hsub (a:=j.2)
  rw [hf] at he
  by_cases hh : E5.pt j+β∈highDigit L
  · have hpre : β∈(fun t => E5.pt j+t) ⁻¹' highDigit L := hh
    rw [indicator_of_mem hpre,parityBranch,if_neg hn,he]
    have hm : E5.pt j+β∈ParityLocal.highSet L digitEta := hh
    simp [ParityLocal.highCutoff,indicator_of_mem hm,ParityLocal.paperWeight,retainedKernel,
      retainedCoeff,ParityConcrete.location,paperWeight]
  · have hpre : β∉(fun t => E5.pt j+t) ⁻¹' highDigit L := hh
    have hm : E5.pt j+β∉ParityLocal.highSet L digitEta := hh
    simp [indicator_of_notMem hpre,ParityLocal.highCutoff,indicator_of_notMem hm]

/-- Instantiate the parity contribution at the exact shell sizes. -/
theorem parityLocalEstimates_of_I4_I5 (h₄ : I4) (h₅ : I5) (w : Archimedes.Cutoff) :
    ∃ C Y₀ : ℝ, ∃ B₀ : ℕ, 0≤C ∧ ParityLocalEstimates w C Y₀ B₀ := by
  have hm (t : ℝ) (ht : t<1/2 ∨ 3<t) : w.w t=0 := w.zero_off t
    (fun h => ht.elim (not_lt_of_ge h.1) (not_lt_of_ge h.2))
  obtain ⟨C,Y₀,Hmin,hC,hBound⟩ := ParityLocal.local_two_arc_bounds h₄ h₅ (w.smooth.of_le (by simp)) hm
  refine ⟨C,Y₀,⌈Hmin⌉₊,hC.le,?_⟩
  intro Y k hY₀ hk hB hs hg hfin P h L b H R g
  have hY : 0<Y := by linarith [hs.shell_large]
  have hP2 : 2≤P := paperP_ge_two hY hg
  have hNatPow (n : ℕ) : n≤2^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hh : 0 < (2:ℕ)^n := by positivity
      rw [pow_succ]
      omega
  have hh : Hmin ≤ (2:ℝ)^b := (Nat.le_ceil Hmin).trans (by exact_mod_cast hB.trans (hNatPow b))
  have hScl : 32*(2:ℝ)^b≤Y := by
    have hd : (2:ℝ)^ShellScales.highExponent Y b ≥ 2 := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hs.high_exponent_pos)
    have h := mul_le_mul_of_nonneg_right hd (show 0≤(2:ℝ)^b by positivity)
    linarith [hs.high_span_upper]
  obtain ⟨hEven,hFin,Hh,Hl⟩ := hBound Y b L h H hY₀ hh hScl
  have hLoc : (retainedZeroOccurrences P (paperT Y)).Finite := hFin
  have hzEq : hFin.toFinset = hfin.toFinset := rfl
  have hEven' : Even R := hs.high_stride_even
  have hZ : (↑hfin.toFinset : Set DirichletZeroOccurrence) ⊆ retainedZeroOccurrences P (paperT Y) :=
    fun z hz => hfin.mem_toFinset.mp hz
  have hCast : (H:ℝ)=(2:ℝ)^b := by dsimp [H]; norm_cast
  have hR : ParityConcrete.blockStep Y H=R := by
    unfold ParityConcrete.blockStep R ShellScales.highExponent ShellScales.floorLog2 Romanoff.paperLength
    rw [hCast]
  rw [hR,hzEq] at Hh Hl
  have hpZ : ParityLocal.point qZero.1=E5.pt qZero := by simp [ParityLocal.point,E5.pt]
  have hpH : ParityLocal.point qHalf.1=E5.pt qHalf := by norm_num [ParityLocal.point,E5.pt]
  have hP : 0<P := hg.p_pos
  have hR₀ : 0≤arcRadius Y P qZero.1 := by unfold arcRadius; positivity
  have hR₁ : 0≤arcRadius Y P qHalf.1 := by unfold arcRadius; positivity
  constructor
  · rw [parity_sum_arcs hP2 (fun j => ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖(g j).indicator (parityBranch w Y (zeroAbove H hfin.toFinset) L h H R H j) β‖^2)]
    · simp_rw [g,parity_high_eq_local w hY hm _ hZ L h H R H hEven' qZero (.inl rfl) (by decide) hpZ,
        parity_high_eq_local w hY hm _ hZ L h H R H hEven' qHalf (.inr rfl) (by decide) hpH,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -arcRadius Y P qZero.1≤arcRadius Y P qZero.1),
        ← intervalIntegral.integral_of_le (by linarith : -arcRadius Y P qHalf.1≤arcRadius Y P qHalf.1)]
      have hb : C*Y/Real.sqrt (H:ℝ)=C*Y*((2:ℝ)^b)^(-(1/2:ℝ)) := by
        rw [hCast,Real.sqrt_eq_rpow,div_eq_mul_inv,Real.rpow_neg (by positivity)]
      exact (show _ ≤ C*Y/Real.sqrt (H:ℝ) from Hh).trans_eq hb
    · intro j hj
      change (∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
        ‖(g j).indicator (parityBranch w Y (zeroAbove H hfin.toFinset) L h H R H j) β‖^2) = 0
      have hzero (β : ℝ) : (g j).indicator
          (parityBranch w Y (zeroAbove H hfin.toFinset) L h H R H j) β = 0 := by
        by_cases hβ : β∈g j
        · rw [indicator_of_mem hβ,parityBranch,if_pos hj]
        · exact indicator_of_notMem hβ _
      simp only [hzero,norm_zero,zero_pow (by decide : (2:ℕ)≠0),integral_zero]
  · rw [parity_sum_arcs hP2 (fun j => ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖(g j).indicator (parityBranch w Y (zeroBelow H hfin.toFinset) L h H R H j) β‖)]
    · simp_rw [g,parity_low_eq_local w hY hm _ hZ L h H R H hEven' qZero (.inl rfl) (by decide) hpZ,
        parity_low_eq_local w hY hm _ hZ L h H R H hEven' qHalf (.inr rfl) (by decide) hpH,
        integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : -arcRadius Y P qZero.1≤arcRadius Y P qZero.1),
        ← intervalIntegral.integral_of_le (by linarith : -arcRadius Y P qHalf.1≤arcRadius Y P qHalf.1)]
      exact Hl
    · intro j hj
      change (∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
        ‖(g j).indicator (parityBranch w Y (zeroBelow H hfin.toFinset) L h H R H j) β‖) = 0
      have hzero (β : ℝ) : (g j).indicator
          (parityBranch w Y (zeroBelow H hfin.toFinset) L h H R H j) β = 0 := by
        by_cases hβ : β∈g j
        · rw [indicator_of_mem hβ,parityBranch,if_pos hj]
        · exact indicator_of_notMem hβ _
      simp only [hzero,norm_zero,integral_zero]

/-- Section 6, Theorem 6.1. The sixth hypothesis is the classical local zero
count invoked in the proof of Step 3 but not included in its displayed I3. -/
theorem theorem_6_1 (h₁ : I1) (h₂ : I2) (h₃ : I3) (h₄ : I4) (h₅ : I5) (h₆ : I6) :
    ∃ K > 0, ∃ X₀ > 1, GlobalExceptionalBound K X₀ :=
  theorem_6_1_of_parity h₁ h₂ h₃ h₄ h₆ (parityLocalEstimates_of_I4_I5 h₄ h₅ paperCutoff)

end E8
