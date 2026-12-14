import E8.RealPieces
import E8.FinalShell

/-! # Assemble the five real pieces and the low-zeta correction -/
namespace E8.Assembly
open Finset Set MeasureTheory ShiftKernel E8.FinalShell

lemma periodL2_continuous {a : ℝ} {f : ℝ→ℂ} (hf : Continuous f) : PeriodL2 a f := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=a) (b:=a+1)).exists_bound_of_continuousOn hf.continuousOn
  exact periodL2_of_bound hf.measurable C (fun x hx => hC x (Set.Ioc_subset_Icc_self hx))

lemma periodL2_mask {a : ℝ} {f : ℝ→ℂ} (hf : Continuous f) {s : Set ℝ}
    (hs : MeasurableSet s) : PeriodL2 a (s.indicator f) :=
  (periodL2_continuous hf).indicator hs.nullMeasurableSet

lemma periodToCircle_add {a : ℝ} {f g : ℝ→ℂ} (hf : PeriodL2 a f) (hg : PeriodL2 a g) :
    periodToCircle (hf.add hg) = periodToCircle hf + periodToCircle hg := by
  apply Lp.ext
  filter_upwards [((hf.add hg).memLp_liftIoc.haarAddCircle).coeFn_toLp,
    hf.memLp_liftIoc.haarAddCircle.coeFn_toLp, hg.memLp_liftIoc.haarAddCircle.coeFn_toLp,
    Lp.coeFn_add (periodToCircle hf) (periodToCircle hg)] with t hfg hu hv hadd
  dsimp only [periodToCircle] at hadd ⊢
  simp only [Pi.add_apply] at hadd
  rw [hadd,hfg,hu,hv]
  rfl

lemma norm_add_sq_le_two (f g : CircleL2) : ‖f+g‖^2 ≤ 2*(‖f‖^2+‖g‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith [sq_nonneg (‖f‖-‖g‖)])

lemma periodToCircle_coeff_le {a : ℝ} {f : ℝ→ℂ} (hf : PeriodL2 a f) (n : ℤ) :
    ‖fourierCoeff (⇑(periodToCircle hf)) n‖ ≤ ∫ x in Set.Ioc a (a+1), ‖f x‖ := by
  rw [periodLift_coeff]
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_mul,Romanoff.phase_norm])

/-- All continuous local branches are stored before applying the high-set and
arc masks. This keeps no measure-theoretic assumptions in the final glue. -/
structure RealMajorPieces (f : ℝ→ℂ) (Y P : ℝ) where
  nonParity : ArcIndex → ℝ → ℂ
  highZero : ArcIndex → ℝ → ℂ
  lowZero : ArcIndex → ℝ → ℂ
  error : ArcIndex → ℝ → ℂ
  cont0 : ∀ j ∈ paperArcs P, Continuous (nonParity j)
  cont1 : ∀ j ∈ paperArcs P, Continuous (highZero j)
  cont2 : ∀ j ∈ paperArcs P, Continuous (lowZero j)
  cont3 : ∀ j ∈ paperArcs P, Continuous (error j)
  decompose : ∀ j ∈ paperArcs P, ∀ β ∈ Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
    f (E5.pt j+β) = nonParity j β + highZero j β + lowZero j β + error j β

/-- Finite arc partition, masks, Fourier coefficient, and Haar L² normalization
are all implemented here. Only the local quantitative upper bounds are hypotheses. -/
theorem shellPieces_of_realBranches {w : ℝ→ℝ} {k : ℕ} {Y C₀ C₁ C₂ C₃ C₄ : ℝ}
    (hY : 0<Y) (hG : ArcGuards Y)
    (hCs : 0≤C₀ ∧ 0≤C₁ ∧ 0≤C₂ ∧ 0≤C₃ ∧ 0≤C₄) :
    let P := paperP Y
    let b := blockBits k
    let h := longBudget k
    let L := Romanoff.paperLength Y h
    let d := ShellScales.highExponent Y b
    let base := arcBase Y P
    let f := realFull w Y L h (2^b) (2^d) (2^b)
    ∀ (M : RealMajorPieces f Y P),
    (∫ x in Set.Ioc base (base+1), ‖(highDigit L)ᶜ.indicator f x‖^2) ≤
      C₀*Y*(1-(1:ℝ)/350)^(2*h-2) →
    (∫ x in Set.Ioc base (base+1), ‖(highMinor Y P L).indicator f x‖^2) ≤
      C₃*Y*Y^(-(7/1000:ℝ)) →
    (∫ x in Set.Ioc base (base+1), ‖patchHigh Y P L (paperArcs P) M.nonParity x‖^2) ≤
      C₁*Y*((2:ℝ)^b)^(-(1/4:ℝ)) →
    (∫ x in Set.Ioc base (base+1), ‖patchHigh Y P L (paperArcs P) M.highZero x‖^2) ≤
      C₂*Y*((2:ℝ)^b)^(-(1/2:ℝ)) →
    (∫ x in Set.Ioc base (base+1), ‖patchHigh Y P L (paperArcs P) M.error x‖^2) ≤
      C₄*Y*Y^(-(7/1000:ℝ)) →
    (∫ x in Set.Ioc base (base+1), ‖patchHigh Y P L (paperArcs P) M.lowZero x‖) ≤ 1/2 →
    ShellPieces w (C₀+C₁+C₂+2*(C₃+C₄)) k Y := by
  intro P b h L d base f M h₀ h₃ h₁ h₂ h₄ hlo
  let o := (highDigit L)ᶜ.indicator f
  let mi := (highMinor Y P L).indicator f
  let np := patchHigh Y P L (paperArcs P) M.nonParity
  let hi := patchHigh Y P L (paperArcs P) M.highZero
  let lo := patchHigh Y P L (paperArcs P) M.lowZero
  let er := patchHigh Y P L (paperArcs P) M.error
  have hc : Continuous f := realFull_cont _ _ _ _ _ _ _
  have fo : PeriodL2 base o := periodL2_mask hc (measurableSet_highDigit L).compl
  have fm : PeriodL2 base mi := periodL2_mask hc (measurableSet_highMinor Y P L)
  have fp : PeriodL2 base np := patchHigh_memLp Y P base L _ _ M.cont0
  have fh : PeriodL2 base hi := patchHigh_memLp Y P base L _ _ M.cont1
  have fl : PeriodL2 base lo := patchHigh_memLp Y P base L _ _ M.cont2
  have fe : PeriodL2 base er := patchHigh_memLp Y P base L _ _ M.cont3
  have ff : PeriodL2 base f := periodL2_continuous hc
  have hu : periodToCircle ff = exactFull w k Y := by
    apply periodLift_full
    intro x hx
    simp only [f,exactFull,weightedFull,paperPolynomial_apply_real,realFull,paperWeight,← mul_assoc,L,h,b,d]
  have hsmall : 4*P^2<Y := by linarith [hG.disjoint, sq_nonneg P]
  have hx (x : ℝ) (hxJ : x∈Set.Ioc base (base+1)) :
      f x-lo x = o x+np x+hi x+(mi x+er x) := by
    by_cases hxH : x∈highDigit L
    · have hn : x∉(highDigit L)ᶜ := fun h => h hxH
      have ho_ : o x=0 := indicator_of_notMem hn _
      rw [ho_,zero_add]
      by_cases hxM : onMajorArc Y P x
      · obtain ⟨j,hj,hxj⟩ := (paperArcs_cover hY hG.p_pos hG.disjoint hxJ).mp hxM
        have hnot : x∉highMinor Y P L := fun h => h.2 hxM
        have hmi : mi x=0 := indicator_of_notMem hnot _
        have ht : E5.pt j+(x-E5.pt j)=x := by ring
        have hβ : x-E5.pt j∈Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1) :=
          (center_plus_window j _).mp (ht.symm ▸ hxj)
        have H := M.decompose j hj _ hβ
        rw [ht] at H
        simp only [lo,np,hi,er,patchHigh,indicator_of_mem hxH,hmi,zero_add]
        have hArc (G : ArcIndex→ℝ→ℂ) : arcPatch Y P (paperArcs P) G x = G j (x-E5.pt j) :=
          arcPatch_eq_at G hY hG.p_pos hsmall (subset_refl _) hj hxj
        simp only [hArc]
        linear_combination H
      · have hn : ∀ j∈paperArcs P, x∉rationalArc Y P j.1 j.2 := fun j hj hjx =>
          hxM ((paperArcs_cover hY hG.p_pos hG.disjoint hxJ).2 ⟨j,hj,hjx⟩)
        have hm : x∈highMinor Y P L := ⟨hxH,hxM⟩
        simp only [lo,np,hi,er,patchHigh,indicator_of_mem hxH,arcPatch_eq_zero _ hn,
          mi,indicator_of_mem hm,sub_zero,zero_add,add_zero]
    · have hc : x ∈ (highDigit L)ᶜ := hxH
      have hmi : x∉highMinor Y P L := fun h => hxH h.1
      simp only [lo,np,hi,er,patchHigh,indicator_of_notMem hxH,o,indicator_of_mem hc,
        mi,indicator_of_notMem hmi,sub_zero,add_zero]
  have heq := periodLift_decompose ff fl fo fp fh (fm.add fe) hx
  rw [hu,periodToCircle_add fm fe] at heq
  refine ⟨periodToCircle fl,fun n => (periodToCircle_coeff_le fl n).trans hlo,?_⟩
  refine ⟨⟨periodToCircle fo,periodToCircle fp,periodToCircle fh,periodToCircle fm+periodToCircle fe,heq,?_,?_,?_,?_⟩⟩
  · rw [periodLift_norm_sq]
    exact h₀.trans (by gcongr <;> linarith [hCs.1,hCs.2.1,hCs.2.2.1,hCs.2.2.2.1,hCs.2.2.2.2])
  · rw [periodLift_norm_sq]
    exact h₁.trans (by gcongr <;> linarith [hCs.1,hCs.2.1,hCs.2.2.1,hCs.2.2.2.1,hCs.2.2.2.2])
  · rw [periodLift_norm_sq]
    exact h₂.trans (by gcongr <;> linarith [hCs.1,hCs.2.1,hCs.2.2.1,hCs.2.2.2.1,hCs.2.2.2.2])
  · refine (norm_add_sq_le_two _ _).trans ?_
    rw [periodLift_norm_sq,periodLift_norm_sq]
    refine (mul_le_mul_of_nonneg_left (add_le_add h₃ h₄) (by norm_num)).trans ?_
    nlinarith [mul_nonneg (show 0≤C₀+C₁+C₂ by linarith [hCs.1,hCs.2.1,hCs.2.2.1])
      (show 0≤Y*Y^(-(7/1000:ℝ)) by positivity)]

end E8.Assembly
