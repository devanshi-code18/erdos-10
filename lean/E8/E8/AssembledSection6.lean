import E8.MajorBranches
import E8.OffAndMinor
import E8.MajorRetained

/-! # Uniform shell assembly with the two parity-arc estimates singled out -/
namespace E8
open Finset Set MeasureTheory Filter ConductorEnergy Assembly FinalShell

noncomputable def zeroBelow (H : ℕ) (S : Finset DirichletZeroOccurrence) : Finset DirichletZeroOccurrence :=
  S.filter (fun z => 1+|z.2.2.1.im| ≤ Real.sqrt (H:ℝ))
noncomputable def zeroAbove (H : ℕ) (S : Finset DirichletZeroOccurrence) : Finset DirichletZeroOccurrence :=
  S.filter (fun z => Real.sqrt (H:ℝ) < 1+|z.2.2.1.im|)

noncomputable def parityBranch (w : Archimedes.Cutoff) (Y : ℝ) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) (β : ℝ) : ℂ :=
  if 2<j.1 then 0 else -retainedKernel w Y j.1 j.2 Z β * paperWeight L h H R H₁ (E5.pt j+β)

lemma parityBranch_cont (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (Z : Finset DirichletZeroOccurrence)
    (L h H R H₁ : ℕ) (j : ArcIndex) : Continuous (parityBranch w Y Z L h H R H₁ j) := by
  unfold parityBranch
  split_ifs
  · exact continuous_const
  · exact (continuous_retainedKernel w hY _ _ _).neg.mul
      ((continuous_paperWeight _ _ _ _ _).comp (continuous_const.add continuous_id))

lemma retainedKernel_split (w : Archimedes.Cutoff) (Y : ℝ) (q a H : ℕ)
    (Z : Finset DirichletZeroOccurrence) (β : ℝ) :
    retainedKernel w Y q a (zeroAbove H Z) β + retainedKernel w Y q a (zeroBelow H Z) β =
    retainedKernel w Y q a Z β := by
  rw [add_comm]
  simpa only [retainedKernel,zeroAbove,zeroBelow,not_le] using
    sum_filter_add_sum_filter_not Z (fun z : DirichletZeroOccurrence => 1+|z.2.2.1.im| ≤ Real.sqrt (H:ℝ))
      (fun z => retainedCoeff z q a * archWindowF w.w Y β z.2.2.1)

noncomputable def trueBranches (w : Archimedes.Cutoff) (Y P : ℝ) (hY : 0<Y)
    (Z : Finset DirichletZeroOccurrence) (L h H R H₁ : ℕ) :
    RealMajorPieces (realFull w.w Y L h H R H₁) Y P where
  nonParity := upperBranch w Y Z L h H R H₁
  highZero := parityBranch w Y (zeroAbove H₁ Z) L h H R H₁
  lowZero := parityBranch w Y (zeroBelow H₁ Z) L h H R H₁
  error := gapBranch w Y Z L h H R H₁
  cont0 := fun j _ => upperBranch_cont w hY Z L h H R H₁ j
  cont1 := fun j _ => parityBranch_cont w hY _ L h H R H₁ j
  cont2 := fun j _ => parityBranch_cont w hY _ L h H R H₁ j
  cont3 := fun j _ => gapBranch_cont w hY _ L h H R H₁ j
  decompose := by
    intro j hj β hb
    unfold realFull upperBranch parityBranch gapBranch
    split_ifs with hpar
    · ring
    · have hz := retainedKernel_split w Y j.1 j.2 H₁ Z β
      linear_combination hz * paperWeight L h H R H₁ (E5.pt j+β)

/-- The two local parity branch bounds, expressed with the real model and all
shift weights. The sums are over both parity centres and zero away from them. -/
def ParityLocalEstimates (w : Archimedes.Cutoff) (C Y₀ : ℝ) (B₀ : ℕ) : Prop :=
  ∀ (Y : ℝ) (k : ℕ), Y₀≤Y → 3≤k → B₀≤blockBits k → ShellScales.Bounds k Y → ArcGuards Y →
    ∀ hfin : (retainedZeroOccurrences (paperP Y) (paperT Y)).Finite,
    let P := paperP Y
    let h := longBudget k
    let L := Romanoff.paperLength Y h
    let b := blockBits k
    let H : ℕ := 2^b
    let R : ℕ := 2^ShellScales.highExponent Y b
    let g (j : ArcIndex) := (fun β => E5.pt j+β) ⁻¹' highDigit L
    (∑ j ∈ paperArcs P, ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖(g j).indicator (parityBranch w Y (zeroAbove H hfin.toFinset) L h H R H j) β‖^2) ≤
        C*Y*((2:ℝ)^b)^(-(1/2:ℝ)) ∧
    (∑ j ∈ paperArcs P, ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖(g j).indicator (parityBranch w Y (zeroBelow H hfin.toFinset) L h H R H j) β‖) ≤ 1/2

lemma characterMajor_eq_romanoff (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (x : ℝ) :
    CharacterMajor.primeSum w Y x = Romanoff.primeSum w.w Y x := by
  rw [CharacterMajor.primeSum_eq_tsum w hY]
  have hs : ∀ n : ℕ, n∉Romanoff.primes Y →
      archWindowKernel w.w Y x n * (CharacterMajor.primeWeight n:ℂ) = 0 := by
    intro n hn
    by_cases hp : Nat.Prime n
    · have hn': ⌊3*Y⌋₊ < n := by
        contrapose! hn
        exact mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp.pos,hn⟩,hp⟩
      have ht := (Nat.floor_lt (by positivity : 0≤3*Y)).mp hn'
      have hz := w.zero_off ((n:ℝ)/Y) (fun h => (not_lt_of_ge ((div_le_iff₀ hY).mp h.2) ht).elim)
      simp [archWindowKernel,hz]
    · simp [CharacterMajor.primeWeight,hp]
  rw [tsum_eq_sum hs]
  unfold Romanoff.primeSum Romanoff.polynomial
  apply sum_congr rfl
  intro n hn
  have hpn := (mem_filter.mp hn).2
  rw [archWindowKernel,CharacterMajor.primeWeight,if_pos hpn,
    Romanoff.phase_eq_circleExp,Complex.ofReal_mul]
  push_cast
  ring_nf

lemma majorRetained_eq_local (w : Archimedes.Cutoff) (Y β : ℝ) (q a : ℕ)
    (Z : Finset DirichletZeroOccurrence) :
    MajorRetained.retainedApprox Z w Y β q a = principalKernel w Y q β - retainedKernel w Y q a Z β := by
  simp only [MajorRetained.retainedApprox,principalKernel,archWindowI_eq]
  congr 1
  unfold MajorRetained.retainedPart retainedKernel
  apply sum_congr rfl
  intro z _
  unfold MajorRetained.occurrenceTerm retainedCoeff
  rw [CharacterMajor.archWindowF_eq_Fρ]

lemma paperP_ge_two {Y : ℝ} (hY : 0<Y) (g : ArcGuards Y) : 2≤paperP Y := by
  apply (Real.log_le_log_iff (by norm_num) g.p_pos).mp
  unfold paperP
  rw [Real.log_rpow hY]
  linarith [g.log_min, Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)]

/-- The actual exponential-decay theorem under the local parity bounds. The
only use of the signed unit-height count is in `pointwise_majorArc_retained`. -/
theorem theorem_6_1_of_parity (hI1 : I1) (hI2 : I2) (hI3 : I3) (hI4 : I4) (hI6 : I6)
    (hParity : ∃ C Y₀ : ℝ, ∃ B₀ : ℕ, 0≤C ∧ ParityLocalEstimates paperCutoff C Y₀ B₀) :
    ∃ K > 0, ∃ X₀ > 1, GlobalExceptionalBound K X₀ := by
  obtain ⟨C₂,Y₂,B₀,hC₂,hPar⟩ := hParity
  obtain ⟨C₀,hC₀,hOff⟩ := offHigh_period_of_I2 hI2 paperCutoff
  obtain ⟨C₃,Y₃,hC₃,hMinor⟩ := highMinor_period_of_I1 hI1 paperCutoff
  obtain ⟨M,D,hM,hD,hMaj⟩ := MajorRetained.pointwise_majorArc_retained hI3 hI4 hI6 paperCutoff
  obtain ⟨C₁,hC₁,hUpper⟩ := upperPatch_energy D
  obtain ⟨D',hD',hGap⟩ := gapPatch_energy paperCutoff
  obtain ⟨Y₄,hGap⟩ := eventually_atTop.mp hGap
  let C₄ := 4*(M+3*D')^2
  let Y₀ := max ((3:ℝ)^500) (max Y₂ (max Y₃ Y₄))
  have hC₄ : 0≤C₄ := by dsimp [C₄]; positivity
  apply exceptional_count_of_pieces (C:=C₀+C₁+C₂+2*(C₃+C₄)) (Y₀:=Y₀) (B₀:=B₀)
    (by positivity) paperCutoff_plateau
  intro Y k hY₀ hk hB₀ hs hg
  have hY : 0<Y := by linarith [hs.shell_large]
  have hy : (3:ℝ)^ (500:ℕ)≤Y := (le_max_left _ _).trans hY₀
  have hy₂ : Y₂≤Y := (le_max_left _ _).trans ((le_max_right _ _).trans hY₀)
  have hy₃ : Y₃≤Y := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY₀))
  have hy₄ : Y₄≤Y := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hY₀))
  let P := paperP Y
  let T := paperT Y
  let b := blockBits k
  let H : ℕ := 2^b
  let h := longBudget k
  let L := Romanoff.paperLength Y h
  let d := ShellScales.highExponent Y b
  let R : ℕ := 2^d
  let a := arcBase Y P
  obtain ⟨hZf,hMass,hMajor⟩ := hMaj Y hy
  let Z := hZf.toFinset
  have hZ : (↑Z : Set DirichletZeroOccurrence) ⊆ retainedZeroOccurrences P T := fun z hz => hZf.mem_toFinset.mp hz
  have hp : 0<P := hg.p_pos
  have hp2 : 2≤P := paperP_ge_two hY hg
  have hsz₀ : 8*P^2<Y := hg.disjoint
  have hsz : 4*P^2<Y := by linarith only [hsz₀,sq_nonneg P]
  obtain ⟨hL,_,_,hGrid⟩ := paper_digit_parameters Y h hs.shell_large (by have := hs.long_pos; omega) hs.long_square hg.log_min
  let A := concreteMajor Y P H L hY hg.beta_width (by dsimp [H]; positivity) hL hGrid
  have F (j : ArcIndex) (hj : j∈paperArcs P) (β : ℝ)
      (hb : β∈Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1)) :
      ‖Romanoff.primeSum paperCutoff.w Y (E5.pt j+β) -
        (principalKernel paperCutoff Y j.1 β - retainedKernel paperCutoff Y j.1 j.2 Z β)‖ ≤
        M*Y^(233/250:ℝ)*Real.log Y^2 := by
    have hq := (arcIndex_bounds hp hj).1
    letI : NeZero j.1 := ⟨by exact_mod_cast hq.ne'⟩
    have hb' : |β|≤arcRadius Y P j.1 := abs_le.mpr hb
    have H := hMajor β j.1 j.2 (arcIndex_bounds hp hj).2 (arcIndex_mem.mp hj).2.2 hb'
    rw [majorRetained_eq_local,characterMajor_eq_romanoff _ hY] at H
    simpa only [E5.pt,show CharacterMajor.remainderExponent=(233/250:ℝ) by norm_num
      [CharacterMajor.remainderExponent,CharacterMajor.heightExponent,CharacterMajor.θ]] using H
  have hu := hUpper A rfl rfl hp hsz paperCutoff Z T h R H a hZ hMass
  have hgBound := hGap Y hy₄ P M rfl hp2 hg.beta_width hsz hM.le Z L h H R H a F
  have hParActual := hPar Y k hy₂ hk hB₀ hs hg hZf
  have hhigh := (patchHigh_power_le (a:=a) L (paperArcs P) (parityBranch paperCutoff Y (zeroAbove H Z) L h H R H)
    (fun j _ => parityBranch_cont paperCutoff hY (zeroAbove H Z) L h H R H j)
    hY hp hsz (subset_refl _) 2 (by decide)).trans hParActual.1
  have hParityLo : (∑ j ∈ paperArcs P, ∫ β in Set.Icc (-arcRadius Y P j.1) (arcRadius Y P j.1),
      ‖((fun β => E5.pt j+β) ⁻¹' highDigit L).indicator (parityBranch paperCutoff Y (zeroBelow H Z) L h H R H j) β‖) ≤ 1/2 :=
    hParActual.2
  have hlowAux := patchHigh_power_le (a:=a) L (paperArcs P) (parityBranch paperCutoff Y (zeroBelow H Z) L h H R H)
    (fun j _ => parityBranch_cont paperCutoff hY (zeroBelow H Z) L h H R H j)
    hY hp hsz (subset_refl _) 1 (by decide)
  simp only [pow_one] at hlowAux
  have hlow := hlowAux.trans hParityLo
  have hrw : Y^(1-7/1000:ℝ)=Y*Y^(-(7/1000:ℝ)) := by
    rw [sub_eq_add_neg,Real.rpow_add hY,Real.rpow_one]
  rw [hrw,← mul_assoc] at hgBound
  exact shellPieces_of_realBranches hY hg ⟨hC₀,hC₁,hC₂,hC₃.le,hC₄⟩
    (trueBranches paperCutoff Y P hY Z L h H R H) (hOff Y k hs a) (hMinor Y k hy₃ hs a)
    (by simpa only [A,concreteMajor,H,Nat.cast_pow,Nat.cast_ofNat,trueBranches] using hu) hhigh hgBound hlow

end E8
