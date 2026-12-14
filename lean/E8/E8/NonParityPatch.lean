import E8.RealPieces
import E8.Gauss
import E8.MajorConcrete

/-! # Uniform energy for the actual retained terms on non-parity arcs -/
namespace E8
open Finset Set MeasureTheory Filter ConductorEnergy LowBlock

noncomputable def retainedCoeff (z : DirichletZeroOccurrence) : ℕ → ℕ → ℂ :=
  Gauss.zeroCoeff z.2.1

noncomputable def retainedKernel (w : Archimedes.Cutoff) (Y : ℝ) (q a : ℕ)
    (Z : Finset DirichletZeroOccurrence) (β : ℝ) : ℂ :=
  ∑ z ∈ Z, retainedCoeff z q a * archWindowF w.w Y β z.2.2.1

lemma archWindowI_cont (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) : Continuous (archWindowI w.w Y) := by
  rw [archWindowI_eq]
  exact (Archimedes.plusFourier_plancherel (Archimedes.mainInput_compactSupport w hY)
    (Archimedes.mainInput_smooth w Y)).1

lemma archWindowF_cont (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (ρ : ℂ) :
    Continuous (fun β => archWindowF w.w Y β ρ) := by
  rw [archWindowF_eq]
  exact (Archimedes.plusFourier_plancherel (Archimedes.zeroInput_compactSupport w hY ρ)
    (Archimedes.zeroInput_smooth w hY ρ)).1

lemma continuous_retainedKernel (w : Archimedes.Cutoff) {Y : ℝ} (hY : 0<Y) (q a : ℕ)
    (Z : Finset DirichletZeroOccurrence) : Continuous (retainedKernel w Y q a Z) :=
  continuous_finsetSum _ (fun z _ => continuous_const.mul (archWindowF_cont w hY z.2.2.1))

noncomputable abbrev entropyExponent : ℝ := (1-binaryEntropy (4/175))/2

lemma entropyExponent_ge : 3/8 ≤ entropyExponent := by
  unfold entropyExponent
  linarith [binaryEntropy_short_lt]

/-- The constant is independent of the shell, block sizes, and zero family. -/
theorem retainedEnergy_uniform : ∃ B : ℝ, 0≤B ∧
    ∀ (A : Major) (hA : A.s=entropyExponent) (w : Archimedes.Cutoff)
      (Z : Finset DirichletZeroOccurrence) (T D : ℝ),
      (↑Z : Set DirichletZeroOccurrence) ⊆ retainedZeroOccurrences A.P T →
      (∑ z ∈ Z, A.Y^(occurrenceRealPart z-1)) ≤ D →
      A.energy (fun q a β => Q₀ A.H ((a:ℝ)/q+β) * retainedKernel w A.Y q a Z β) ≤
        A.scale * B * 10 * A.Y * D^2 := by
  obtain ⟨B,hB,hBsum⟩ := LowBlock.zero_conductor_sum_le_uniform entropyExponent_ge
  refine ⟨B,hB,?_⟩
  intro A hA w Z T D hZ hD
  have hs := zero_energy_le_of_arithmetic A B (by simpa [hA] using hBsum)
  have hb := zero_family_density_energy_of_single A B hB hs Z occurrenceRealPart 10 D (by norm_num) hD
    (fun z => (z.1:ℕ)) retainedCoeff (fun z β => archWindowF w.w A.Y β z.2.2.1)
  have hh (z : DirichletZeroOccurrence) (hz : z ∈ Z) :
      0 < (z.1:ℕ) ∧ GaussBound (z.1:ℕ) (retainedCoeff z) ∧
      KernelL2 (fun β => archWindowF w.w A.Y β z.2.2.1) (10*A.Y^(2*occurrenceRealPart z-1)) := by
    have hz' := hZ hz
    obtain ⟨_,hprim,hzero,_,_,_⟩ := hz'
    letI : NeZero (z.1:ℕ) := ⟨z.1.pos.ne'⟩
    refine ⟨z.1.pos,Gauss.zeroCoeff_gaussBound _ hprim,?_⟩
    rw [archWindowF_eq]
    exact Archimedes.Fρ_kernelL2 w A.Y_pos z.2.2.1 hzero.1.le hzero.2.1.le
  refine (le_of_eq ?_).trans (hb hh)
  congr 1
  funext q a β
  rw [retainedKernel,mul_sum]
  apply sum_congr rfl
  intro z _
  unfold packet
  ring

noncomputable def nonParityArcs (P : ℝ) : Finset ArcIndex := (paperArcs P).filter (fun j => 2<j.1)

lemma nonParityArcs_sigma (A : Major) :
    nonParityArcs A.P = A.denoms.sigma Major.reduced := by
  ext j
  rw [nonParityArcs,Finset.mem_filter,arcIndex_mem,Finset.mem_sigma]
  simp only [Major.denoms,Major.reduced,Finset.mem_Icc,Finset.mem_filter,Finset.mem_range]
  omega

/-- Translate the energy of each local branch and contract by the remaining weights. -/
theorem nonParity_patch_single (A : Major) {p : ℝ} (hp : 0<A.P) (hsize : 4*A.P^2<A.Y)
    (F : ℕ→ℕ→ℝ→ℂ) (hF : ∀ q a, Continuous (F q a))
    (M : ℝ→ℂ) (hM : Continuous M) (hM1 : ∀ x, ‖M x‖≤1) :
    let B (j : ArcIndex) (β : ℝ) := (A.gate j.1 j.2).indicator
      (fun β => F j.1 j.2 β * M (E5.pt j+β)) β
    (∫ x in Set.Ioc p (p+1), ‖arcPatch A.Y A.P (nonParityArcs A.P) B x‖^2) ≤ A.energy F := by
  intro B
  have hsubset : nonParityArcs A.P ⊆ paperArcs A.P := filter_subset _ _
  refine (arcPatch_integral_pow_le B A.Y_pos hp hsize hsubset 2 (by decide) ?_).trans ?_
  · intro j hj
    have hc : Continuous (fun x : ℝ => F j.1 j.2 (x-E5.pt j) * M (E5.pt j+(x-E5.pt j))) :=
      ((hF _ _).comp (continuous_id.sub continuous_const)).mul (hM.comp (continuous_const.add
        (continuous_id.sub continuous_const)))
    have hg : MeasurableSet ((fun x : ℝ => x-E5.pt j) ⁻¹' A.gate j.1 j.2) :=
      (A.measurableSet_gate _ _).preimage (continuous_id.sub continuous_const).measurable
    have hb : IntegrableOn (fun x => ‖F j.1 j.2 (x-E5.pt j) * M (E5.pt j+(x-E5.pt j))‖^2)
      (rationalArc A.Y A.P j.1 j.2) :=
      (hc.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    change IntegrableOn (fun x => ‖B j (x-E5.pt j)‖^2) _
    have he (x : ℝ) : ‖B j (x-E5.pt j)‖^2 =
        (((fun x : ℝ => x-E5.pt j) ⁻¹' A.gate j.1 j.2).indicator
          (fun x => ‖F j.1 j.2 (x-E5.pt j) * M (E5.pt j+(x-E5.pt j))‖^2) x) := by
      by_cases h : x-E5.pt j∈A.gate j.1 j.2 <;> simp [B,Set.indicator_apply,h]
    simp_rw [he]
    exact hb.indicator hg
  · rw [nonParityArcs_sigma,Finset.sum_sigma]
    unfold Major.energy Major.slice
    apply sum_le_sum
    intro q hq
    rw [integral_finsetSum]
    · apply sum_le_sum
      intro a ha
      apply integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _))
      · exact ((hF q a).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.indicator (A.measurableSet_gate q a)
      · filter_upwards [] with β
        by_cases hg : β∈A.gate q a
        · simp only [B,indicator_of_mem hg,norm_mul,mul_pow]
          exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hM1 _) (n:=2))
        · simp [B,indicator_of_notMem hg]
    · intro a ha
      exact ((hF q a).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc |>.indicator (A.measurableSet_gate q a)

end E8
