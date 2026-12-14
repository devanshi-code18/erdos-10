import E8.Archimedes
import E8.ExplicitWindow
import E8.ZeroMass
import E8.Section6Digits
import E8.MinorArc
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! # Concrete major-arc kernels and their energy bounds -/
namespace E8
open Finset MeasureTheory
open scoped Nat.Prime

noncomputable def paperBump : ContDiffBump (11/8:ℝ) := ⟨5/8,7/8,by norm_num,by norm_num⟩

/-- A bona fide smooth cutoff for the paper, with no extra existence assumption. -/
noncomputable def paperCutoff : Archimedes.Cutoff where
  w := paperBump
  smooth := paperBump.contDiff
  nonneg := paperBump.nonneg'
  le_one := fun _ => paperBump.le_one
  zero_off := by
    intro x hx
    by_contra h
    have hh : x ∈ Function.support (⇑paperBump) := h
    rw [paperBump.support_eq,Metric.mem_ball,Real.dist_eq,abs_lt] at hh
    change -(7/8:ℝ) < x-11/8 ∧ x-11/8 < 7/8 at hh
    exact hx ⟨by linarith [hh.1],by linarith [hh.2]⟩

lemma paperCutoff_plateau (x : ℝ) (h₁ : 3/4≤x) (h₂ : x≤2) : paperCutoff.w x = 1 := by
  apply paperBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall,Real.dist_eq,abs_le]
  change -(5/8:ℝ) ≤ x-11/8 ∧ x-11/8 ≤ 5/8
  constructor <;> linarith

lemma archWindowI_eq (w : Archimedes.Cutoff) (Y : ℝ) : archWindowI w.w Y = Archimedes.I w Y := by
  funext β
  simp [archWindowI,archWindowKernel,Archimedes.I,Archimedes.plusFourier,Archimedes.mainInput,circleExp_eq]

lemma archWindowF_eq (w : Archimedes.Cutoff) (Y : ℝ) (ρ : ℂ) :
    (fun β => archWindowF w.w Y β ρ) = Archimedes.Fρ w Y ρ := by
  funext β
  simp [archWindowF,archWindowKernel,Archimedes.Fρ,Archimedes.plusFourier,Archimedes.zeroInput,
    Archimedes.mainInput,circleExp_eq,mul_right_comm]

/-- Instantiate the major-arc record with the proved high-grid theorem. -/
noncomputable def concreteMajor (Y P : ℝ) (H L : ℕ) (hY : 0<Y) (hP : 8*P≤Y)
    (hH : 0<H) (hL : 1400≤L) (hgrid : ∀ q : ℕ, 0<q → (q:ℝ)≤P → q≤2^(L/2)) :
    ConductorEnergy.Major where
  Y := Y
  P := P
  τ := binaryEntropy (4/175)
  C := 4
  H := H
  L := L
  Y_pos := hY
  P_small := hP
  tau_le := binaryEntropy_short_lt.le
  C_ge := by norm_num
  H_pos := hH
  grid_fraction := by
    intro q hq hqP β _ hd
    let d := LowBlock.oddPart q
    let v := q.factorization 2
    have hq' : 0<q := by omega
    have he : q=d*2^v := by
      simpa only [d,v,mul_comm] using (Nat.ordProj_mul_ordCompl_eq_self q 2).symm
    have hod : Odd d := by
      obtain h | h := Nat.even_or_odd d
      · exact (Nat.not_dvd_ordCompl (by decide : (2:ℕ).Prime) hq'.ne' (even_iff_two_dvd.mp h)).elim
      · exact h
    have hh := highGrid_log β L q d v hL hq' he hd hod (hgrid q hq' hqP)
    rw [show -(1-binaryEntropy (4/175)) = -1+binaryEntropy (4/175) by ring]
    convert hh using 1
    congr 1

/-- The principal terms on the actual non-parity arc family. -/
theorem concrete_principal_energy (A : ConductorEnergy.Major) (w : Archimedes.Cutoff) :
    A.energy (ConductorEnergy.packet A.H (fun q _ => ConductorEnergy.principalCoeff q)
      (archWindowI w.w A.Y)) ≤
    A.scale * (∑' q, LowBlock.principalWeight A.s q) * ((5/2)*A.Y) := by
  rw [archWindowI_eq]
  exact ConductorEnergy.principal_energy_le A (Archimedes.I_kernelL2 w A.Y_pos)

/-- The retained-family bound uses the exact I4 zero sum and actual `F_ρ`.
Only the arithmetic support/norm interface for each induced Gauss coefficient
remains an explicit local assumption here. -/
theorem concrete_zero_energy (A : ConductorEnergy.Major) (w : Archimedes.Cutoff)
    (g : DirichletZeroOccurrence → ℕ → ℕ → ℂ) :
    ∃ B : ℝ, 0≤B ∧ ∀ {S : Finset DirichletZeroOccurrence} {D : ℝ},
      (∑ z ∈ S, A.Y^(occurrenceRealPart z-1)) ≤ D →
      (∀ z ∈ S, 0 ≤ occurrenceRealPart z ∧ occurrenceRealPart z ≤ 1 ∧
        ConductorEnergy.GaussBound z.1.val (g z)) →
      A.energy (fun q a β => ∑ z ∈ S, ConductorEnergy.packet A.H (g z)
        (fun x => archWindowF w.w A.Y x z.2.2.1) q a β) ≤ A.scale*B*10*A.Y*D^2 := by
  obtain ⟨B,hB,h⟩ := ConductorEnergy.zero_family_density_energy_le A
  refine ⟨B,hB,?_⟩
  intro S D hD hloc
  apply h S occurrenceRealPart 10 D (by norm_num) hD (fun z => z.1.val) g
  intro z hz
  obtain ⟨h0,h1,hg⟩ := hloc z hz
  refine ⟨z.1.pos,hg,?_⟩
  rw [archWindowF_eq]
  exact Archimedes.Fρ_kernelL2 w A.Y_pos z.2.2.1 h0 h1

end E8
