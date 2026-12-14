module
public import E1.PrimeConvention
@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped Classical
noncomputable section
namespace Erdos10.E1

/-- `piCov` equals the increasing limit along the paper's prime cutoffs,
not just a supremum over a larger family of finite heads. -/
theorem piCov_tendsto_cutoff (k : ℕ) :
    Tendsto (fun z : ℕ => residueMeasure.real {r | profiniteDensity k z r=0}) atTop (𝓝 (piCov k)) := by
  let S : Set ℝ := {a | ∃ (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q),
    a = @finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩}
  have hS : S.Nonempty := ⟨_,∅,by simp,rfl⟩
  have hB : BddAbove S := by
    use 1
    rintro x ⟨Q,hQ,rfl⟩
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
    have h := measureReal_mono (μ:=residueMeasure) (Set.subset_univ (coveringCylinder k Q hQ))
    rw [covering_cylinder_measure,measureReal_def,measure_univ,ENNReal.toReal_one] at h
    exact h
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hEx : ∃ a∈S,piCov k-ε<a := by
    by_contra! h
    have hh := csSup_le hS h
    change piCov k≤piCov k-ε at hh
    linarith only [hh,hε]
  obtain ⟨a,⟨Q,hQ,rfl⟩,hA⟩ := hEx
  let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
  filter_upwards [eventually_ge_atTop (Q.sup id)] with z hz
  let U := oddPrimesLE z
  let hU := oddPrimesLE_spec z
  let _ : Fact (∀ u∈U,u.Prime) := ⟨fun u hu => (hU u hu).1⟩
  have hSub : Q⊆U := by
    intro q hq
    exact Finset.mem_erase.mpr ⟨(hQ q hq).2.ne',Nat.mem_primesLE.mpr
      ⟨(Finset.le_sup (f := id) hq).trans hz,(hQ q hq).1⟩⟩
  have hLo := measureReal_mono (μ:=residueMeasure) (covering_cylinder_mono k hSub hQ hU)
  rw [covering_cylinder_measure,covering_cylinder_measure] at hLo
  have hHi : finiteCoverProbability k U≤piCov k := le_csSup hB ⟨U,hU,rfl⟩
  rw [Real.dist_eq,abs_lt]
  change -ε < residueMeasure.real (coveringCylinder k U hU)-piCov k ∧
    residueMeasure.real (coveringCylinder k U hU)-piCov k < ε
  rw [covering_cylinder_measure]
  constructor <;> linarith only [hLo,hHi,hA,hε]

end Erdos10.E1
