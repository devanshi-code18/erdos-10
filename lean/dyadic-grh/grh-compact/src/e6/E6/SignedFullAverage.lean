import E6.SignedWitnessSeed
import E6.SignedSingularAverage

/-! # The full-length Romanoff average, in the original unconditional notation -/

namespace Erdos10.Explicit.Signed
open Filter Finset MeasureTheory Erdos10.Uncond Erdos10.Variance
open scoped Topology Classical
noncomputable section

lemma twinC2_eq_signed : twinC2=twinConstant := by
  unfold twinC2 twinConstant
  refine (_root_.tprod_subtype {n : ℕ | n.Prime ∧ 2<n} (fun n : ℕ => 1-1/((n:ℝ)-1)^2)).trans ?_
  apply tprod_congr
  intro n
  simp only [Set.mulIndicator_apply,Set.mem_setOf_eq]

lemma natAbs_hh_eq_gap (i j : ℕ) : (hh i j).natAbs=gap i j := by
  have h : hh i j=((jump i:ℕ):ℤ)-((jump j:ℕ):ℤ) := by unfold hh jump; push_cast; rfl
  rw [h]
  rcases le_total (jump i) (jump j) with hh|hh
  · rw [Int.natAbs_natCast_sub_natCast_of_le hh]
    simp [gap,Nat.sub_eq_zero_of_le hh]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge hh]
    simp [gap,Nat.sub_eq_zero_of_le hh]

lemma sing_hh_eq_signed {i j : ℕ} (hne : i≠j) : sing (hh i j)=singularSeries (gap i j) := by
  have he : Even (hh i j) := by
    refine ⟨(2:ℤ)^i-2^j,?_⟩
    unfold hh
    rw [pow_succ,pow_succ]
    ring
  rw [sing,if_pos ⟨he, hh_ne i j hne⟩,twinC2_eq_signed,natAbs_hh_eq_gap]
  rfl

lemma singSum_full (X : ℝ) : singSum X=
    ∑ i∈range (LL X),∑ j∈(range (LL X)).erase i,singularSeries (gap i j) := by
  let L := LL X
  have hrow (i : Fin L) : (∑ j∈univ.erase i,sing (hh i j)) =
      ∑ j∈(range L).erase (i:ℕ),singularSeries (gap (i:ℕ) j) := by
    refine Finset.sum_bij (s := (univ : Finset (Fin L)).erase i) (t := (range L).erase (i:ℕ))
      (fun j _ => (j:ℕ)) ?_ ?_ ?_ ?_
    · intro j hj
      refine mem_erase.2 ⟨?_,mem_range.2 j.isLt⟩
      intro he
      exact (ne_of_mem_erase hj) (Fin.ext he)
    · intro x _ y _ he
      exact Fin.ext he
    · intro j hj
      obtain ⟨hne,hj⟩ := mem_erase.mp hj
      let f : Fin L := ⟨j,mem_range.mp hj⟩
      exact ⟨f,mem_erase.2 ⟨(fun e=>hne (congrArg Fin.val e)),mem_univ _⟩,rfl⟩
    · intro j hj
      exact sing_hh_eq_signed (fun he=>ne_of_mem_erase hj (Fin.ext he.symm))
  change (∑ i : Fin L,∑ j∈univ.erase i,sing (hh i j)) = _
  rw [sum_congr rfl (fun i _=>hrow i)]
  exact Fin.sum_univ_eq_sum_range (fun i => ∑ j∈(range L).erase i,singularSeries (gap i j)) L

lemma full_singular_average : Erdos10.Uncond.SingularAverageInput (2*(1+DeltaK 1)) := by
  intro ε he
  have ht := tendsto_singularAverage.comp tendsto_LL_witness
  rw [singularAverageConstant_eq_deltaOne] at ht
  have h := (tendsto_order.1 ht).2 (2*(1+DeltaK 1)+ε) (by linarith)
  filter_upwards [h,full_length_pos] with X h hL
  have hn : 0<(LL X:ℝ)^2 := pow_pos (by exact_mod_cast hL) _
  change singularAverage (LL X)<_ at h
  unfold singularAverage at h
  rw [← singSum_full X] at h
  exact ((div_lt_iff₀ hn).mp h).le

end
end Erdos10.Explicit.Signed
