import E5.WeightedMomentBarrierCells

/-! # Geometric sums over the short and long repair scales -/

namespace Erdos10.WeightedBarrier
open Finset Filter
open scoped Classical Topology
noncomputable section

lemma two_pow_sum_range_le (n : ℕ) : (∑ j∈range n,(2:ℝ)^j)≤(2:ℝ)^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,pow_succ]; linarith

lemma short_geom_le (s : Finset ℕ) {h : ℝ} (hh : 0≤h) (hs : ∀ j∈s,(2:ℝ)^j≤h) :
    (∑ j∈s,(2:ℝ)^j)≤2*h := by
  by_cases hn : s.Nonempty
  · let m := s.max' hn
    have hm : m∈s := s.max'_mem hn
    have hsub : s⊆range (m+1) := fun j hj => mem_range.mpr (Nat.lt_succ_of_le (s.le_max' j hj))
    calc
      _ ≤ ∑ j∈range (m+1),(2:ℝ)^j := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ (2:ℝ)^(m+1) := two_pow_sum_range_le _
      _ ≤ _ := by rw [pow_succ,mul_comm]; exact mul_le_mul_of_nonneg_left (hs m hm) (by norm_num)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn,hh]

lemma long_geom_le (s : Finset ℕ) {h : ℝ} (hh : 0<h) (hs : ∀ j∈s,h<(2:ℝ)^j) :
    (∑ j∈s,1/(2:ℝ)^j)≤2/h := by
  by_cases hn : s.Nonempty
  · let m := s.min' hn
    let d := s.image (fun j=>j-m)
    have hm : m∈s := s.min'_mem hn
    have hmj (j : ℕ) (hj : j∈s) : m≤j := s.min'_le j hj
    have hinj : Set.InjOn (fun j : ℕ=>j-m) (↑s:Set ℕ) := by
      intro a ha b hb hab
      have ha' := hmj a ha
      have hb' := hmj b hb
      change a-m=b-m at hab
      omega
    have heq : (∑ j∈s,1/(2:ℝ)^j)=(1/(2:ℝ)^m)*(∑ i∈d,(1/2:ℝ)^i) := by
      rw [mul_sum]
      unfold d
      rw [sum_image hinj]
      apply sum_congr rfl
      intro j hj
      have hJ : m+(j-m)=j := Nat.add_sub_of_le (hmj j hj)
      rw [← hJ,pow_add,div_pow,one_pow]
      have hsub : m+(j-m)-m=j-m := Nat.add_sub_cancel_left _ _
      rw [hsub]
      field_simp
    have hval : (∑ i∈d,(1/2:ℝ)^i)≤2 := by
      have hz : 0 ≤ (1/2:ℝ) := by norm_num
      have ho : (1/2:ℝ)<1 := by norm_num
      have ht := Summable.sum_le_tsum d (fun i _=>pow_nonneg hz i) (summable_geometric_of_lt_one hz ho)
      rw [tsum_geometric_of_lt_one hz ho] at ht
      norm_num at ht
      exact ht
    rw [heq]
    refine (mul_le_mul_of_nonneg_left hval (by positivity)).trans ?_
    calc
      _ = 2/(2:ℝ)^m := by ring
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hh (hs m hm).le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hn,sum_empty]
    positivity

/-- Per-level mass-square bounds sum with a factor `2h` for lengths at most `h`. -/
lemma short_cell_energy_le (S : Finset Cell) (f : Cell→ℝ) {A h : ℝ} (hA : 0≤A) (hh : 0≤h)
    (hf : ∀ J, 0≤f J) (hb : ∀ j : ℕ, (∑ J∈S.filter (fun J => J.level=j),f J)≤A) :
    (∑ J∈S.filter (fun J => (J.len:ℝ)≤h),(J.len:ℝ)*f J)≤2*A*h := by
  let U := S.filter (fun J => (J.len:ℝ)≤h)
  let D := U.image Cell.level
  change (∑ J∈U,(J.len:ℝ)*f J)≤_
  rw [← sum_fiberwise_of_maps_to (g := Cell.level) (t := D) (fun J hJ=>mem_image_of_mem _ hJ)]
  calc
    _ ≤ ∑ j∈D,(2:ℝ)^j*A := by
      apply sum_le_sum
      intro j _
      have he (J : Cell) (hJ : J∈U.filter (fun J=>J.level=j)) : (J.len:ℝ)=(2:ℝ)^j := by
        simp [Cell.len,(mem_filter.mp hJ).2]
      rw [sum_congr rfl (fun J hJ=> congrArg (fun x : ℝ => x*f J) (he J hJ)),← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg
        (fun J hJ => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hJ).1).1,(mem_filter.mp hJ).2⟩)
        (fun J _ _=>hf J)).trans (hb j)
    _ = (∑ j∈D,(2:ℝ)^j)*A := by rw [sum_mul]
    _ ≤ _ := by
      have H := short_geom_le D hh (fun j hj=>by
        obtain ⟨J,hJ,rfl⟩ := mem_image.mp hj
        simpa [Cell.len] using (mem_filter.mp hJ).2)
      have h := mul_le_mul_of_nonneg_right H hA
      nlinarith only [h]

/-- Per-level cell counts sum with a factor `2/h` for lengths greater than `h`. -/
lemma long_cells_len_le (S : Finset Cell) {A h : ℝ} (hA : 0≤A) (hh : 0<h)
    (hb : ∀ j : ℕ, ((S.filter (fun J=>J.level=j)).card:ℝ)*(2:ℝ)^(2*j)≤A) :
    (∑ J∈S.filter (fun J=>h<(J.len:ℝ)),(J.len:ℝ))≤2*A/h := by
  let U := S.filter (fun J=>h<(J.len:ℝ))
  let D := U.image Cell.level
  change (∑ J∈U,(J.len:ℝ))≤_
  rw [← sum_fiberwise_of_maps_to (g := Cell.level) (t := D) (fun J hJ=>mem_image_of_mem _ hJ)]
  calc
    _ ≤ ∑ j∈D,A*(1/(2:ℝ)^j) := by
      apply sum_le_sum
      intro j hj
      let V := U.filter (fun J=>J.level=j)
      have he (J : Cell) (hJ : J∈V) : (J.len:ℝ)=(2:ℝ)^j := by simp [Cell.len,(mem_filter.mp hJ).2]
      rw [sum_congr rfl he,sum_const,nsmul_eq_mul]
      have hsub : V⊆S.filter (fun J=>J.level=j) :=
        fun J hJ=>mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hJ).1).1,(mem_filter.mp hJ).2⟩
      have h : (V.card:ℝ)≤((S.filter (fun J=>J.level=j)).card:ℝ) := by exact_mod_cast card_le_card hsub
      have hp : 0<(2:ℝ)^j := by positivity
      rw [← mul_div_assoc, mul_one, le_div_iff₀ hp]
      rw [mul_assoc,← pow_add,← two_mul]
      exact (mul_le_mul_of_nonneg_right h (by positivity)).trans (hb j)
    _ = A*(∑ j∈D,1/(2:ℝ)^j) := by rw [mul_sum]
    _ ≤ _ := by
      have H := long_geom_le D hh (fun j hj=>by
        obtain ⟨J,hJ,rfl⟩ := mem_image.mp hj
        simpa [Cell.len] using (mem_filter.mp hJ).2)
      have hm := mul_le_mul_of_nonneg_left H hA
      exact hm.trans_eq (by ring)

end
end Erdos10.WeightedBarrier
