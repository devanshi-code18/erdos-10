import E6.SignedModelRamanujan
import E6.SignedTupleSingularAverage
import E6.SignedPNT
import E6.SignedCutoffWeights
import E6.Delta10.FarBound

/-! # The arithmetic limit of the frozen major-arc model -/

namespace Erdos10.Explicit.Signed
open Filter Finset Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical
noncomputable section

/-- Only the nonzero even-shift singular-series approximation is needed. -/
def UniformRamanujanTail (Y : ℝ→ℝ) : Prop :=
  ∀ ε>0, ∀ᶠ X : ℝ in atTop, ∀ h : ℕ, 0<h → (h:ℝ)≤X → Even h →
    |modelRamanujanKernel ⌊Y X⌋₊ (h:ℤ)-singularSeries h|≤ε

lemma sa_eq_double {K L : ℕ} (a : Fin K→Fin L) : sa a=2*(∑ i,2^(a i:ℕ)) := by
  unfold sa
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by rw [pow_succ,mul_comm])

lemma shiftCollision_DK (L K : ℕ) : shiftCollisionCount L K=Erdos10.Delta10.DK K L := by
  unfold shiftCollisionCount Erdos10.Delta10.DK
  rw [card_eq_sum_ones,sum_filter,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  simp only [sa_eq_double,Nat.mul_right_inj (by decide : 2≠0)]

lemma normalized_diag_bound (Y : ℝ→ℝ) (j : ℕ) (hj : 2≤j)
    (hY : ∀ᶠ X : ℝ in atTop, diagonalWeight (Y X)≤Real.log X) :
    Tendsto (fun X : ℝ => ((shiftCollisionCount (bitLength X) j:ℕ):ℝ)*diagonalWeight (Y X)/
      (bitLength X:ℝ)^(2*j)) atTop (nhds 0) := by
  let C : ℝ := Erdos10.Delta10.cmax j
  have hc : 0≤C := Nat.cast_nonneg _
  have hl : ∀ᶠ X : ℝ in atTop, 0<bitLength X := eventually_bitLength_pos
  have hlog := (tendsto_order.1 log_div_bitLength).2 (1:ℝ) (by linarith [Real.log_two_lt_d9])
  have hv : Tendsto (fun X : ℝ => C/(bitLength X:ℝ)) atTop (nhds 0) := by
    have hl' : Tendsto (fun X : ℝ => (bitLength X:ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp tendsto_bitLength_atTop
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp hl')
  refine squeeze_zero' (Eventually.of_forall (fun _ => by unfold diagonalWeight; positivity)) ?_ hv
  filter_upwards [hY,hl,hlog] with X hY hL hlog
  let L := bitLength X
  have hLr : (0:ℝ)<L := by exact_mod_cast hL
  have hr : (1:ℝ)≤L := by exact_mod_cast hL
  have hY' : diagonalWeight (Y X)≤(L:ℝ) := hY.trans (le_of_lt (by
    obtain h := (div_lt_iff₀ hLr).mp hlog
    simpa using h))
  have hD : (shiftCollisionCount L j:ℝ)≤C*(L:ℝ)^j := by
    rw [shiftCollision_DK]
    dsimp [C]
    exact_mod_cast Erdos10.Delta10.DK_le j L
  have hY0 : 0≤diagonalWeight (Y X) := by unfold diagonalWeight; positivity
  have hp : (L:ℝ)^(j+2)≤(L:ℝ)^(2*j) := pow_le_pow_right₀ hr (by omega)
  apply (div_le_iff₀ (pow_pos hLr _)).2
  calc
    _ ≤ C*(L:ℝ)^j*(L:ℝ) := mul_le_mul hD hY' hY0 (by positivity)
    _ = (C/(L:ℝ))*(L:ℝ)^(j+2) := by rw [pow_add]; field_simp [hLr.ne'] <;> ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)

lemma tupleGap_le_X {K : ℕ} : ∀ᶠ X : ℝ in atTop, ∀ a b : Fin K→Fin (bitLength X),
    (tupleGap a b:ℝ)≤X := by
  let c : ℝ := 1/(1+K:ℝ)
  have hc : 0<c := by dsimp [c]; positivity
  filter_upwards [eventually_shift_small c hc,eventually_ge_atTop (0:ℝ)] with X hsmall hX
  intro a b
  have ha := sa_le a
  have hb := sa_le b
  have hh : tupleGap a b≤K*2^bitLength X := by unfold tupleGap; omega
  have h' : (K:ℝ)*(c*X)≤X := by
    dsimp [c]
    calc
      _ ≤ (1+K:ℝ)*(1/(1+K:ℝ)*X) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by field_simp [show (1+K:ℝ)≠0 by positivity]
  exact (show (tupleGap a b:ℝ)≤(K:ℝ)*((2^bitLength X:ℕ):ℝ) by exact_mod_cast hh).trans
    ((mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg _)).trans h')

lemma tupleGap_even {K L : ℕ} (a b : Fin K→Fin L) : Even (tupleGap a b) := by
  unfold tupleGap
  have ha := even_iff_two_dvd.mp (sa_even a)
  have hb := even_iff_two_dvd.mp (sa_even b)
  exact even_iff_two_dvd.mpr (dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha))

lemma modelRamanujanKernel_natAbs (Q : ℕ) (h : ℤ) :
    modelRamanujanKernel Q h=modelRamanujanKernel Q (h.natAbs:ℤ) := by
  unfold modelRamanujanKernel
  exact sum_congr rfl fun q _ => by simp only [Int.natAbs_natCast]

lemma offdiag_error (Y : ℝ→ℝ) (hY : UniformRamanujanTail Y) (K : ℕ) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      |discreteOffdiag ⌊Y X⌋₊ (bitLength X) K/(bitLength X:ℝ)^(2*K)-
        tupleSingularAverage K (bitLength X)|≤ε := by
  intro ε hε
  filter_upwards [hY ε hε,eventually_bitLength_pos,tupleGap_le_X (K := K)] with X hY hL hbound
  let L := bitLength X
  let Q := ⌊Y X⌋₊
  have hℓ : (0:ℝ)<L := by exact_mod_cast hL
  let f (a b : Fin K→Fin L) : ℝ := if sa a=sa b then 0 else modelRamanujanKernel Q ((sa a:ℤ)-sa b)
  let g (a b : Fin K→Fin L) : ℝ := if sa a=sa b then 0 else singularSeries (tupleGap a b)
  have hc (a b) : |f a b-g a b|≤ε := by
    classical
    by_cases he : sa a=sa b
    · simp [f,g,he,hε.le]
    · simp only [f,g,if_neg he]
      rw [modelRamanujanKernel_natAbs,← tupleGap_eq_natAbs]
      exact hY _ (by unfold tupleGap; omega) (hbound a b) (tupleGap_even a b)
  change |(∑ a,∑ b,f a b)/(L:ℝ)^(2*K)-(∑ a,∑ b,g a b)/(L:ℝ)^(2*K)|≤ε
  rw [← sub_div,← sum_sub_distrib,abs_div,abs_of_pos (pow_pos hℓ _)]
  apply (div_le_iff₀ (pow_pos hℓ _)).2
  calc
    _ ≤ ∑ a : Fin K→Fin L, |∑ b,(f a b-g a b)| := by
      simp_rw [← sum_sub_distrib]
      exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ a,∑ b,|f a b-g a b| := sum_le_sum (fun _ _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _ : Fin K→Fin L,∑ _ : Fin K→Fin L, ε := sum_le_sum (fun a _ => sum_le_sum fun b _ => hc a b)
    _ = _ := by simp [Fintype.card_fun,nsmul_eq_mul,Finset.card_univ,← pow_add]; ring

lemma tendsto_frozen_offdiag (Y : ℝ→ℝ) (hY : UniformRamanujanTail Y) (K : ℕ) (hK : 1≤K) :
    Tendsto (fun X : ℝ => discreteOffdiag ⌊Y X⌋₊ (bitLength X) K/(bitLength X:ℝ)^(2*K))
      atTop (nhds (2*(1+DeltaK K))) := by
  have hsmall : Tendsto (fun X : ℝ => discreteOffdiag ⌊Y X⌋₊ (bitLength X) K/(bitLength X:ℝ)^(2*K)-
        tupleSingularAverage K (bitLength X)) atTop (nhds 0) := by
    apply Metric.tendsto_nhds.2
    intro ε hε
    filter_upwards [offdiag_error Y hY K (ε/2) (by positivity)] with X h
    rw [Real.dist_eq,sub_zero]
    linarith only [h,hε]
  have h := hsmall.add (tendsto_tupleSingularAverage_bitLength K hK)
  simpa only [sub_add_cancel,zero_add] using h

lemma tendsto_frozen_outer (h : UniformRamanujanTail cutoff) (K : ℕ) (hK : 2≤K) :
    Tendsto (fun X : ℝ => discreteMoment ⌊cutoff X⌋₊ (bitLength X) K) atTop (nhds (2*(1+DeltaK K))) := by
  have hd := normalized_diag_bound cutoff K hK diagonalWeight_outer_le
  have h' := hd.add (tendsto_frozen_offdiag cutoff h K (by omega))
  simp only [zero_add] at h'
  apply h'.congr
  intro X
  rw [discreteMoment_eq_diag_add_offdiag,add_div]
  rfl

lemma tendsto_frozen_inner_one (h : UniformRamanujanTail innerCutoff) :
    Tendsto (fun X : ℝ => discreteMoment ⌊innerCutoff X⌋₊ (bitLength X) 1) atTop
      (nhds (2*(1+DeltaK 1)+Real.log 2/3)) := by
  have h' := (tendsto_frozen_offdiag innerCutoff h 1 (by norm_num)).add diagonalWeight_inner_length
  apply h'.congr
  intro X
  rw [discreteMoment_one_eq,add_comm]
  rfl

end
end Erdos10.Explicit.Signed
