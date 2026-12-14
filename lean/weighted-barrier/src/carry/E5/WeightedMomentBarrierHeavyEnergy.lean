import E5.WeightedMomentBarrierLongEnergy

/-! # Heavy-cell energy from the baseline Selberg integral -/

namespace Erdos10.WeightedBarrier
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

lemma mass_window_ge_cell (J : Cell) {x : ℝ} (hx : x∈J.shiftedSpan (J.len:ℝ)) :
    J.mass unitWeights ≤ mass unitWeights x (x+2*(J.len:ℝ)) := by
  have hJ := (J.mem_shiftedSpan _ _).mp hx
  have hlo : (J.lo:ℝ)≤x+(J.len:ℝ) := hJ.1
  have hhi : x+(J.len:ℝ)<(J.hi:ℝ) := hJ.2
  rw [J.hi_eq,Nat.cast_add] at hhi
  have hx' : x<(J.lo:ℝ) := by linarith
  have hy : 0≤x+2*(J.len:ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) J.lo,Nat.cast_nonneg (α := ℝ) J.len]
  rw [J.mass_eq_prime_sum,mass_eq_sum]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hprime⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := mem_Ico.mp hp
    have hl' : (J.lo:ℝ)≤p := by exact_mod_cast hl
    have hu' : (p:ℝ)<J.hi := by exact_mod_cast hu
    rw [J.hi_eq,Nat.cast_add] at hu'
    exact (mem_windowPrimes hy).mpr ⟨hprime,hx'.trans_le hl',by linarith⟩
  · intro p hp _
    simp only [unitWeights,one_mul]
    exact Real.log_natCast_nonneg p

lemma heavy_start_interval_bound (J : Cell) {H : ℝ} (hH : (J.len:ℝ)=H)
    (hheavy : 4*H<J.mass unitWeights) :
    ∀ x∈J.shiftedSpan H, (J.mass unitWeights)^2/4≤(mass unitWeights x (x+2*H)-2*H)^2 := by
  intro x hx
  have h := mass_window_ge_cell J (show x∈J.shiftedSpan (J.len:ℝ) by rw [hH]; exact hx)
  rw [hH] at h
  have hm : 0≤J.mass unitWeights := J.mass_unit_nonneg
  have h' : J.mass unitWeights/2 ≤ mass unitWeights x (x+2*H)-2*H := by linarith
  have hsq := pow_le_pow_left₀ (show 0≤J.mass unitWeights/2 by positivity) h' 2
  nlinarith only [hsq]

lemma window_energy_double_cover {N H : ℝ} (hN : 0<N) (hH : 0≤H) :
    (∫ x in Set.Icc (N/2) (2*N), (mass unitWeights x (x+2*H)-2*H)^2) =
      (∫ x in Set.Icc (N/2) N, (mass unitWeights x (x+2*H)-2*H)^2) +
      (∫ x in Set.Icc N (2*N), (mass unitWeights x (x+2*H)-2*H)^2) := by
  let f (x : ℝ) := (mass unitWeights x (x+2*H)-2*H)^2
  have hf : IntegrableOn f (Set.Icc (N/2) (2*N)) := integrable_mass_error_sq unitWeights (by linarith)
  have ha : N/2≤N := by linarith
  have hb : N≤2*N := by linarith
  have hf₁ : IntervalIntegrable f volume (N/2) N :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hf.mono_set (fun _ h=>⟨h.1.le,h.2.trans hb⟩))
  have hf₂ : IntervalIntegrable f volume N (2*N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hf.mono_set (fun _ h=>⟨ha.trans h.1.le,h.2⟩))
  have hs := intervalIntegral.integral_add_adjacent_intervals hf₁ hf₂
  rw [intervalIntegral.integral_of_le ha,intervalIntegral.integral_of_le hb,
    intervalIntegral.integral_of_le (ha.trans hb),← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at hs
  exact hs.symm

/-- At one scale, the heavy-cell start sets are disjoint even after translation. -/
lemma heavy_energy_le (S : Finset Cell) {N H B : ℝ} (hN : 2≤N) (hH : 1≤H) (hsmall : H≤N/4)
    (hB : 0≤B)
    (hgeom : ∀ J∈S, (J.len:ℝ)=H ∧ N≤J.lo ∧ (J.hi:ℝ)≤2*N ∧ 4*H<J.mass unitWeights)
    (hdis : (↑S : Set Cell).PairwiseDisjoint Cell.span)
    (hS₁ : (∫ x in Set.Icc (N/2) N, (mass unitWeights x (x+2*H)-2*H)^2)≤B*(N/2)*(2*H)*(Real.log (N/2))^2)
    (hS₂ : (∫ x in Set.Icc N (2*N), (mass unitWeights x (x+2*H)-2*H)^2)≤B*N*(2*H)*(Real.log N)^2) :
    (∑ J∈S,(J.mass unitWeights)^2)≤12*B*N*(Real.log N)^2 := by
  let U := Set.Icc (N/2) (2*N)
  let s (J : Cell) := J.shiftedSpan H
  let f (x : ℝ) := (mass unitWeights x (x+2*H)-2*H)^2
  have hf : IntegrableOn f U := integrable_mass_error_sq unitWeights (by linarith)
  have hm (J : Cell) : MeasurableSet (s J) := measurableSet_Ico
  have hs (J : Cell) (hJ : J∈S) : s J⊆U := by
    intro x hx
    have hlo := (hgeom J hJ).2.1
    have hhi := (hgeom J hJ).2.2.1
    change x∈Set.Ico ((J.lo:ℝ)-H) ((J.hi:ℝ)-H) at hx
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hd : (↑S : Set Cell).PairwiseDisjoint s := by
    intro J hJ K hK hne
    change Disjoint (s J) (s K)
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact Set.disjoint_left.mp (hdis hJ hK hne) ((J.mem_shiftedSpan H x).mp hx) ((K.mem_shiftedSpan H x).mp hy)
  have hj (J : Cell) (hJ : J∈S) : H*((J.mass unitWeights)^2/4)≤∫ x in s J,f x := by
    have hval := J.shiftedSpan_volume H
    have hH' := (hgeom J hJ).1
    calc
      _ = (∫ _ in s J,(J.mass unitWeights)^2/4) := by
        rw [setIntegral_const,smul_eq_mul]
        change _ = volume.real (J.shiftedSpan H)*_
        rw [hval,hH']
      _ ≤ _ := setIntegral_mono_on (integrableOn_const (J.shiftedSpan_finite H))
        (hf.mono_set (hs J hJ)) (hm J) (heavy_start_interval_bound J hH' (hgeom J hJ).2.2.2)
  have hU : (⋃ J∈S,s J)⊆U := Set.iUnion₂_subset hs
  have hsum : (∑ J∈S,∫ x in s J,f x)≤∫ x in U,f x := by
    rw [← integral_biUnion_finset S (fun J _=>hm J) hd (fun J hJ=>hf.mono_set (hs J hJ))]
    exact setIntegral_mono_set hf (Eventually.of_forall (fun _=>sq_nonneg _)) (Eventually.of_forall hU)
  have h₁ : (H/4)*(∑ J∈S,(J.mass unitWeights)^2)≤∫ x in U,f x := by
    refine le_trans ?_ hsum
    rw [Finset.mul_sum]
    refine sum_le_sum (fun J hJ => ?_)
    have h := hj J hJ
    nlinarith only [h]
  have hlog : (Real.log (N/2))^2≤(Real.log N)^2 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith)) 2
  have h₂ : (∫ x in U,f x)≤3*B*N*H*(Real.log N)^2 := by
    unfold U f
    rw [window_energy_double_cover (by linarith : 0<N) (by linarith : 0≤H)]
    have h := mul_le_mul_of_nonneg_left hlog (show 0≤B*(N/2)*(2*H) by positivity)
    nlinarith only [h,hS₁,hS₂]
  apply le_of_mul_le_mul_left _ (show 0<H/4 by positivity)
  nlinarith only [h₁,h₂]

end
end Erdos10.WeightedBarrier
