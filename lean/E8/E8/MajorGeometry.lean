import E8.MinorArc
import E8.Section6Digits

/-! # Geometry of the major arcs and their uniform remainder budget -/
namespace E8
open Finset Set MeasureTheory Filter

noncomputable def arcRadius (Y P : ℝ) (q : ℕ) : ℝ := 2*P/((q:ℝ)*Y)
noncomputable def rationalArc (Y P : ℝ) (q a : ℕ) : Set ℝ :=
  Set.Icc ((a:ℝ)/q - arcRadius Y P q) ((a:ℝ)/q + arcRadius Y P q)

private lemma not_major_far_numerator (Y P α : ℝ) (a : ℤ) (q : ℕ)
    (hY : 0<Y) (hYP : 8*P≤Y) (hq : 0<q) (hα : α∈Set.Ico 0 1)
    (hβ : |α-(a:ℝ)/q|≤arcRadius Y P q) : 0≤a ∧ a≤(q:ℤ) := by
  have hqR : 0<(q:ℝ) := by exact_mod_cast hq
  have hg : arcRadius Y P q ≤ 1/(4*(q:ℝ)) := by
    unfold arcRadius
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith [mul_le_mul_of_nonneg_right hYP hqR.le]
  have hh := abs_le.mp (hβ.trans hg)
  constructor
  · by_contra! h
    have ha : (a:ℝ) ≤ -1 := by exact_mod_cast (show a≤-1 by omega)
    have hb : (a:ℝ)/q ≤ (-1:ℝ)/q := div_le_div_of_nonneg_right ha hqR.le
    have hc : 0≤α := hα.1
    field_simp [hqR.ne'] at hh hb
    nlinarith [mul_nonneg hc hqR.le]
  · by_contra! h
    have ha : (q:ℝ)+1≤(a:ℝ) := by exact_mod_cast (show (q:ℤ)+1≤a by omega)
    have hb : ((q:ℝ)+1)/q ≤ (a:ℝ)/q := div_le_div_of_nonneg_right ha hqR.le
    have hc : α≤1 := hα.2.le
    field_simp [hqR.ne'] at hh hb
    nlinarith [mul_le_mul_of_nonneg_right hc hqR.le]

/-- All arcs meeting one period have representatives with numerator `0 ≤ a ≤ q`.
The endpoint `a = q = 1` handles the seam. -/
theorem major_period_subset (Y P : ℝ) (hY : 0<Y) (hP : 0≤P) (hYP : 8*P≤Y) :
    {α : ℝ | α∈Set.Ico 0 1 ∧ onMajorArc Y P α} ⊆
      ⋃ q ∈ Finset.Icc 1 ⌊P⌋₊, ⋃ a ∈ range (q+1), rationalArc Y P q a := by
  intro α hα
  obtain ⟨q,a,hq,ha,hβ⟩ := hα.2
  have hq' : (q:ℕ) ∈ Finset.Icc 1 ⌊P⌋₊ := Finset.mem_Icc.mpr
    ⟨by have := q.pos; omega,Nat.le_floor hq⟩
  obtain ⟨hA,hA'⟩ := not_major_far_numerator Y P α a q.val hY hYP q.pos hα.1 hβ
  have hN : (a.toNat:ℤ)=a := Int.toNat_of_nonneg hA
  have hCast : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast hN
  refine mem_iUnion.mpr ⟨q.val, mem_iUnion.mpr ⟨hq',mem_iUnion.mpr ⟨a.toNat, mem_iUnion.mpr ⟨?_,?_⟩⟩⟩⟩
  · exact Finset.mem_range.mpr (by omega)
  · rw [rationalArc,hCast,arcRadius]
    have hb := abs_le.mp hβ
    exact ⟨by linarith [hb.1],by linarith [hb.2]⟩

/-- An explicit uniform arc measure bound; no disjointness assumption is required. -/
theorem major_period_volume (Y P : ℝ) (hY : 0<Y) (hP : 0≤P) (hYP : 8*P≤Y) :
    volume {α : ℝ | α∈Set.Ico 0 1 ∧ onMajorArc Y P α} ≤ ENNReal.ofReal (8*P^2/Y) := by
  let s := Finset.Icc 1 ⌊P⌋₊
  refine (measure_mono (major_period_subset Y P hY hP hYP)).trans
    ((measure_biUnion_finset_le (μ := (volume : Measure ℝ)) s (fun q => ⋃ a ∈ range (q+1), rationalArc Y P q a)).trans ?_)
  have hb (q : ℕ) (hq : q∈s) :
      volume (⋃ a ∈ range (q+1), rationalArc Y P q a) ≤ ENNReal.ofReal (8*P/Y) := by
    have hqN : 1≤q := (Finset.mem_Icc.mp hq).1
    have hqR : (1:ℝ)≤q := by exact_mod_cast hqN
    have hq0 : (0:ℝ)<q := by linarith
    refine (measure_biUnion_finset_le (range (q+1)) _).trans ?_
    have he (a : ℕ) : volume (rationalArc Y P q a) = ENNReal.ofReal (4*P/((q:ℝ)*Y)) := by
      rw [rationalArc,Real.volume_Icc,arcRadius]
      congr 1
      ring
    simp_rw [he]
    have hnn : ∀ a ∈ range (q+1), 0 ≤ (fun _ : ℕ => 4*P/((q:ℝ)*Y)) a := fun _ _ => by positivity
    rw [← ENNReal.ofReal_sum_of_nonneg hnn,sum_const,card_range,nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    push_cast
    have ht : (q:ℝ)+1≤2*q := by linarith
    calc
      _ ≤ 2*(q:ℝ)*(4*P/((q:ℝ)*Y)) := mul_le_mul_of_nonneg_right ht (by positivity)
      _ = _ := by field_simp; ring
  refine (sum_le_sum hb).trans ?_
  have ht : (s.card:ℝ) ≤ P := by
    dsimp [s]
    rw [Nat.card_Icc]
    simpa using Nat.floor_le hP
  have hnn : ∀ q ∈ s, 0 ≤ (fun _ : ℕ => 8*P/Y) q := fun _ _ => by positivity
  rw [← ENNReal.ofReal_sum_of_nonneg hnn,sum_const,nsmul_eq_mul]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ P*(8*P/Y) := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

/-- The remainder exponent is `1-2/125` before logarithms, if the pointwise
expansion gives `Y^(1-79/500+3*(3/50)/2)`. This certifies the final power margin. -/
theorem explicit_remainder_power (Y : ℝ) (hY : 0<Y) :
    (Y^(1-79/500+3*(3/50)/2:ℝ))^2 * (Y^(3/50:ℝ))^2 / Y = Y^(1-2/125:ℝ) := by
  rw [← Real.rpow_mul_natCast hY.le,← Real.rpow_mul_natCast hY.le,← Real.rpow_add hY]
  have hr : Y^(1-2/125:ℝ) = Y^((1-2/125)+1:ℝ) / Y := by
    rw [show Y^((1-2/125)+1:ℝ)/Y = Y^((1-2/125)+1:ℝ)/Y^(1:ℝ) by rw [Real.rpow_one]]
    rw [← Real.rpow_sub hY]
    congr 1
    ring
  rw [hr]
  congr 2
  norm_num

end E8
