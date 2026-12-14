import E5.Arcs
import E8.MajorGeometry

/-! # A seam-free period and the disjoint rational arcs -/
namespace E8
open Finset Set MeasureTheory

noncomputable def arcBase (Y P : ℝ) : ℝ := -(4*P/Y)

abbrev ArcIndex := Σ _ : ℕ, ℕ

noncomputable def paperArcs (P : ℝ) : Finset ArcIndex := E5.Pairs ⌊P⌋₊

lemma arcIndex_mem {P : ℝ} {j : ArcIndex} : j ∈ paperArcs P ↔
    (1 ≤ j.1 ∧ j.1 ≤ ⌊P⌋₊) ∧ j.2 < j.1 ∧ j.2.Coprime j.1 := by
  simp [paperArcs,E5.Pairs]

lemma arcIndex_bounds {P : ℝ} (hP : 0<P) {j : ArcIndex} (hj : j ∈ paperArcs P) :
    0 < (j.1:ℝ) ∧ (j.1:ℝ)≤P := by
  obtain ⟨⟨h₁,h₂⟩,-,-⟩ := arcIndex_mem.mp hj
  have h₃ : (j.1:ℝ) ≤ ⌊P⌋₊ := by exact_mod_cast h₂
  exact ⟨by exact_mod_cast h₁, h₃.trans (Nat.floor_le hP.le)⟩

lemma radius_times_denoms {Y P : ℝ} (hY : 0<Y) (hP : 0<P) {q r : ℕ}
    (hq : 0<(q:ℝ)) (hr : 0<(r:ℝ)) (hqP : (q:ℝ)≤P) (hrP : (r:ℝ)≤P) :
    (arcRadius Y P q+arcRadius Y P r)*q*r ≤ 4*P^2/Y := by
  calc
    _ = (2*P*((q:ℝ)+r))/Y := by unfold arcRadius; field_simp; ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ hY.le
      nlinarith [mul_le_mul_of_nonneg_left (add_le_add hqP hrP) hP.le]

/-- The centers have separation at least `1/(qr)`, and the two widths are smaller. -/
theorem paperArcs_disjoint {Y P : ℝ} (hY : 0<Y) (hP : 0<P) (hsize : 4*P^2<Y)
    {i j : ArcIndex} (hi : i∈paperArcs P) (hj : j∈paperArcs P) (hne : i≠j) :
    Disjoint (rationalArc Y P i.1 i.2) (rationalArc Y P j.1 j.2) := by
  obtain ⟨hq,hqP⟩ := arcIndex_bounds hP hi
  obtain ⟨hr,hrP⟩ := arcIndex_bounds hP hj
  have hpt : (i.2:ℝ)/i.1 ≠ (j.2:ℝ)/j.1 := fun h => hne (E5.pt_injOn _ hi hj h)
  have hcross : (i.2:ℤ)*(j.1:ℤ)-(j.2:ℤ)*(i.1:ℤ) ≠ 0 := by
    intro he
    apply hpt
    have he' : (i.2:ℝ)*(j.1:ℝ)-(j.2:ℝ)*(i.1:ℝ)=0 := by exact_mod_cast he
    apply (div_eq_div_iff hq.ne' hr.ne').2
    linarith
  have habs : (1:ℝ) ≤ |(i.2:ℝ)*(j.1:ℝ)-(j.2:ℝ)*(i.1:ℝ)| := by
    let z : ℤ := (i.2:ℤ)*(j.1:ℤ)-(j.2:ℤ)*(i.1:ℤ)
    have hz : (1:ℤ)≤|z| := Int.one_le_abs hcross
    have he : (z:ℝ) = (i.2:ℝ)*(j.1:ℝ)-(j.2:ℝ)*(i.1:ℝ) := by simp [z]
    rw [← he]
    exact_mod_cast hz
  refine Set.disjoint_left.mpr ?_
  intro x hx hy
  have hx' : |x-(i.2:ℝ)/i.1|≤arcRadius Y P i.1 := by
    apply abs_le.mpr
    exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hy' : |x-(j.2:ℝ)/j.1|≤arcRadius Y P j.1 := by
    apply abs_le.mpr
    exact ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have hab : |(i.2:ℝ)/i.1-(j.2:ℝ)/j.1| ≤ arcRadius Y P i.1+arcRadius Y P j.1 := by
    have he : (i.2:ℝ)/i.1-(j.2:ℝ)/j.1 = -(x-(i.2:ℝ)/i.1)+(x-(j.2:ℝ)/j.1) := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by rw [abs_neg]; exact add_le_add hx' hy')
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hq.le) hr.le
  have hrew : |(i.2:ℝ)/i.1-(j.2:ℝ)/j.1| * i.1 * j.1 =
      |(i.2:ℝ)*(j.1:ℝ)-(j.2:ℝ)*(i.1:ℝ)| := by
    calc
      _ = |((i.2:ℝ)/i.1-(j.2:ℝ)/j.1) * i.1 * j.1| := by
        rw [abs_mul,abs_mul,abs_of_pos hq,abs_of_pos hr]
      _ = _ := by
        congr 1
        field_simp
  rw [hrew] at hh
  linarith [habs.trans hh, radius_times_denoms hY hP hq hr hqP hrP,
    (div_lt_one hY).2 hsize]

/-- Every normalized major-arc center is used exactly once in the chosen period. -/
theorem paperArcs_cover {Y P x : ℝ} (hY : 0<Y) (hP : 0<P) (hsize : 8*P^2 < Y)
    (hx : x ∈ Set.Ioc (arcBase Y P) (arcBase Y P+1)) :
    onMajorArc Y P x ↔ ∃ j ∈ paperArcs P, x∈rationalArc Y P j.1 j.2 := by
  constructor
  · rintro ⟨q,a,hq,ha,hβ⟩
    have hq0 : (0:ℝ)<q.val := by exact_mod_cast q.pos
    have hx₁ : -(4*P/Y) < x := hx.1
    have hx₂ : x ≤ -(4*P/Y)+1 := hx.2
    have hh := abs_le.mp hβ
    have hb : arcRadius Y P q.val ≤ 2*P/Y := by
      unfold arcRadius
      have hq₁ : (1:ℝ)≤q.val := by exact_mod_cast q.pos
      have hY₂ : Y ≤ (q.val:ℝ)*Y := by nlinarith [mul_le_mul_of_nonneg_right hq₁ hY.le]
      exact div_le_div_of_nonneg_left (by positivity) hY hY₂
    have hc : 6*P/Y < 1/(q.val:ℝ) := by
      apply (div_lt_div_iff₀ hY hq0).2
      nlinarith [mul_le_mul_of_nonneg_left hq (show 0≤6*P by positivity), sq_pos_of_pos hP]
    have hA : 0≤a := by
      by_contra! h
      have h' : (a:ℝ)≤-1 := by exact_mod_cast (show a≤-1 by omega)
      have hr := div_le_div_of_nonneg_right h' hq0.le
      have hs : 2*P / ((q.val:ℝ)*Y) ≤ 2*P/Y := hb
      rw [neg_div] at hr
      have he : 6*P/Y = 4*P/Y+2*P/Y := by ring
      linarith [hh.2,hr,hs,hc,he]
    have hA' : a < (q.val:ℤ) := by
      by_contra! h
      have h' : (q.val:ℝ)≤(a:ℝ) := by exact_mod_cast h
      have hr := (le_div_iff₀ hq0).2 (by linarith : 1*(q.val:ℝ)≤(a:ℝ))
      have hs : 2*P / ((q.val:ℝ)*Y) ≤ 2*P/Y := hb
      have hpY : 0<P/Y := by positivity
      have he : 4*P/Y = 2*(2*P/Y) := by ring
      have hs' : 0<2*P/Y := by positivity
      linarith [hh.1,hs,he]
    have hN : (a.toNat:ℤ)=a := Int.toNat_of_nonneg hA
    have hCast : (a.toNat:ℝ)=(a:ℝ) := by exact_mod_cast hN
    have hnabs : a.natAbs=a.toNat := by omega
    have hNr : a.toNat < q.val := by exact_mod_cast (hN.symm ▸ hA')
    refine ⟨⟨q.val,a.toNat⟩,arcIndex_mem.mpr ⟨⟨q.pos,Nat.le_floor hq⟩,hNr,hnabs ▸ ha⟩,?_⟩
    rw [rationalArc,arcRadius,hCast]
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  · rintro ⟨⟨q,a⟩,hj,hβ⟩
    obtain ⟨⟨hq,hqP⟩,-,ha⟩ := arcIndex_mem.mp hj
    refine ⟨⟨q,hq⟩,a,?_,by simpa using ha,?_⟩
    · exact (by exact_mod_cast hqP : (q:ℝ)≤⌊P⌋₊).trans (Nat.floor_le hP.le)
    · change |x-(a:ℝ)/q|≤arcRadius Y P q
      apply abs_le.mpr
      change x ∈ Set.Icc ((a:ℝ)/q-arcRadius Y P q) ((a:ℝ)/q+arcRadius Y P q) at hβ
      exact ⟨by linarith [hβ.1],by linarith [hβ.2]⟩

end E8
