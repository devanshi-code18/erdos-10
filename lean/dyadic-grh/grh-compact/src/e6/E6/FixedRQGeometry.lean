import E6.FixedRQFourier
import E6.SignedMinorSup

/-! # Geometric off-diagonal estimate on the exact odd target set -/

namespace Erdos10.Explicit.Signed.FixedRQ
open Finset Filter Erdos10.Uncond
open scoped Classical Topology
noncomputable section

lemma freq_mem {Q : ℝ} (hQ : 0≤Q) {u : Center} (hu : u∈centers Q) : 0≤freq u ∧ freq u<1 := by
  have hu' := center_data hQ hu
  have hq : 0<(u.1:ℝ) := by exact_mod_cast hu'.1
  unfold freq
  exact ⟨by positivity,(div_lt_one hq).2 (by exact_mod_cast hu'.2.2.2.1)⟩

lemma freq_inj {Q : ℝ} (hQ : 0≤Q) {u v : Center} (hu : u∈centers Q) (hv : v∈centers Q)
    (h : freq u=freq v) : u=v := by
  have hU := center_data hQ hu
  have hV := center_data hQ hv
  have hg : Int.gcd (-(v.2:ℤ)) v.1=1 := by
    simpa only [Int.gcd_def,Int.natAbs_neg,Int.natAbs_natCast,Nat.Coprime] using hV.2.2.2.2
  have h' : ∃ j : ℤ,(u.2:ℝ)/u.1+((-(v.2:ℤ):ℤ):ℝ)/v.1=j := by
    refine ⟨0,?_⟩
    push_cast
    change freq u+(-(v.2:ℝ))/v.1=0
    rw [neg_div,← freq,h,add_neg_cancel]
  have hq := ((Erdos10.GRH.match0_iff hU.1 hV.1 hU.2.2.2.2 hg).mp h').1
  have hq₀ : (u.1:ℝ)≠0 := by exact_mod_cast (show u.1≠0 by omega)
  unfold freq at h
  rw [← hq] at h
  have hb : u.2=v.2 := by exact_mod_cast (div_left_inj' hq₀).mp h
  exact Prod.ext hq hb

lemma doubled_freq_clearing {Q : ℝ} (hQ : 0≤Q) {u v : Center} (hu : u∈centers Q) (hv : v∈centers Q) :
    2*(freq u-freq v)*((u.1*v.1:ℕ):ℝ)=((2*((u.2:ℤ)*v.1-(v.2:ℤ)*u.1):ℤ):ℝ) := by
  have h₁ : (u.1:ℝ)≠0 := by exact_mod_cast (show u.1≠0 by have := (center_data hQ hu).1; omega)
  have h₂ : (v.1:ℝ)≠0 := by exact_mod_cast (show v.1≠0 by have := (center_data hQ hv).1; omega)
  dsimp [freq]
  push_cast
  field_simp [h₁,h₂]
  <;> ring

lemma doubled_freq_diff_not_int {Q : ℝ} (hQ : 0≤Q) {u v : Center}
    (hu : u∈centers Q) (hv : v∈centers Q) (hn : u≠v) :
    ¬∃ j : ℤ,2*(freq u-freq v)=j := by
  rintro ⟨j,hj⟩
  have hU := center_data hQ hu
  have hV := center_data hQ hv
  have hi := doubled_freq_clearing hQ hu hv
  rw [hj] at hi
  have hj' : j*((u.1*v.1:ℕ):ℤ)=2*((u.2:ℤ)*v.1-(v.2:ℤ)*u.1) := by exact_mod_cast hi
  have hq : Odd ((u.1*v.1:ℕ):ℤ) := by exact_mod_cast hU.2.2.1.mul hV.2.2.1
  rcases Int.even_or_odd j with he|ho
  · obtain ⟨r,hr⟩ := he
    have heq : freq u-freq v=(r:ℝ) := by
      have hr' : (j:ℝ)=r+r := by exact_mod_cast hr
      linarith only [hr',hj]
    have hf := freq_mem hQ hu
    have hg := freq_mem hQ hv
    have hlt : (r:ℝ)<1 := by linarith only [heq,hf.2,hg.1]
    have hgt : (-1:ℝ)<r := by linarith only [heq,hg.2,hf.1]
    have hz : r=0 := by
      have ha : r<1 := by exact_mod_cast hlt
      have hb : -1<r := by exact_mod_cast hgt
      omega
    apply hn
    apply freq_inj hQ hu hv
    rw [hz,Int.cast_zero] at heq
    linarith only [heq]
  · have he : Even (j*((u.1*v.1:ℕ):ℤ)) := by
      rw [hj']
      exact even_two.mul_right _
    exact (Int.not_even_iff_odd.mpr (ho.mul hq)) he

lemma targets_eq_odd_image {X : ℝ} (hX : 2≤X) :
    targets X=(Ioc ⌊(X-1)/2⌋₊ ⌊(2*X-1)/2⌋₊).image (fun j=>2*j+1) := by
  ext n
  have ha : 0≤(X-1)/2 := by linarith
  have hb : 0≤(2*X-1)/2 := by linarith
  rw [mem_prWindow_targets (by linarith : 0≤X),mem_image]
  constructor
  · rintro ⟨h₁,h₂,⟨j,hj⟩⟩
    have hj' : n=2*j+1 := by omega
    refine ⟨j,mem_Ioc.mpr ⟨(Nat.floor_lt ha).mpr ?_,(Nat.le_floor_iff hb).mpr ?_⟩,hj'.symm⟩
    all_goals rw [hj'] at h₁ h₂; push_cast at h₁ h₂; linarith
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hj
    have h₁' := (Nat.floor_lt ha).mp h₁
    have h₂' := (Nat.le_floor_iff hb).mp h₂
    push_cast
    exact ⟨by linarith,by linarith,⟨j,by omega⟩⟩

lemma phase_int_shift (t : ℝ) (m : ℤ) : phase (t+m)=phase t := by
  rw [← ee_phase,← ee_phase,Erdos10.GRH.ee_periodic]

lemma norm_phase_odd_window_le {X β : ℝ} (hX : 2≤X) (hβ : 0<Erdos10.GRH.dZ (2*β)) :
    ‖∑ n∈targets X,phase ((n:ℝ)*β)‖≤1/(2*Erdos10.GRH.dZ (2*β)) := by
  let J := Ioc ⌊(X-1)/2⌋₊ ⌊(2*X-1)/2⌋₊
  let r := round (2*β)
  let t := 2*β-(r:ℝ)
  have hi : Set.InjOn (fun j : ℕ=>2*j+1) (↑J:Set ℕ) := by
    intro a _ b _ h
    change 2*a+1=2*b+1 at h
    omega
  rw [targets_eq_odd_image hX,sum_image hi]
  have hsum : (∑ j∈J,phase (((2*j+1:ℕ):ℝ)*β))=phase β*∑ j∈J,phase ((j:ℝ)*t) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    have he : (((2*j+1:ℕ):ℝ)*β)=β+(j:ℝ)*t+(((j:ℤ)*r:ℤ):ℝ) := by dsimp [t]; push_cast; ring
    rw [he,phase_int_shift,phase_add]
  rw [hsum,norm_mul,norm_phase',one_mul]
  exact norm_sum_Ioc_phase_le _ _ hβ (Erdos10.GRH.dZ_le_half (2*β))

lemma geom_centers_le {X Q : ℝ} (hX : 2≤X) (hQ : 0≤Q) {u v : Center}
    (hu : u∈centers Q) (hv : v∈centers Q) (hne : u≠v) :
    ‖∑ n∈targets X,phase ((n:ℝ)*(freq u-freq v))‖≤Q^2 := by
  have hU := center_data hQ hu
  have hV := center_data hQ hv
  have hM : 1≤u.1*v.1 := Nat.mul_pos hU.1 hV.1
  have hM' : 0<((u.1*v.1:ℕ):ℝ) := by exact_mod_cast hM
  have hd := Erdos10.GRH.dZ_ge_of_mul_int hM ⟨_,doubled_freq_clearing hQ hu hv⟩
    (doubled_freq_diff_not_int hQ hu hv hne)
  have hd₀ : 0<Erdos10.GRH.dZ (2*(freq u-freq v)) := (one_div_pos.mpr hM').trans_le hd
  refine (norm_phase_odd_window_le hX hd₀).trans ?_
  have h := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1) (by positivity : 0<2*(1/((u.1*v.1:ℕ):ℝ)))
    (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ)≤2))
  calc
    _ ≤ 1/(2*(1/((u.1*v.1:ℕ):ℝ))) := h
    _ = ((u.1*v.1:ℕ):ℝ)/2 := by field_simp
    _ ≤ Q^2 := by
      push_cast
      have hp := mul_le_mul hU.2.1 hV.2.1 (Nat.cast_nonneg _) hQ
      nlinarith only [hp,sq_nonneg Q]

end
end Erdos10.Explicit.Signed.FixedRQ
