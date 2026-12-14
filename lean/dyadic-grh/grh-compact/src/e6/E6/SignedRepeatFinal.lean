import E6.SignedRepeatBlock
import E6.SignedRepeatRegion
import E6.SignedCompactArithmetic

/-! # Repeat-block certificates for the actual periodic lacunary averages -/

namespace Erdos10.Explicit.Signed
open Finset Erdos10.Variance
open scoped Classical
noncomputable section

private lemma finEquiv_zmod_val (T : ℕ) [NeZero T] (i : Fin T) :
    (ZMod.finEquiv T i).val=i.val := by
  cases T with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ T => rfl

lemma phi_real_doubling {e : ℕ} (he : Odd e) (ξ : ZMod e) : 2*‖phi e ξ‖^2-1≤(phi e ξ).re := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  let T := ordTwo e
  have hT : 0<T := ordTwo_pos he
  haveI : NeZero T := ⟨hT.ne'⟩
  let u (i : ZMod T) := ee e (ξ*2^i.val)
  let s : Equiv.Perm (ZMod T) := Equiv.addRight 1
  have hper (i : ZMod T) : (2:ZMod e)^(s i).val=2^(i.val+1) := by
    have hVal : (s i).val=(i.val+1)%T := by
      change (i+1).val=_
      rw [show i+1=((i.val+1:ℕ):ZMod T) by push_cast; rw [ZMod.natCast_zmod_val],ZMod.val_natCast]
    apply (two_pow_eq_iff he _ _).2
    rw [hVal]
    exact Nat.mod_mod _ _
  have hs (i : ZMod T) : u (s i)=(u i)^2 := by
    dsimp [u]
    rw [hper,pow_succ,show ξ*(2^i.val*2)=ξ*2^i.val+ξ*2^i.val by ring]
    simp only [ee_eq_stdAddChar,AddChar.map_add_eq_mul,pow_two]
  have hsum : (∑ i : ZMod T,u i)=∑ j∈range T,ee e (ξ*2^j) := by
    symm
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv T).toEquiv _ _ (fun i=>?_)
    change ee e (ξ*2^i.val)=ee e (ξ*2^(ZMod.finEquiv T i).val)
    rw [finEquiv_zmod_val]
  have hm : (∑ i : ZMod T,u i)=((Fintype.card (ZMod T):ℕ):ℂ)*phi e ξ := by
    rw [hsum,ZMod.card,phi]
    change _ = (T:ℂ)*((T:ℂ)⁻¹*∑ j∈range T,ee e (ξ*2^j))
    rw [← mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hT.ne'),one_mul]
  exact orbit_real_ge s u _ (fun _=>norm_ee _) hs hm

lemma compactRepeat_local_le (m r e : ℕ) :
    compactLocal (fun z=>‖repeatWitness m r z‖^2) e≤deltaTerm (1+r+4*m) e := by
  unfold compactLocal deltaTerm
  split_ifs with he
  · apply mul_le_mul_of_nonneg_left _ (cc_nonneg _)
    apply sum_le_sum
    intro b _
    exact repeatWitness_local (norm_phi_le_one he.1 _) (phi_real_doubling he.1 _) m r
  · exact le_rfl

lemma repeatLocal_sum_le (m r : ℕ) :
    (∑' e, compactLocal (fun z=>‖repeatWitness m r z‖^2) e)≤DeltaK (1+r+4*m) := by
  have hnon (e : ℕ) : 0≤compactLocal (fun z=>‖repeatWitness m r z‖^2) e := by
    unfold compactLocal
    split_ifs
    · exact mul_nonneg (cc_nonneg _) (sum_nonneg (fun _ _=>sq_nonneg _))
    · exact le_rfl
  have hp := summable_deltaTerm (1+r+4*m) (by omega)
  have hsum := Summable.of_nonneg_of_le hnon (compactRepeat_local_le m r) hp
  exact hsum.tsum_le_tsum (compactRepeat_local_le m r) hp

lemma ratRepeat_eq (z : ℂ) : ratPoly repeatBlock z=z*repeatQ z := by
  norm_num [ratPoly,repeatBlock,repeatQ,Finset.sum_range_succ,List.getD]
  ring

lemma repeatQ_of_region {lam R b : ℝ} (hb : 0≤b)
    (h : RegionCap lam R b (ratPoly repeatBlock)) {z : ℂ} (hR : ‖z‖≤R) (hz : region lam z) :
    ‖repeatQ z‖^2≤b := by
  by_cases h0 : z=0
  · subst z; simpa [repeatQ] using hb
  have hp := h z hz hR
  rw [ratRepeat_eq,norm_mul,mul_pow,mul_comm (‖z‖^2)] at hp
  exact le_of_mul_le_mul_right hp (pow_pos (norm_pos_iff.mpr h0) 2)

theorem repeat_minor_uncond {z : ℂ} (hL : region (8413/10000) z) (hR : ‖z‖≤789401/1000000) (m r : ℕ) :
    ‖repeatWitness m r z‖^2≤((789401/1000000:ℝ)^(2*r)*((585/1000:ℝ)^9)^m)*‖z‖^2 :=
  repeatWitness_minor hR ((repeatQ_of_region (by norm_num) repeatUncondWitness_region hR hL).trans repeatUncond_cap_lt.le) m r

theorem repeat_minor_grh {z : ℂ} (hL : region (78/100) z) (hR : ‖z‖≤716345/1000000) (m r : ℕ) :
    ‖repeatWitness m r z‖^2≤((716345/1000000:ℝ)^(2*r)*((465/1000:ℝ)^9)^m)*‖z‖^2 :=
  repeatWitness_minor hR ((repeatQ_of_region (by norm_num) repeatGRHWitness_region hR hL).trans repeatGRH_cap_lt.le) m r

/-- Uniform geometric decay of the minor factor at degree `1+9m+r`, for `r ≤ 8`. -/
lemma repeat_factor_geometric {R b : ℝ} (hR₀ : 0≤R) (hR₁ : R≤1) (hb₀ : 0<b) (hb₁ : b≤1)
    (m r : ℕ) (hr : r≤8) :
    R^(2*r)*(b^9)^m ≤ (b^9)⁻¹*b^(1+9*m+r) := by
  have hb : 0<b^9 := pow_pos hb₀ _
  have hl : b^9≤b^(1+r) := pow_le_pow_of_le_one hb₀.le hb₁ (by omega)
  have h : 1≤(b^9)⁻¹*b^(1+r) := by
    rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hb, one_mul]
    exact hl
  calc
    _ ≤ 1*(b^9)^m := mul_le_mul_of_nonneg_right (pow_le_one₀ hR₀ hR₁) (by positivity)
    _ ≤ ((b^9)⁻¹*b^(1+r))*(b^9)^m := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_assoc,← pow_mul,← pow_add]; congr 2 <;> omega

end
end Erdos10.Explicit.Signed
