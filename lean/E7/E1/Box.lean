module
public import E1.Effectivity
@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- A partial multiplicative period has each atom at most `L/T + 1` times.
This count is valid for arbitrary translation and unit multiplier. -/
theorem progression_atom_card {e L : ℕ} [NeZero e] (u v : (ZMod e)ˣ) (g r : ZMod e) :
    ((univ.filter (fun j : Fin L => (u:ZMod e)*(v:ZMod e)^j.val+g=r)).card:ℝ) ≤
      (L:ℝ)/(orderOf v:ℝ)+1 := by
  let T := orderOf v
  have hT : 0<T := orderOf_pos v
  let A := univ.filter (fun j : Fin L => (u:ZMod e)*(v:ZMod e)^j.val+g=r)
  let f (j : Fin L) : Fin (L/T+1) := ⟨j.val/T,Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩
  have hInj : (A:Set (Fin L)).InjOn f := by
    intro a ha b hb hf
    have hQ := congrArg Fin.val hf
    change a.val/T=b.val/T at hQ
    have hs := add_right_cancel ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
    have hE : u*v^a.val=u*v^b.val := by
      apply Units.ext
      simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using hs
    have hR : a.val%T=b.val%T := pow_inj_mod.mp (mul_left_cancel hE)
    apply Fin.ext
    have h1 := Nat.mod_add_div a.val T
    have h2 := Nat.mod_add_div b.val T
    rw [hQ,hR] at h1
    omega
  have hC : A.card≤L/T+1 := by
    simpa using (Finset.card_le_card_of_injOn (t := (univ:Finset (Fin (L/T+1)))) f (fun _ _ => Finset.mem_univ _) hInj)
  have hc : (A.card:ℝ)≤((L/T:ℕ):ℝ)+1 := by exact_mod_cast hC
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hDiv : ((L/T:ℕ):ℝ)≤(L:ℝ)/(T:ℝ) := by
    apply (le_div_iff₀ hT').mpr
    exact_mod_cast Nat.div_mul_le_self L T
  exact hc.trans (add_le_add_left hDiv 1)

/-- Exact fibre of a residue class of the exponent in a finite box. -/
def boxFibre (H M : ℕ) (b : Fin M) := {a : Fin H // a.val%M=b.val}

instance (H M : ℕ) (b : Fin M) : Fintype (boxFibre H M b) :=
  inferInstanceAs (Fintype {a : Fin H // a.val%M=b.val})

def fibreLen (H M b : ℕ) := (H-1-b)/M+1

def boxFibreEquiv {H M : ℕ} (hM : 0<M) (hH : M≤H) (b : Fin M) : Fin (fibreLen H M b.val) ≃ boxFibre H M b := by
  have hbH : b.val≤H-1 := by have := b.isLt; omega
  have hH0 : 0<H := hM.trans_le hH
  refine {toFun := fun j => ⟨⟨b.val+M*j.val,?_⟩,?_⟩,
          invFun := fun a => ⟨a.val.val/M,?_⟩,left_inv := ?_,right_inv := ?_}
  · have hj := j.isLt
    change j.val < (H-1-b.val)/M+1 at hj
    have hj' := (Nat.le_div_iff_mul_le hM).mp (Nat.le_of_lt_succ hj)
    rw [Nat.mul_comm] at hj'
    omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt b.isLt]
  · have hEq := Nat.mod_add_div a.val.val M
    have ha := a.val.isLt
    rw [a.prop] at hEq
    have h' : M*(a.val.val/M)≤H-1-b.val := by omega
    rw [Nat.mul_comm] at h'
    exact Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM).mpr h')
  · intro j
    apply Fin.ext
    change (b.val+M*j.val)/M=j.val
    rw [Nat.add_mul_div_left _ _ hM,Nat.div_eq_of_lt b.isLt,zero_add]
  · intro a
    apply Subtype.ext
    apply Fin.ext
    have he := Nat.mod_add_div a.val.val M
    rw [a.prop] at he
    exact he

private lemma fibreLen_ge {H M : ℕ} (hM : 0<M) (hH : 2*M≤H) (b : Fin M) : H/M≤fibreLen H M b.val := by
  have hb := b.isLt
  have hQ := Nat.div_mul_le_self H M
  rw [Nat.mul_comm] at hQ
  have hQ1 : 1≤H/M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hEq : M*(H/M-1)=M*(H/M)-M := by rw [Nat.mul_sub,mul_one]
  have h' : (H/M-1)*M ≤ H-1-b.val := by rw [Nat.mul_comm,hEq]; omega
  have hd := (Nat.le_div_iff_mul_le hM).mpr h'
  dsimp [fibreLen]
  omega

private lemma reciprocal_fibre_le {H M : ℕ} (hM : 0<M) (hH : 2*M≤H) (b : Fin M) :
    1/(fibreLen H M b.val:ℝ) ≤ 2*(M:ℝ)/H := by
  have h1 : 1≤H/M := (Nat.le_div_iff_mul_le hM).mpr (by omega)
  have hh : H ≤ 2*M*(H/M) := by
    have he := Nat.mod_add_div H M
    have hr := Nat.mod_lt H hM
    have hq := Nat.mul_le_mul_left M h1
    rw [Nat.mul_one] at hq
    rw [show 2*M*(H/M)=2*(M*(H/M)) by ring]
    omega
  have hJ : (H:ℝ)≤2*(M:ℝ)*(fibreLen H M b.val:ℝ) := by
    exact_mod_cast hh.trans (Nat.mul_le_mul_left (2*M) (fibreLen_ge hM hH b))
  exact (div_le_div_iff₀ (by unfold fibreLen; positivity) (by exact_mod_cast (show 0<H by omega))).mpr (by linarith only [hJ])

/-- Corrected finite box atom bound on one residue fibre, as used in the
integer transfer. The factor 2 accounts for nonuniform fibre lengths. -/
theorem box_fibre_atom_le {H M e : ℕ} [NeZero e] (hM : 0<M) (hH : 2*M≤H) (b : Fin M)
    (u : (ZMod e)ˣ) (g r : ZMod e) :
    ((univ.filter (fun a : boxFibre H M b => (u:ZMod e)^a.val.val+g=r)).card:ℝ) ≤
      (Fintype.card (boxFibre H M b):ℝ)*(1/(orderOf (u^M):ℝ)+2*(M:ℝ)/(H:ℝ)) := by
  let L := fibreLen H M b.val
  let E := boxFibreEquiv hM (by omega : M≤H) b
  have hC : Fintype.card (boxFibre H M b)=L := (Fintype.card_congr E.symm).trans (Fintype.card_fin _)
  have hMap : ((univ.filter (fun a : boxFibre H M b => (u:ZMod e)^a.val.val+g=r)).card:ℝ) =
      ((univ.filter (fun j : Fin L => (((u^b.val):(ZMod e)ˣ):ZMod e)*(((u^M):(ZMod e)ˣ):ZMod e)^j.val+g=r)).card:ℝ) := by
    rw [Erdos10.Variance.card_filter_eq_sum,Erdos10.Variance.card_filter_eq_sum,←E.sum_comp]
    apply Finset.sum_congr rfl
    intro j _
    have hh : (E j).val.val=b.val+M*j.val := rfl
    rw [hh,pow_add,pow_mul,Units.val_pow_eq_pow_val,Units.val_pow_eq_pow_val]
  have hA := progression_atom_card (L:=L) (u^b.val) (u^M) g r
  have hL : 0<(L:ℝ) := by dsimp [L,fibreLen]; positivity
  have hB := mul_le_mul_of_nonneg_left (reciprocal_fibre_le hM hH b) hL.le
  change (L:ℝ)*(1/(L:ℝ))≤(L:ℝ)*(2*(M:ℝ)/(H:ℝ)) at hB
  rw [mul_one_div_cancel hL.ne'] at hB
  rw [hC,hMap]
  refine hA.trans ?_
  rw [mul_add,mul_one_div]
  linarith only [hB]

end Erdos10.E1
