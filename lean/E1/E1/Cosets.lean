module
public import E1.WeightedVariance
@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- A progression through a unit-group coset with a uniform lift count
assigns at most `1 / T` of its mass to a given point, where `T` is the order.
The bound includes any mixture over the head residue classes and the other
exponents. -/
theorem mixed_periodic_coset_atom {B : Type*} [Fintype B] {n L : ℕ} [NeZero n]
    (v : (ZMod n)ˣ) (hL : 0<L) (hdiv : orderOf v ∣ L)
    (u : B→(ZMod n)ˣ) (g : B→ZMod n) (w : B→ℝ) (hw : ∀ b,0≤w b) (hs : ∑ b,w b=1)
    (r : ZMod n) :
    (∑ x : B×Fin L, if (u x.1:ZMod n)*(v:ZMod n)^x.2.val+g x.1=r then w x.1/(L:ℝ) else 0) ≤ 1/(orderOf v:ℝ) := by
  let T := orderOf v
  have hT : 0<T := orderOf_pos v
  have hL' : (0:ℝ)<L := by exact_mod_cast hL
  have hT' : (0:ℝ)<T := by exact_mod_cast hT
  have hDiv : L=T*(L/T) := (Nat.mul_div_cancel' hdiv).symm
  have hL2 : (L:ℝ)=(T:ℝ)*((L/T:ℕ):ℝ) := by exact_mod_cast hDiv
  let x (b : B) (j : Fin L) := (u b:ZMod n)*(v:ZMod n)^j.val+g b
  have cardBound (b : B) : (univ.filter (fun j : Fin L => x b j=r)).card≤L/T := by
    let S := univ.filter (fun j : Fin L => x b j=r)
    let F (j : Fin L) : Fin (L/T) := ⟨j.val/T, (Nat.div_lt_iff_lt_mul hT).mpr (by
      rw [Nat.mul_comm,←hDiv]
      exact j.isLt)⟩
    have hInj : (S : Set (Fin L)).InjOn F := by
      intro a ha b' hb hEq
      have hDivEq := congrArg Fin.val hEq
      change a.val/T=b'.val/T at hDivEq
      have ha' := (Finset.mem_filter.mp ha).2
      have hb' := (Finset.mem_filter.mp hb).2
      have h := ha'.trans hb'.symm
      change (u b:ZMod n)*(v:ZMod n)^a.val+g b=(u b:ZMod n)*(v:ZMod n)^b'.val+g b at h
      have hh : (u b:ZMod n)*(v:ZMod n)^a.val=(u b:ZMod n)*(v:ZMod n)^b'.val := add_right_cancel h
      have he : (u b)*v^a.val=(u b)*v^b'.val := by apply Units.ext; simpa only [Units.val_mul,Units.val_pow_eq_pow_val] using hh
      have hMod := pow_inj_mod.mp (mul_left_cancel he)
      change a.val%T=b'.val%T at hMod
      apply Fin.ext
      have h₁ := Nat.mod_add_div a.val T
      have h₂ := Nat.mod_add_div b'.val T
      rw [hMod,hDivEq] at h₁
      omega
    have h := Finset.card_le_card_of_injOn (s := S) (t := (univ:Finset (Fin (L/T)))) F (fun _ _ => Finset.mem_univ _) hInj
    simpa using h
  rw [Fintype.sum_prod_type]
  calc
    _ ≤ ∑ b : B,w b*(1/(T:ℝ)) := by
      apply Finset.sum_le_sum
      intro b _
      change (∑ j : Fin L,if x b j=r then w b/(L:ℝ) else 0)≤_
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
      have hC : ((univ.filter (fun j : Fin L => x b j=r)).card:ℝ)≤((L/T:ℕ):ℝ) := by exact_mod_cast cardBound b
      have h := mul_le_mul_of_nonneg_right hC (div_nonneg (hw b) hL'.le)
      refine h.trans_eq ?_
      have hdiv' : ((L/T:ℕ):ℝ)= (L:ℝ)/(T:ℝ) := (eq_div_iff hT'.ne').mpr (by nlinarith only [hL2])
      rw [hdiv']
      field_simp
    _ = _ := by rw [←Finset.sum_mul,hs,one_mul]

end Erdos10.E1
