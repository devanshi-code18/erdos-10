module
public import E1.ProfiniteObstruction
@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- Coordinates of a tuple in a rectangular enumeration of one period:
`b + M*j`, with `b` the low digit. -/
def tupleDigits (k M L : ℕ) : ((Fin k→Fin M)×(Fin k→Fin L)) ≃ (Fin k→Fin (L*M)) :=
  ({ toFun := fun x i => (x.2 i,x.1 i), invFun := fun f => (fun i => (f i).2,fun i => (f i).1),
     left_inv := fun _ => rfl, right_inv := fun _ => rfl } :
    ((Fin k→Fin M)×(Fin k→Fin L)) ≃ (Fin k→Fin L×Fin M)).trans
    (Equiv.piCongrRight fun _ => finProdFinEquiv)

@[simp] theorem tupleDigits_val {k M L : ℕ} (x : (Fin k→Fin M)×(Fin k→Fin L)) (i : Fin k) :
    (tupleDigits k M L x i).val = (x.1 i).val+M*(x.2 i).val := by
  rfl

/-- Uniform mean over a finite exponent period; used with real indicator
functions, normalized by the number of tuples. -/
def tupleMean (k T : ℕ) (f : (Fin k→Fin T)→ℝ) : ℝ := ((T:ℝ)^k)⁻¹ * ∑ a,f a

theorem tupleMean_digits (k M L : ℕ) (f : (Fin k→Fin (L*M))→ℝ) :
    tupleMean k (L*M) f = tupleMean k M (fun b => tupleMean k L (fun j => f (tupleDigits k M L (b,j)))) := by
  unfold tupleMean
  rw [←(tupleDigits k M L).sum_comp f,Fintype.sum_prod_type,Nat.cast_mul,mul_pow,mul_inv_rev]
  simp only [mul_assoc,Finset.mul_sum]

/-- Taking a positive integer number of whole periods does not change the
uniform mean of a tuple function whose value depends only on low digits. -/
theorem tupleMean_lift {k T L : ℕ} (hL : 0<L) (f : (Fin k→Fin (L*T))→ℝ) (g : (Fin k→Fin T)→ℝ)
    (h : ∀ b j, f (tupleDigits k T L (b,j)) = g b) : tupleMean k (L*T) f = tupleMean k T g := by
  rw [tupleMean_digits]
  congr 1
  funext b
  simp only [h,tupleMean,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
  rw [←mul_assoc,inv_mul_cancel₀ (by positivity : ((L:ℝ)^k)≠0),one_mul]

private lemma shift_lift_period {k T L n : ℕ} (hT : (2:ZMod n)^T=1)
    (b : Fin k→Fin T) (j : Fin k→Fin L) :
    Erdos10.Variance.shift n (tupleDigits k T L (b,j))=Erdos10.Variance.shift n b := by
  unfold Erdos10.Variance.shift
  apply Finset.sum_congr rfl
  intro i _
  rw [tupleDigits_val,pow_add,pow_mul,hT,one_pow,mul_one]

/-- The shared normalized density written as a uniform mean. -/
theorem Dens_eq_mean (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] (k T : ℕ) (r : ZMod (Erdos10.Variance.PP Q)) :
    Erdos10.Variance.Dens Q k T r = (Erdos10.Variance.VV Q)⁻¹ * tupleMean k T
      (fun a => if IsUnit (r-Erdos10.Variance.shift (Erdos10.Variance.PP Q) a) then 1 else 0) := by
  unfold Erdos10.Variance.Dens tupleMean
  rw [Erdos10.Variance.card_filter_eq_sum]

/-- E6's density itself, not just its moments, is independent of the choice
of positive common return period. -/
theorem Dens_period (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] (k T : ℕ) (hT : 0<T)
    (hReturn : (2:ZMod (Erdos10.Variance.PP Q))^T=1) (r : ZMod (Erdos10.Variance.PP Q)) :
    Erdos10.Variance.Dens Q k T r = Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) r := by
  let P := Erdos10.Variance.PP Q
  let d := Erdos10.Variance.ordTwo P
  let L := T/d
  have hdiv : d∣T := orderOf_dvd_of_pow_eq_one hReturn
  have hEq : L*d=T := Nat.div_mul_cancel hdiv
  have hL : 0<L := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,zero_mul] at hEq
    omega
  rw [←hEq,Dens_eq_mean,Dens_eq_mean]
  congr 1
  apply tupleMean_lift hL
  intro b j
  have hRd : (2:ZMod (Erdos10.Variance.PP Q))^d=1 := pow_orderOf_eq_one _
  rw [shift_lift_period hRd]

/-- CRT return-time characterization for any base, allowing the head
progression base `2^M` without changing the shared model. -/
theorem orderOf_crt_lcm (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] (a : ℕ) :
    orderOf (a:ZMod (Erdos10.Variance.PP Q)) = Q.lcm (fun q => orderOf (a:ZMod q)) := by
  let c := Erdos10.Variance.crt Q
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply c.injective
    rw [map_pow,map_natCast,map_one]
    funext q
    exact (orderOf_dvd_iff_pow_eq_one).mp (Finset.dvd_lcm q.2)
  · apply Finset.lcm_dvd
    intro q hq
    apply orderOf_dvd_of_pow_eq_one
    have h := congrArg (fun r : ZMod (Erdos10.Variance.PP Q) => c r ⟨q,hq⟩)
      (pow_orderOf_eq_one (a:ZMod (Erdos10.Variance.PP Q)))
    change c ((a:ZMod (Erdos10.Variance.PP Q))^orderOf (a:ZMod (Erdos10.Variance.PP Q))) ⟨q,hq⟩ = c 1 ⟨q,hq⟩ at h
    simp only [map_pow,map_natCast,map_one,Pi.pow_apply,Pi.one_apply] at h
    exact h

theorem ordTwo_pow_eq_reduced (Y : ℕ) (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] :
    orderOf ((2:ZMod (Erdos10.Variance.PP Q))^headPeriod Y)=reducedOrder Y Q := by
  have h := orderOf_crt_lcm Q (2^headPeriod Y)
  simp only [Nat.cast_pow,Nat.cast_two,reducedOrder] at h ⊢
  exact h

end Erdos10.E1
