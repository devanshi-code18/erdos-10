module
public import E1.Periodic
@[expose] public section

open Finset
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- A finite prime belongs to the head exactly when the head exponent period
is a return time. -/
theorem mem_fullHead_iff {Y q : ℕ} (h : q.Prime ∧ 2<q) :
    q∈fullHead Y ↔ ordTwo q ∣ headPeriod Y := by
  have hM : 0<headPeriod Y := Nat.lcmUpto_pos Y
  have h2 : 1<(2:ℕ)^headPeriod Y := one_lt_pow₀ (by decide) hM.ne'
  have hN : (2:ℕ)^headPeriod Y-1 ≠ 0 := by omega
  have hde : q≠2 := h.2.ne'
  rw [fullHead,Finset.mem_erase,and_iff_right hde]
  constructor
  · intro hp
    apply orderOf_dvd_of_pow_eq_one
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    rw [Nat.cast_sub h2.le,Nat.cast_pow,Nat.cast_two,Nat.cast_one,sub_eq_zero] at hz
    exact hz
  · intro hd
    exact h.1.mem_primeFactors (divides_power_minus_one hM (orderOf_dvd_iff_pow_eq_one.mp hd)) hN

private lemma product_dvd_of_subset (Q R : Finset ℕ) (h : Q⊆R) : Erdos10.Variance.PP Q ∣ Erdos10.Variance.PP R :=
  Finset.prod_dvd_prod_of_subset _ _ _ h

/-- Unit avoidance on a union of finite sets of odd primes is precisely joint
avoidance on the two factors. The two halves share the same exponent tuple. -/
theorem avoids_union_iff (k T : ℕ) (P Q : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 2<p) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    (hU : ∀ p∈P∪Q,p.Prime ∧ 2<p)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] [Fact (∀ q∈P∪Q,q.Prime)]
    (r : Residues) (a : Fin k→Fin T) :
    IsUnit (finiteProjection (P∪Q) hU r-Erdos10.Variance.shift (Erdos10.Variance.PP (P∪Q)) a) ↔
      IsUnit (finiteProjection P hP r-Erdos10.Variance.shift (Erdos10.Variance.PP P) a) ∧
      IsUnit (finiteProjection Q hQ r-Erdos10.Variance.shift (Erdos10.Variance.PP Q) a) := by
  have hComp (S : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ 2<p) [Fact (∀ p∈S,p.Prime)] :
      IsUnit (finiteProjection S hS r-Erdos10.Variance.shift (Erdos10.Variance.PP S) a) ↔
        ∀ (p : OddPrime), p.val∈S → IsUnit (ZMod.finEquiv p.val (r p)-Erdos10.Variance.shift p.val a) := by
    rw [Erdos10.Variance.isUnit_iff_crt]
    have he (p : S) : Erdos10.Variance.crt S (finiteProjection S hS r-Erdos10.Variance.shift (Erdos10.Variance.PP S) a) p =
        ZMod.finEquiv p.val (r ⟨p.val,hS p.val p.prop⟩)-Erdos10.Variance.shift p.val a := by
      rw [map_sub,Pi.sub_apply,finiteProjection,RingEquiv.apply_symm_apply]
      congr 1
      rw [Erdos10.Variance.crt_apply,ZMod.castHom_apply]
      exact Erdos10.Variance.shift_cast (show p.val∣Erdos10.Variance.PP S from Finset.dvd_prod_of_mem id p.prop) a
    simp_rw [he]
    constructor
    · intro h p hp
      obtain ⟨p,hp'⟩ := p
      exact h ⟨p,hp⟩
    · intro h p
      exact h ⟨p,hS p p.prop⟩ p.prop
  rw [hComp (P∪Q) hU,hComp P hP,hComp Q hQ]
  constructor
  · intro h
    exact ⟨fun _ hp => h _ (Finset.mem_union_left _ hp), fun _ hq => h _ (Finset.mem_union_right _ hq)⟩
  · intro h p hp
    rcases Finset.mem_union.mp hp with hp|hp
    · exact h.1 p hp
    · exact h.2 p hp

/-- A normalized count conditioned on a nonempty head class. -/
def survivingHeads (k M : ℕ) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) : Finset (Fin k→Fin M) :=
  univ.filter (fun b => IsUnit (a-Erdos10.Variance.shift (Erdos10.Variance.PP P) b))

def conditionalWeight (k M L : ℕ) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (x : (Fin k→Fin M)×(Fin k→Fin L)) : ℝ :=
  if x.1∈survivingHeads k M P a then (1:ℝ)/((survivingHeads k M P a).card*(L:ℝ)^k) else 0

lemma conditionalWeight_nonneg {k M L : ℕ} (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (x : (Fin k→Fin M)×(Fin k→Fin L)) :
    0≤conditionalWeight k M L P a x := by unfold conditionalWeight; positivity

theorem conditionalWeight_sum {k M L : ℕ} (hL : 0<L) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (h : (survivingHeads k M P a).Nonempty) :
    ∑ x,conditionalWeight k M L P a x = 1 := by
  let S := survivingHeads k M P a
  have hS : (S.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
  have hL' : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  change (∑ x : (Fin k→Fin M)×(Fin k→Fin L), if x.1∈S then (1:ℝ)/(S.card*(L:ℝ)^k) else 0) = 1
  rw [Fintype.sum_prod_type]
  have hInner (b : Fin k→Fin M) :
      (∑ _j : Fin k→Fin L, if b∈S then (1:ℝ)/(S.card*(L:ℝ)^k) else 0) = if b∈S then 1/(S.card:ℝ) else 0 := by
    by_cases hmem : b∈S
    · simp only [ite_eq_left hmem,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,nsmul_eq_mul]
      field_simp
    · simp [hmem]
  simp_rw [hInner,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_const,nsmul_eq_mul]
  field_simp

private lemma shift_head_lift {k M L n : ℕ} (hM : (2:ZMod n)^M=1)
    (b : Fin k→Fin M) (j : Fin k→Fin L) :
    Erdos10.Variance.shift n (tupleDigits k M L (b,j)) = Erdos10.Variance.shift n b := by
  unfold Erdos10.Variance.shift
  apply Finset.sum_congr rfl
  intro i _
  rw [tupleDigits_val,pow_add,pow_mul,hM,one_pow,mul_one]

/-- Exact finite head/tail factorization, with the tail evaluated under the
uniform surviving-head law and independent lifts. -/
theorem finite_head_split (k M L : ℕ) (P Q : Finset ℕ) (hP : ∀ p∈P,p.Prime ∧ 2<p) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    (hU : ∀ p∈P∪Q,p.Prime ∧ 2<p)
    [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] [Fact (∀ q∈P∪Q,q.Prime)]
    (hDis : Disjoint P Q) (hM : 0<M) (hL : 0<L)
    (hRP : (2:ZMod (Erdos10.Variance.PP P))^M=1)
    (hRU : (2:ZMod (Erdos10.Variance.PP (P∪Q)))^(L*M)=1)
    (r : Residues) :
    finiteDensityOn k (P∪Q) hU r = finiteDensityOn k P hP r *
      weightedDens Q (conditionalWeight k M L P (finiteProjection P hP r))
        (fun x => Erdos10.Variance.shift (Erdos10.Variance.PP Q) (tupleDigits k M L x))
        (finiteProjection Q hQ r) := by
  let Vp := Erdos10.Variance.VV P
  let Vq := Erdos10.Variance.VV Q
  let p := finiteProjection P hP r
  let q := finiteProjection Q hQ r
  let S := survivingHeads k M P p
  let TailOK (x : (Fin k→Fin M)×(Fin k→Fin L)) := IsUnit (q-Erdos10.Variance.shift (Erdos10.Variance.PP Q) (tupleDigits k M L x))
  let Z := ∑ x, if x.1∈S ∧ TailOK x then (1:ℝ) else 0
  have hVV : Erdos10.Variance.VV (P∪Q)=Vp*Vq := Finset.prod_union hDis
  have hNumer : ∑ x, (if IsUnit (finiteProjection (P∪Q) hU r-Erdos10.Variance.shift (Erdos10.Variance.PP (P∪Q)) (tupleDigits k M L x)) then (1:ℝ) else 0) = Z := by
    apply Finset.sum_congr rfl
    rintro ⟨b,j⟩ _
    rw [if_congr (avoids_union_iff k (L*M) P Q hP hQ hU r (tupleDigits k M L (b,j))) rfl rfl,
      shift_head_lift hRP]
    simp [TailOK,S,survivingHeads,p,q]
  have hWeighted : (∑ x, if TailOK x then conditionalWeight k M L P p x else 0) =
      (1/((S.card:ℝ)*(L:ℝ)^k))*Z := by
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases ha : x.1∈S <;> by_cases hb : TailOK x <;> simp [conditionalWeight,show survivingHeads k M P p=S by rfl,ha,hb]
  have hL0 : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have hM0 : (M:ℝ)≠0 := by exact_mod_cast hM.ne'
  have hVp : Vp≠0 := (Erdos10.Variance.VV_pos P (fun p hp => (hP p hp).2.ne')).ne'
  have hVq : Vq≠0 := (Erdos10.Variance.VV_pos Q (fun q hq => (hQ q hq).2.ne')).ne'
  unfold finiteDensityOn
  rw [←Dens_period (P∪Q) k (L*M) (by positivity) hRU,←Dens_period P k M hM hRP]
  conv_lhs => rw [Dens_eq_mean,tupleMean,←(tupleDigits k M L).sum_comp,hNumer,hVV]
  unfold Erdos10.Variance.Dens weightedDens
  change (Vp*Vq)⁻¹ * ((((L*M:ℕ):ℝ)^k)⁻¹ * Z) = (Vp⁻¹ * (((M:ℝ)^k)⁻¹*(S.card:ℝ))) *
      (Vq⁻¹ * ∑ x, if TailOK x then conditionalWeight k M L P p x else 0)
  rw [hWeighted,Nat.cast_mul,mul_pow]
  by_cases hn : S.card=0
  · have hEmpty : S=∅ := Finset.card_eq_zero.mp hn
    have hz : Z=0 := by simp [Z,hEmpty]
    simp [hz,hn]
  · have hc : (S.card:ℝ)≠0 := by exact_mod_cast hn
    field_simp

/-- Concrete atom bound for the exponent law conditioned on surviving any
head, not merely for an abstract mixture. `k+1` makes the singled-out
exponent available. -/
theorem conditionalShift_atom (k M L : ℕ) (hL : 0<L) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (hp : (survivingHeads (k+1) M P a).Nonempty)
    (e : ℕ) (he : Odd e) (hR : (2:ZMod e)^L=1) (r : ZMod e) :
    (∑ x : (Fin (k+1)→Fin M)×(Fin (k+1)→Fin L),
      if Erdos10.Variance.shift e (tupleDigits (k+1) M L x)=r then conditionalWeight (k+1) M L P a x else 0) ≤
      1/(orderOf ((2:ZMod e)^M):ℝ) := by
  have : NeZero e := ⟨by obtain ⟨j,hj⟩ := he; omega⟩
  obtain ⟨v,hv⟩ := odd_two_unit he
  let S := survivingHeads (k+1) M P a
  let B := (Fin (k+1)→Fin M)×(Fin k→Fin L)
  let E : B×Fin L ≃ (Fin (k+1)→Fin M)×(Fin (k+1)→Fin L) := {
    toFun := fun x => (x.1.1,Fin.cons x.2 x.1.2)
    invFun := fun x => ((x.1,Fin.tail x.2),x.2 0)
    left_inv := by rintro ⟨⟨b,j⟩,n⟩; simp
    right_inv := by rintro ⟨b,j⟩; simp }
  let W (b : B) : ℝ := if b.1∈S then 1/((S.card:ℝ)*(L:ℝ)^k) else 0
  have hWb (b : B) : 0≤W b := by unfold W; positivity
  have hL' : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have hWf (x : B×Fin L) : conditionalWeight (k+1) M L P a (E x)=W x.1/(L:ℝ) := by
    change (if x.1.1∈S then (1:ℝ)/(S.card*(L:ℝ)^(k+1)) else 0)=_
    by_cases h : x.1.1∈S
    · simp only [W,h,ite_true,pow_succ,←mul_assoc]
      field_simp
    · simp [W,h]
  have hW : ∑ b : B,W b=1 := by
    have h := conditionalWeight_sum (k:=k+1) hL P a hp
    rw [←E.sum_comp] at h
    simp_rw [hWf,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
    have hd (b : B) : (L:ℝ)*(W b/(L:ℝ))=W b := by field_simp
    simpa only [hd] using h
  let u (b : B) : (ZMod e)ˣ := v^(b.1 0).val
  let g (b : B) : ZMod e := ∑ i : Fin k,(2:ZMod e)^((b.1 i.succ).val+M*(b.2 i).val)
  have hShift (x : B×Fin L) : Erdos10.Variance.shift e (tupleDigits (k+1) M L (E x)) =
      (u x.1:ZMod e)*((v^M : (ZMod e)ˣ):ZMod e)^x.2.val+g x.1 := by
    unfold Erdos10.Variance.shift
    rw [Fin.sum_univ_succ]
    simp only [tupleDigits_val,u,g,Units.val_pow_eq_pow_val,hv,pow_add,pow_mul]
    rfl
  have hV : orderOf (v^M) ∣ L := by
    apply orderOf_dvd_of_pow_eq_one
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val,hv,Units.val_one,←pow_mul]
    rw [Nat.mul_comm,pow_mul,hR,one_pow]
  have hOrder : orderOf (v^M) = orderOf ((2:ZMod e)^M) := by
    rw [←orderOf_units,Units.val_pow_eq_pow_val,hv]
  rw [←E.sum_comp]
  simp_rw [hShift,hWf,←hOrder]
  exact mixed_periodic_coset_atom (v^M) hL hV u g W hWb hW r

end Erdos10.E1
