module
public import E1.Box
public import E1.FixedDensity
@[expose] public section

open Finset Filter Topology MeasureTheory
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- The integer's projection into all odd-prime coordinates. -/
def integerResidues (n : ℕ) : Residues := fun q => ⟨n%q.val,Nat.mod_lt _ q.prop.1.pos⟩

private lemma finEquiv_val (d : ℕ) [NeZero d] (x : Fin d) : (ZMod.finEquiv d x).val=x.val := by
  cases d with
  | zero => exact Fin.elim0 x
  | succ d => rfl

theorem finiteProjection_integer (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] (n : ℕ) : finiteProjection Q hQ (integerResidues n) = (n:ZMod (Erdos10.Variance.PP Q)) := by
  apply (Erdos10.Variance.crt Q).injective
  rw [finiteProjection,RingEquiv.apply_symm_apply,map_natCast]
  funext p
  have : NeZero p.val := ⟨(hQ p p.prop).1.ne_zero⟩
  change (ZMod.finEquiv p.val) ⟨n%p.val,Nat.mod_lt _ (hQ p p.prop).1.pos⟩ = (n:ZMod p.val)
  apply ZMod.val_injective p.val
  rw [ZMod.val_natCast,finEquiv_val]

/-- The true normalization in Corollary 8.13: finite-box bias is not
replaced by uniform periods. -/
def actualDensity (k H : ℕ) (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] (n : ℕ) : ℝ :=
  Erdos10.Variance.Dens Q k H (n:ZMod (Erdos10.Variance.PP Q))

def survivingBoxWeight (k H : ℕ) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (x : Fin k→Fin H) : ℝ :=
  if x∈survivingHeads k H P a then ((survivingHeads k H P a).card:ℝ)⁻¹ else 0

lemma survivingBoxWeight_nonneg (k H : ℕ) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (x : Fin k→Fin H) : 0 ≤ survivingBoxWeight k H P a x := by
  unfold survivingBoxWeight
  positivity

lemma survivingBoxWeight_sum (k H : ℕ) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (a : ZMod (Erdos10.Variance.PP P)) (ha : (survivingHeads k H P a).Nonempty) :
    ∑ x,survivingBoxWeight k H P a x=1 := by
  let A := survivingHeads k H P a
  have hc : (A.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ha).ne'
  change (∑ x : Fin k→Fin H,if x∈A then (A.card:ℝ)⁻¹ else 0)=1
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,nsmul_eq_mul,mul_inv_cancel₀ hc]

/-- Conditional normalized tail density of actual finite-box exponents;
set to one on a covered head so it contributes no squared error. -/
def actualTailDensity (k H : ℕ) (P Q : Finset ℕ) [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] (n : ℕ) : ℝ :=
  if (survivingHeads k H P (n:ZMod (Erdos10.Variance.PP P))).Nonempty then
    weightedDens Q (survivingBoxWeight k H P (n:ZMod (Erdos10.Variance.PP P)))
      (Erdos10.Variance.shift (Erdos10.Variance.PP Q)) (n:ZMod (Erdos10.Variance.PP Q))
  else 1

/-- Exact factorization of the true finite-box `D_X` into its head factor
and its conditional tail factor. -/
theorem actual_density_split (k H : ℕ) (P Q : Finset ℕ) (hP : ∀ p∈P,p.Prime∧2<p) (hQ : ∀ q∈Q,q.Prime∧2<q)
    (hU : ∀ q∈P∪Q,q.Prime∧2<q) [Fact (∀ p∈P,p.Prime)] [Fact (∀ q∈Q,q.Prime)] [Fact (∀ q∈P∪Q,q.Prime)]
    (hD : Disjoint P Q) (n : ℕ) :
    actualDensity k H (P∪Q) n = actualDensity k H P n * actualTailDensity k H P Q n := by
  let vp := Erdos10.Variance.VV P
  let vq := Erdos10.Variance.VV Q
  let A := survivingHeads k H P (n:ZMod (Erdos10.Variance.PP P))
  have hyp (a : Fin k→Fin H) : IsUnit ((n:ZMod (Erdos10.Variance.PP (P∪Q)))-Erdos10.Variance.shift (Erdos10.Variance.PP (P∪Q)) a) ↔
      a∈A ∧ IsUnit ((n:ZMod (Erdos10.Variance.PP Q))-Erdos10.Variance.shift (Erdos10.Variance.PP Q) a) := by
    have h := avoids_union_iff k H P Q hP hQ hU (integerResidues n) a
    rw [finiteProjection_integer,finiteProjection_integer,finiteProjection_integer] at h
    change _ ↔ _ at h
    simpa only [A,survivingHeads,Finset.mem_filter,Finset.mem_univ,true_and] using h
  let t (a : Fin k→Fin H) := IsUnit ((n:ZMod (Erdos10.Variance.PP Q))-Erdos10.Variance.shift (Erdos10.Variance.PP Q) a)
  let Z := ∑ a : Fin k→Fin H, if a∈A ∧ t a then (1:ℝ) else 0
  have hNum : ∑ a : Fin k→Fin H, (if IsUnit ((n:ZMod (Erdos10.Variance.PP (P∪Q)))-Erdos10.Variance.shift (Erdos10.Variance.PP (P∪Q)) a) then (1:ℝ) else 0)=Z := by
    apply Finset.sum_congr rfl
    intro a _
    exact if_congr (hyp a) rfl rfl
  have hW : (∑ a : Fin k→Fin H, if t a then survivingBoxWeight k H P (n:ZMod (Erdos10.Variance.PP P)) a else 0)
      = (A.card:ℝ)⁻¹*Z := by
    unfold Z
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : a∈A <;> by_cases hb : t a <;> simp [survivingBoxWeight,show survivingHeads k H P (n:ZMod (Erdos10.Variance.PP P))=A by rfl,ha,hb]
  have hVV : Erdos10.Variance.VV (P∪Q)=vp*vq := Finset.prod_union hD
  unfold actualDensity actualTailDensity
  conv_lhs => rw [Dens_eq_mean,tupleMean,hNum,hVV]
  unfold Erdos10.Variance.Dens
  change (vp*vq)⁻¹*(((H:ℝ)^k)⁻¹*Z)=vp⁻¹*(((H:ℝ)^k)⁻¹*(A.card:ℝ))*_
  by_cases hA : A.Nonempty
  · have hc : (A.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
    rw [ite_eq_left hA]
    change _ = vp⁻¹*(((H:ℝ)^k)⁻¹*(A.card:ℝ))*(vq⁻¹* ∑ a, if t a then survivingBoxWeight k H P _ a else 0)
    rw [hW,mul_inv_rev]
    calc
      _ = vp⁻¹ * ((H:ℝ)^k)⁻¹ * (vq⁻¹ * ((A.card:ℝ)*(A.card:ℝ)⁻¹) * Z) := by rw [mul_inv_cancel₀ hc,mul_one]; ring
      _ = _ := by ring
  · rw [ite_eq_right hA]
    have hEmpty := Finset.not_nonempty_iff_eq_empty.mp hA
    have hz : Z=0 := by simp [Z,hEmpty]
    simp [hz,hEmpty]

private lemma VV_le_one (P : Finset ℕ) (hP : ∀ p∈P,p.Prime∧2<p) : Erdos10.Variance.VV P≤1 := by
  unfold Erdos10.Variance.VV
  apply Finset.prod_le_one₀
  · intro p hp
    have hh : (1:ℝ)≤p := by exact_mod_cast (hP p hp).1.one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ hh)
  · intro p hp
    exact sub_le_self _ (by positivity)

/-- The actual-box head lower bound with the corrected constant. Neither
its exponent nor its prefactor depends on the integer cutoff `X`. -/
theorem actual_head_lower (k H Y : ℕ) (hH : 2*headPeriod Y≤H) (n : ℕ)
    [Fact (∀ p∈fullHead Y,p.Prime)]
    (hn : integerResidues n ∉ coveringCylinder k (fullHead Y) (fullHead_good Y)) :
    ((1:ℝ)/(2*(headPeriod Y:ℝ)))^k ≤ actualDensity k H (fullHead Y) n := by
  let P := fullHead Y
  let M := headPeriod Y
  have hM : 0<M := Nat.lcmUpto_pos Y
  have hRP : (2:ZMod (Erdos10.Variance.PP P))^M=1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change orderOf (((2:ℕ):ℕ):ZMod (Erdos10.Variance.PP P)) ∣ M
    rw [orderOf_crt_lcm P 2]
    exact Finset.lcm_dvd (fun p hp => (mem_fullHead_iff (fullHead_good Y p hp)).mp hp)
  have hNonzero : Erdos10.Variance.Dens P k M (n:ZMod (Erdos10.Variance.PP P))≠0 := by
    intro hc
    apply hn
    change Erdos10.Variance.Dens P k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP P)) (finiteProjection P (fullHead_good Y) (integerResidues n))=0
    rw [finiteProjection_integer,←Dens_period P k M hM hRP]
    exact hc
  let S := survivingHeads k M P (n:ZMod (Erdos10.Variance.PP P))
  have hS : S.Nonempty := by
    by_contra hne
    have he : S=∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    apply hNonzero
    unfold Erdos10.Variance.Dens
    change _ * (_ * (S.card:ℝ))=0
    simp [he]
  obtain ⟨b,hb⟩ := hS
  have hSub : ((univ:Finset (Fin k→Fin H)).filter (fun a => ∀ i, (a i).val%M=(b i).val)) ⊆
      survivingHeads k H P (n:ZMod (Erdos10.Variance.PP P)) := by
    intro a ha
    have he := (Finset.mem_filter.mp ha).2
    have hu : Erdos10.Variance.shift (Erdos10.Variance.PP P) a=Erdos10.Variance.shift (Erdos10.Variance.PP P) b := by
      unfold Erdos10.Variance.shift
      apply Finset.sum_congr rfl
      intro i _
      rw [←he i]
      have hde := Nat.mod_add_div (a i).val M
      conv_lhs => rw [←hde,pow_add,pow_mul,hRP,one_pow,mul_one]
    have hB : IsUnit ((n:ZMod (Erdos10.Variance.PP P))-Erdos10.Variance.shift (Erdos10.Variance.PP P) b) :=
      (Finset.mem_filter.mp hb).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu ▸ hB⟩
  have hH' : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
  have hn := Finset.card_le_card hSub
  have hnR : (((univ:Finset (Fin k→Fin H)).filter (fun a => ∀ i,(a i).val%M=(b i).val)).card:ℝ) ≤
      ((survivingHeads k H P (n:ZMod (Erdos10.Variance.PP P))).card:ℝ) := by exact_mod_cast hn
  refine (box_head_class_fraction hM hH b).trans ((div_le_div_of_nonneg_right hnR (by positivity : (0:ℝ)≤(H:ℝ)^k)).trans ?_)
  let V := Erdos10.Variance.VV P
  have hV : 0<V := Erdos10.Variance.VV_pos P (fun q hq => (fullHead_good Y q hq).2.ne')
  have hV1 : 1≤V⁻¹ := (one_le_inv₀ hV).mpr (VV_le_one P (fullHead_good Y))
  unfold actualDensity Erdos10.Variance.Dens
  rw [div_eq_inv_mul]
  exact le_mul_of_one_le_left (by positivity) hV1

private def boxTupleEquiv (k H M : ℕ) (hM : 0<M) :
    ((Fin k→Fin H)×(Σ b : Fin M,boxFibre H M b)) ≃ (Fin (k+1)→Fin H) where
  toFun x := Fin.cons x.2.2.val x.1
  invFun f := (Fin.tail f,⟨⟨(f 0).val%M,Nat.mod_lt _ hM⟩,⟨f 0,rfl⟩⟩)
  left_inv := by
    rintro ⟨j,⟨b,⟨t,ht⟩⟩⟩
    simp only [Fin.tail_cons,Fin.cons_zero,Prod.mk.injEq,true_and]
    have h : (⟨t.val%M,Nat.mod_lt _ hM⟩:Fin M)=b := Fin.ext ht
    cases h
    rfl
  right_inv f := Fin.cons_self_tail f

/-- Box exponents conditioned on a non-covered head have each marginal atom
at most `1/T_e + 2 M/H`. No replacement by exact-period sampling is made. -/
theorem survivingBox_atom (k H M : ℕ) (hM : 0<M) (hH : 2*M≤H) (P : Finset ℕ) [Fact (∀ p∈P,p.Prime)]
    (hRP : (2:ZMod (Erdos10.Variance.PP P))^M=1) (a : ZMod (Erdos10.Variance.PP P))
    (ha : (survivingHeads (k+1) H P a).Nonempty) (e : ℕ) (he : Odd e) (r : ZMod e) :
    (∑ x, if Erdos10.Variance.shift e x=r then survivingBoxWeight (k+1) H P a x else 0) ≤
      1/(orderOf ((2:ZMod e)^M):ℝ)+2*(M:ℝ)/(H:ℝ) := by
  have : NeZero e := ⟨by obtain ⟨j,hj⟩ := he; omega⟩
  obtain ⟨v,hv⟩ := odd_two_unit he
  let S := survivingHeads (k+1) H P a
  let w := survivingBoxWeight (k+1) H P a
  let G (n : ℕ) (xs : Fin k→Fin H) : ZMod n := Erdos10.Variance.shift n xs
  let α := 1/(orderOf ((2:ZMod e)^M):ℝ)+2*(M:ℝ)/(H:ℝ)
  let E := boxTupleEquiv k H M hM
  have hOrder : orderOf (v^M)=orderOf ((2:ZMod e)^M) := by
    rw [←orderOf_units,Units.val_pow_eq_pow_val,hv]
  have hShift {n : ℕ} (j : Fin H) (xs : Fin k→Fin H) :
      Erdos10.Variance.shift n (Fin.cons j xs)=(2:ZMod n)^j.val+G n xs := by
    unfold Erdos10.Variance.shift G
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rfl
  let W (xs : Fin k→Fin H) (b : Fin M) : ℝ := if
    IsUnit (a-((2:ZMod (Erdos10.Variance.PP P))^b.val+G (Erdos10.Variance.PP P) xs)) then (S.card:ℝ)⁻¹ else 0
  have hW (xs : Fin k→Fin H) (b : Fin M) (j : boxFibre H M b) : w (Fin.cons j.val xs)=W xs b := by
    have heq : (2:ZMod (Erdos10.Variance.PP P))^j.val.val=(2:ZMod (Erdos10.Variance.PP P))^b.val := by
      conv_lhs => rw [←Nat.mod_add_div j.val.val M,pow_add,pow_mul,hRP,one_pow,mul_one,j.prop]
    unfold w survivingBoxWeight W
    simp only [survivingHeads,Finset.mem_filter,Finset.mem_univ,true_and,hShift,heq]
    rfl
  have hW0 (xs : Fin k→Fin H) (b : Fin M) : 0≤W xs b := by unfold W; positivity
  have hRow (xs : Fin k→Fin H) (b : Fin M) :
      (∑ a₀ : boxFibre H M b, if Erdos10.Variance.shift e (Fin.cons a₀.val xs)=r then w (Fin.cons a₀.val xs) else 0) ≤
      α*∑ a₀ : boxFibre H M b,w (Fin.cons a₀.val xs) := by
    have h := box_fibre_atom_le hM hH b v (G e xs) r
    rw [hOrder,hv] at h
    change ((univ.filter (fun a₀ : boxFibre H M b => (2:ZMod e)^a₀.val.val+G e xs=r)).card:ℝ)≤
      (Fintype.card (boxFibre H M b):ℝ)*α at h
    simp_rw [hShift,hW]
    have hEq : (∑ a₀ : boxFibre H M b, if (2:ZMod e)^a₀.val.val+G e xs=r then W xs b else 0)=
        W xs b * ((univ.filter (fun a₀ : boxFibre H M b => (2:ZMod e)^a₀.val.val+G e xs=r)).card:ℝ) := by
      rw [Erdos10.Variance.card_filter_eq_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a₀ _
      split <;> simp_all
    rw [hEq,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_left h (hW0 xs b)).trans_eq (by ring)
  have hSum : ∑ x,w x=1 := survivingBoxWeight_sum (k+1) H P a ha
  change (∑ x, if Erdos10.Variance.shift e x=r then w x else 0)≤α
  calc
    _ = ∑ xs : Fin k→Fin H,∑ b : Fin M,∑ a₀ : boxFibre H M b,
        if Erdos10.Variance.shift e (Fin.cons a₀.val xs)=r then w (Fin.cons a₀.val xs) else 0 := by
      rw [←E.sum_comp,Fintype.sum_prod_type]
      simp only [Fintype.sum_sigma,E,boxTupleEquiv,Equiv.coe_fn_mk]
    _ ≤ ∑ xs : Fin k→Fin H,∑ b : Fin M,α*∑ a₀ : boxFibre H M b,w (Fin.cons a₀.val xs) :=
      Finset.sum_le_sum (fun xs _ => Finset.sum_le_sum (fun b _ => hRow xs b))
    _ = _ := by
      simp only [←Finset.mul_sum]
      have hh : (∑ xs : Fin k→Fin H,∑ b : Fin M,∑ a₀ : boxFibre H M b,w (Fin.cons a₀.val xs))=1 := by
        rw [←E.sum_comp,Fintype.sum_prod_type] at hSum
        simpa only [Fintype.sum_sigma,E,boxTupleEquiv,Equiv.coe_fn_mk] using hSum
      rw [hh,mul_one]

end Erdos10.E1
