module
public import E1.Rosser
@[expose] public section

open Finset
open scoped BigOperators ComplexConjugate Classical
noncomputable section
namespace Erdos10.E1

private lemma add_char_ortho (n : ℕ) [NeZero n] (v : ZMod n) :
    ∑ ξ : ZMod n, Erdos10.Variance.ee n (ξ*v) = if v=0 then (n:ℂ) else 0 := by
  simp_rw [Erdos10.Variance.ee_eq_stdAddChar,mul_comm _ v]
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar n h)

/-- Parseval, in the weighted collision form used for arbitrary conditional
shift laws. No independence or equal probabilities are assumed. -/
theorem weighted_parseval {A : Type*} [Fintype A] {n : ℕ} [NeZero n]
    (w : A → ℝ) (u : A → ZMod n) :
    ∑ ξ : ZMod n, ‖∑ i : A, (w i:ℂ)*Erdos10.Variance.ee n (ξ*u i)‖^2 =
      (n:ℝ)*∑ i : A,∑ j : A, if u i=u j then w i*w j else 0 := by
  classical
  let a (ξ : ZMod n) (i : A) := (w i:ℂ)*Erdos10.Variance.ee n (ξ*u i)
  have hSq (ξ : ZMod n) : ((‖∑ i, a ξ i‖^2 : ℝ):ℂ) = (∑ i:A, a ξ i)*conj (∑ j : A,a ξ j) := by
    rw [Complex.mul_conj,Complex.sq_norm]
  change (∑ ξ : ZMod n, ‖∑ i : A,a ξ i‖^2) = _
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul]
  simp_rw [hSq,map_sum,Finset.sum_mul,Finset.mul_sum]
  have hComm : (∑ ξ : ZMod n,∑ i : A,∑ j : A,a ξ i*conj (a ξ j)) =
      ∑ i : A,∑ j : A,∑ ξ : ZMod n,a ξ i*conj (a ξ j) := by
    rw [Finset.sum_comm (s := (univ : Finset (ZMod n))) (t := (univ : Finset A))]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
  rw [hComm]
  have hPoint (i j : A) : (∑ ξ : ZMod n,a ξ i*conj (a ξ j)) = if u i=u j then (n:ℂ)*(w i:ℂ)*(w j:ℂ) else 0 := by
    have hh (ξ : ZMod n) : a ξ i*conj (a ξ j) =
        ((w i:ℂ)*(w j:ℂ))*Erdos10.Variance.ee n (ξ*(u i-u j)) := by
      unfold a
      rw [map_mul,Complex.conj_ofReal, Erdos10.Variance.ee_mul_sub]
      ring
    simp_rw [hh,←Finset.mul_sum]
    rw [add_char_ortho]
    by_cases h : u i=u j <;> simp [sub_eq_zero,h,mul_assoc,mul_left_comm,mul_comm]
  simp_rw [hPoint,Complex.ofReal_sum,apply_ite (fun x : ℝ => (x:ℂ)),Complex.ofReal_mul,Complex.ofReal_zero,Finset.mul_sum]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : u i=u j <;> simp [h]
  ring

/-- Restricting Parseval to full-support frequencies costs nothing. A uniform
bound on the largest atom gives a uniform bound on the resulting energy. -/
theorem weighted_unit_energy_le {A : Type*} [Fintype A] {n : ℕ} [NeZero n]
    (w : A→ℝ) (u : A→ZMod n) (a : ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hm : ∀ r : ZMod n, ∑ j : A,(if u j=r then w j else 0)≤a) :
    ∑ m∈(range n).filter (fun m => m.Coprime n),
      ‖∑ i : A,(w i:ℂ)*Erdos10.Variance.ee n ((m:ZMod n)*u i)‖^2 ≤ (n:ℝ)*a := by
  classical
  let S := (range n).filter (fun m => m.Coprime n)
  let F (ξ : ZMod n) := ‖∑ i : A,(w i:ℂ)*Erdos10.Variance.ee n (ξ*u i)‖^2
  have hInj : (S:Set ℕ).InjOn (fun m : ℕ => (m:ZMod n)) := by
    intro m hm j hj heq
    have he := congrArg ZMod.val heq
    simpa only [ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hm).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)] using he
  change (∑ m∈S,F (m:ZMod n))≤_
  calc
    _ ≤ ∑ ξ : ZMod n,F ξ := Finset.sum_le_sum_of_injOn (fun m : ℕ => (m:ZMod n)) hInj
      (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => by unfold F; positivity)
    _ = (n:ℝ)*∑ i : A,∑ j : A, if u i=u j then w i*w j else 0 := weighted_parseval w u
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ∑ i : A,w i*a := by
          apply Finset.sum_le_sum
          intro i _
          have hh (j : A) : (if u i=u j then w i*w j else 0)=w i*(if u j=u i then w j else 0) := by
            by_cases h : u i=u j
            · simp [h]
            · have h' : u j≠u i := Ne.symm h
              simp [h,h']
          simp_rw [hh,←Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (hm (u i)) (hw i)
        _ = _ := by rw [←Finset.sum_mul,hs,one_mul]

/-- Normalized local-density random variable for a general finite weighted
shift law, using the same units predicate and normalization as E6. -/
def weightedDens {A : Type*} [Fintype A] (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (r : ZMod (Erdos10.Variance.PP Q)) : ℝ :=
  (Erdos10.Variance.VV Q)⁻¹ * ∑ i : A,if IsUnit (r-u i) then w i else 0

private lemma weighted_shift_count (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (u : ZMod (Erdos10.Variance.PP Q)) :
    ((univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) => IsUnit (r-u))).card:ℝ) =
      (Erdos10.Variance.PP Q:ℝ)*Erdos10.Variance.VV Q := by
  let f : ZMod (Erdos10.Variance.PP Q) → ZMod (Erdos10.Variance.PP Q) := fun r => r-u
  have hEq : (univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) => IsUnit (r-u))).card =
      (univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) => IsUnit r)).card := by
    refine Finset.card_bij (fun r _ => f r) ?_ ?_ ?_
    · intro r hr; simpa [f] using hr
    · intro r _ s _ h; exact sub_left_inj.mp h
    · intro r hr
      refine ⟨r+u,?_,by simp [f]⟩
      simpa only [Finset.mem_filter,Finset.mem_univ,true_and,add_sub_cancel_right] using hr
  have h₀ : (univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) => IsUnit r)).card =
      (univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) => IsUnit r ∧ IsUnit (r+(0:ZMod (Erdos10.Variance.PP Q))))).card := by simp
  rw [hEq,h₀,Erdos10.Variance.count_pair]
  simp only [ZMod.cast_zero,ite_true,Erdos10.Variance.PP,Erdos10.Variance.VV]
  rw [Nat.cast_prod,←Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro q hq
  have hp := (Fact.out (p := ∀ q∈Q,q.Prime)) q hq
  have hq' : (q:ℝ)≠0 := by exact_mod_cast hp.ne_zero
  field_simp

private lemma weighted_count_as_sum {R : Type*} [Fintype R] (p : R→Prop) [DecidablePred p] (c : ℝ) :
    (∑ r : R, if p r then c else 0)=c*(univ.filter p).card := by
  rw [Erdos10.Variance.card_filter_eq_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : p r <;> simp [h]

/-- Unit mean for every weighted finite shift law in the shared model. -/
theorem weighted_density_mean {A : Type*} [Fintype A] (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (ho : ∀ q∈Q,q≠2) (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (hs : ∑ i,w i=1) :
    (Erdos10.Variance.PP Q:ℝ)⁻¹*∑ r,weightedDens Q w u r=1 := by
  let P := Erdos10.Variance.PP Q
  let V := Erdos10.Variance.VV Q
  have hV : V ≠ 0 := (Erdos10.Variance.VV_pos Q ho).ne'
  have hP : (P:ℝ) ≠ 0 := by exact_mod_cast Erdos10.Variance.PP_ne_zero Q
  unfold weightedDens
  rw [←Finset.mul_sum,Finset.sum_comm]
  simp_rw [weighted_count_as_sum,weighted_shift_count Q,←Finset.sum_mul,hs,one_mul]
  change (P:ℝ)⁻¹*(V⁻¹*((P:ℝ)*V))=1
  field_simp

/-- Fourier energy for a divisor, with the shared full support convention. -/
def weightedEnergy {A : Type*} [Fintype A] {N : ℕ} (w : A→ℝ) (u : A→ZMod N) (e : ℕ) : ℝ :=
  if hd : e∣N then ∑ m∈(range e).filter (fun m => m.Coprime e),
    ‖∑ i : A,(w i:ℂ)*Erdos10.Variance.ee e ((m:ZMod e)*ZMod.castHom hd (ZMod e) (u i))‖^2 else 0

private lemma weighted_corr {A : Type*} [Fintype A] {e : ℕ} [NeZero e]
    (w : A→ℝ) (u : A→ZMod e) (ξ : ZMod e) :
    (∑ i : A,∑ j : A, (w i:ℂ)*(w j:ℂ)*Erdos10.Variance.ee e (ξ*(u i-u j))) =
      ((‖∑ i : A,(w i:ℂ)*Erdos10.Variance.ee e (ξ*u i)‖^2:ℝ):ℂ) := by
  rw [Complex.sq_norm,←Complex.mul_conj]
  simp_rw [map_sum,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,Complex.conj_ofReal,Erdos10.Variance.ee_mul_sub]
  ring

/-- Theorem V extends from uniform exponents to any finite weighted law of
shifts. This is the per-head law required by the odd-core argument. -/
theorem weighted_variance_identity {A : Type*} [Fintype A] (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (ho : ∀ q∈Q,q≠2) (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (hs : ∑ i,w i=1) :
    (Erdos10.Variance.PP Q:ℝ)⁻¹*(∑ r,weightedDens Q w u r^2)-1 =
      ∑ e∈(Erdos10.Variance.PP Q).divisors.filter (1<·),Erdos10.Variance.cc e*weightedEnergy w u e := by
  let P := Erdos10.Variance.PP Q
  let V := Erdos10.Variance.VV Q
  let A₁ (r : ZMod P) (i : A) := if IsUnit (r-u i) then w i else 0
  have hDouble (r : ZMod P) : (∑ i : A,A₁ r i)^2 =
      ∑ i : A,∑ j : A,if IsUnit (r-u i) ∧ IsUnit (r-u j) then w i*w j else 0 := by
    rw [pow_two,Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : IsUnit (r-u i) <;> by_cases h' : IsUnit (r-u j) <;> simp [A₁,h,h']
  have hSq : (P:ℝ)⁻¹*(∑ r,weightedDens Q w u r^2) =
      ∑ i : A,∑ j : A, (w i*w j) * ((P:ℝ)⁻¹*V⁻¹^2*
        ((Finset.univ.filter (fun r : ZMod P => IsUnit r ∧ IsUnit (r+(u i-u j)))).card:ℝ)) := by
    change (P:ℝ)⁻¹*(∑ r : ZMod P,(V⁻¹*(∑ i,A₁ r i))^2)=_
    simp only [mul_pow,hDouble,←Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [←Finset.mul_sum]
    rw [weighted_count_as_sum,Erdos10.Variance.card_shifted_pair Q]
    ring
  have hAll : (P:ℝ)⁻¹*(∑ r,weightedDens Q w u r^2)=
      ∑ e∈P.divisors,Erdos10.Variance.cc e*weightedEnergy w u e := by
    apply Complex.ofReal_injective
    rw [hSq]
    have hPair (i j : A) : (((w i*w j) * ((P:ℝ)⁻¹*V⁻¹^2*
          ((Finset.univ.filter (fun r : ZMod P => IsUnit r ∧ IsUnit (r+(u i-u j)))).card:ℝ)):ℝ):ℂ) =
        ((w i:ℂ)*(w j:ℂ)) * ∑ e∈P.divisors,(Erdos10.Variance.cc e:ℂ)*
          Erdos10.Variance.sumUnits e (fun ξ => Erdos10.Variance.ee e (ξ*((u i-u j).cast : ZMod e))) := by
      rw [Complex.ofReal_mul,Erdos10.Variance.pair_identity Q ho,Complex.ofReal_mul]
    simp only [Complex.ofReal_sum,hPair]
    simp only [Erdos10.Variance.sumUnits,Finset.mul_sum]
    have hComm (f : A→A→ℕ→ℕ→ℂ) :
        (∑ i : A,∑ j : A,∑ e∈P.divisors,∑ m∈(range e).filter (fun m => m.Coprime e),f i j e m) =
        ∑ e∈P.divisors,∑ m∈(range e).filter (fun m => m.Coprime e),∑ i:A,∑ j:A,f i j e m := by
      calc
        _ = ∑ i : A,∑ e∈P.divisors,∑ j:A,∑ m∈(range e).filter (fun m => m.Coprime e),f i j e m :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ i : A,∑ e∈P.divisors,∑ m∈(range e).filter (fun m => m.Coprime e),∑ j:A,f i j e m :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ e∈P.divisors,∑ i:A,∑ m∈(range e).filter (fun m => m.Coprime e),∑ j:A,f i j e m := Finset.sum_comm
        _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hComm]
    apply Finset.sum_congr rfl
    intro e he
    have hd := Nat.dvd_of_mem_divisors he
    have : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
    change e∣Erdos10.Variance.PP Q at hd
    rw [Complex.ofReal_mul,weightedEnergy,dite_eq_left hd,Complex.ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [←weighted_corr w (fun i => ZMod.castHom hd (ZMod e) (u i)) (m:ZMod e)]
    simp only [Finset.mul_sum,ZMod.cast_sub hd,ZMod.castHom_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hAll,←Finset.sum_filter_add_sum_filter_not _ (fun e => 1<e)]
  have hOne : P.divisors.filter (fun e => ¬1<e)={1} := by
    ext e
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton, not_lt]
    constructor
    · rintro ⟨⟨hd,hP⟩,he⟩
      have h := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hP)
      omega
    · rintro rfl; exact ⟨⟨one_dvd _,Erdos10.Variance.PP_ne_zero Q⟩,le_rfl⟩
  have hTerm : Erdos10.Variance.cc 1*weightedEnergy w u 1=1 := by
    rw [weightedEnergy,dite_eq_left (one_dvd (Erdos10.Variance.PP Q))]
    have hFin : (Finset.range 1).filter (fun m => Nat.Coprime m 1) = ({0}:Finset ℕ) := by decide +kernel
    rw [hFin,Finset.sum_singleton]
    simp only [Erdos10.Variance.cc,Nat.primeFactors_one,Finset.prod_empty,one_mul,
      Nat.cast_zero,zero_mul,Erdos10.Variance.ee_eq_stdAddChar,AddChar.map_zero_eq_one,mul_one]
    rw [←Complex.ofReal_sum,hs]
    norm_num
  rw [hOne,Finset.sum_singleton,hTerm]
  ring

open scoped BigOperators

/-- Bound the weighted density variance by the true Romanoff tail, given
pointwise marginal atom bounds for the concrete finite law. -/
theorem weighted_variance_le_romanoff (hm : MertensReciprocal) (hl : MertensLogPrime)
    {A : Type*} [Fintype A] (Y : ℕ) (hY : 8≤Y) (Q : Finset ℕ)
    (hQ : ∀ q∈Q,TailPrime Y q) [Fact (∀ q∈Q,q.Prime)]
    (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (hAtom : ∀ e ∈ (Erdos10.Variance.PP Q).divisors.filter (1<·),
      ∀ r : ZMod e, (∑ i : A, if (u i).cast = r then w i else 0) ≤ 1/(reducedOrder Y e.primeFactors:ℝ)) :
    (Erdos10.Variance.PP Q:ℝ)⁻¹*(∑ r,weightedDens Q w u r^2)-1 ≤ romanoff Y := by
  let P := Erdos10.Variance.PP Q
  let S := Q.powerset.erase ∅
  let prod := Erdos10.Variance.PP
  have hPrime (q : ℕ) (hq : q∈Q) : q.Prime := (hQ q hq).1
  have hOdd (q : ℕ) (hq : q∈Q) : q≠2 := (hQ q hq).2.1.ne'
  have hProd (t : Finset ℕ) (ht : t∈Q.powerset) : (1 < prod t ↔ t.Nonempty) := by
    constructor
    · intro hne
      by_contra! h0
      simp [prod,h0] at hne
    · rintro ⟨q,hq⟩
      have hSub := Finset.mem_powerset.mp ht
      have hpos : 0 < prod t := Finset.prod_pos fun p hp => (hPrime p (hSub hp)).pos
      have hh : q≤prod t := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hq)
      exact (show 1<q by have := (hQ q (hSub hq)).2.1; omega).trans_le hh
  have hDiv : (Erdos10.Variance.PP Q).divisors.filter (1<·) = S.image prod := by
    rw [Erdos10.Variance.divisors_eq Q]
    ext e
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨t,ht,ht'⟩,he⟩
      have hh : 1 < prod t := by change 1 < ∏ q∈t,q; rw [ht']; exact he
      exact ⟨t,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ((hProd t ht).mp hh),ht⟩,ht'⟩
    · rintro ⟨t,ht,ht'⟩
      obtain ⟨htne,htP⟩ := Finset.mem_erase.mp ht
      exact ⟨⟨t,htP,ht'⟩,ht' ▸ (hProd t htP).mpr (Finset.nonempty_iff_ne_empty.mpr htne)⟩
  rw [weighted_variance_identity Q hOdd w u hs,hDiv,
    Finset.sum_image (fun x hx y hy he => Erdos10.Variance.prod_injOn Q (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 he)]
  have hSummable : Summable (RomanoffTerm Y) := by
    obtain ⟨C,_,h⟩ := (fixed_SY hm hl).1
    exact (h Y hY).1
  refine (Finset.sum_le_sum (fun t ht => ?_)).trans (hSummable.sum_le_tsum S (fun e _ => romanoffTerm_nonneg Y e))
  let e := prod t
  obtain ⟨hne,hP⟩ := Finset.mem_erase.mp ht
  have htSub := Finset.mem_powerset.mp hP
  have hOut : e ∈ (Erdos10.Variance.PP Q).divisors.filter (1<·) := by rw [hDiv]; exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hT : 1<e := (Finset.mem_filter.mp hOut).2
  have : NeZero e := ⟨by omega⟩
  have hgood : t.Nonempty ∧ ∀ q∈t,TailPrime Y q := ⟨Finset.nonempty_iff_ne_empty.mpr hne,fun q h => hQ q (htSub h)⟩
  have hf : e.primeFactors=t := prod_primeFactors_eq_of_primes t (fun q h => hPrime q (htSub h))
  have ha : 0≤(1/(reducedOrder Y t:ℝ)) := by positivity
  have hd : e∣Erdos10.Variance.PP Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hOut).1
  have hB := weighted_unit_energy_le w (fun i => ZMod.castHom hd (ZMod e) (u i)) (1/(reducedOrder Y t:ℝ))
    hw hs (fun r => by
      have h := hAtom e hOut r
      rw [hf] at h
      refine le_trans (le_of_eq ?_) h
      apply Finset.sum_congr rfl
      intro i _
      rw [ZMod.castHom_apply])
  have hCC := weight_cc_le e (fun q h => (hgood.2 q (hf ▸ h)).2.1) (by rw [hf])
  have hW : Erdos10.Variance.ww e=divisorWeight t := by
    unfold Erdos10.Variance.ww divisorWeight primeWeight
    rw [hf]
    simp [one_div]
  have hC : 0≤Erdos10.Variance.cc e := by unfold Erdos10.Variance.cc; positivity
  change Erdos10.Variance.cc e*weightedEnergy w u e ≤ RomanoffTerm Y t
  rw [weightedEnergy,dite_eq_left hd,RomanoffTerm,ite_eq_left hgood]
  calc
    _ ≤ Erdos10.Variance.cc e*((e:ℝ)*(1/(reducedOrder Y t:ℝ))) := mul_le_mul_of_nonneg_left hB hC
    _ ≤ _ := by
      have h := div_le_div_of_nonneg_right (hCC.trans_eq hW) (show 0 ≤ (reducedOrder Y t:ℝ) by positivity)
      convert h using 1; ring

/-- Exact finite Fourier majorant for arbitrary per-divisor atom bounds.
Useful when a finite box adds a uniform error to the orbit atom estimate. -/
theorem weighted_variance_le_atoms {A : Type*} [Fintype A] (Q : Finset ℕ)
    (hQ : ∀ q∈Q,q.Prime∧2<q) [Fact (∀ q∈Q,q.Prime)]
    (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (a : Finset ℕ→ℝ) (ha : ∀ t,0≤a t)
    (hAtom : ∀ e ∈ (Erdos10.Variance.PP Q).divisors.filter (1<·),
      ∀ r : ZMod e, (∑ i : A, if (u i).cast = r then w i else 0) ≤ a e.primeFactors) :
    (Erdos10.Variance.PP Q:ℝ)⁻¹*(∑ r,weightedDens Q w u r^2)-1 ≤
      ∑ t∈Q.powerset.erase ∅,divisorWeight t*a t := by
  let P := Erdos10.Variance.PP Q
  let S := Q.powerset.erase ∅
  let prod := Erdos10.Variance.PP
  have hPrime (q : ℕ) (hq : q∈Q) : q.Prime := (hQ q hq).1
  have hOdd (q : ℕ) (hq : q∈Q) : q≠2 := (hQ q hq).2.ne'
  have hProd (t : Finset ℕ) (ht : t∈Q.powerset) : (1 < prod t ↔ t.Nonempty) := by
    constructor
    · intro hne
      by_contra! h0
      simp [prod,h0] at hne
    · rintro ⟨q,hq⟩
      have hSub := Finset.mem_powerset.mp ht
      have hpos : 0 < prod t := Finset.prod_pos fun p hp => (hPrime p (hSub hp)).pos
      have hh : q≤prod t := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hq)
      exact (show 1<q by have := (hQ q (hSub hq)).2; omega).trans_le hh
  have hDiv : (Erdos10.Variance.PP Q).divisors.filter (1<·) = S.image prod := by
    rw [Erdos10.Variance.divisors_eq Q]
    ext e
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨t,ht,ht'⟩,he⟩
      have hh : 1 < prod t := by change 1 < ∏ q∈t,q; rw [ht']; exact he
      exact ⟨t,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ((hProd t ht).mp hh),ht⟩,ht'⟩
    · rintro ⟨t,ht,ht'⟩
      obtain ⟨htne,htP⟩ := Finset.mem_erase.mp ht
      exact ⟨⟨t,htP,ht'⟩,ht' ▸ (hProd t htP).mpr (Finset.nonempty_iff_ne_empty.mpr htne)⟩
  rw [weighted_variance_identity Q hOdd w u hs,hDiv,
    Finset.sum_image (fun x hx y hy he => Erdos10.Variance.prod_injOn Q (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 he)]
  apply Finset.sum_le_sum
  intro t ht
  let e := prod t
  obtain ⟨hne,hP⟩ := Finset.mem_erase.mp ht
  have htSub := Finset.mem_powerset.mp hP
  have hOut : e ∈ (Erdos10.Variance.PP Q).divisors.filter (1<·) := by rw [hDiv]; exact Finset.mem_image.mpr ⟨t,ht,rfl⟩
  have hT : 1<e := (Finset.mem_filter.mp hOut).2
  have : NeZero e := ⟨by omega⟩
  have hf : e.primeFactors=t := prod_primeFactors_eq_of_primes t (fun q h => hPrime q (htSub h))
  have hd : e∣Erdos10.Variance.PP Q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hOut).1
  have hB := weighted_unit_energy_le w (fun i => ZMod.castHom hd (ZMod e) (u i)) (a t)
    hw hs (fun r => by
      have h := hAtom e hOut r
      rw [hf] at h
      refine le_trans (le_of_eq ?_) h
      apply Finset.sum_congr rfl
      intro i _
      rw [ZMod.castHom_apply])
  have hCC := weight_cc_le e (fun q h => (hQ q (htSub (hf ▸ h))).2) (by rw [hf])
  have hW : Erdos10.Variance.ww e=divisorWeight t := by
    unfold Erdos10.Variance.ww divisorWeight primeWeight
    rw [hf]
    simp [one_div]
  have hC : 0≤Erdos10.Variance.cc e := by unfold Erdos10.Variance.cc; positivity
  change Erdos10.Variance.cc e*weightedEnergy w u e ≤ divisorWeight t*a t
  rw [weightedEnergy,dite_eq_left hd]
  calc
    _ ≤ Erdos10.Variance.cc e*((e:ℝ)*a t) := mul_le_mul_of_nonneg_left hB hC
    _ = (Erdos10.Variance.cc e*(e:ℝ))*a t := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hCC.trans_eq hW) (ha t)

end Erdos10.E1
