module
public import E1.Local
public import E6.Variance
@[expose] public section

open Finset Filter Topology
open scoped BigOperators ComplexConjugate
noncomputable section
namespace Erdos10.E1

private lemma fin_char_sum (N : ℕ) [NeZero N] (x : ZMod N) :
    ∑ ξ : ZMod N, Erdos10.Variance.ee N (ξ*x) = if x=0 then (N:ℂ) else 0 := by
  simp_rw [Erdos10.Variance.ee_eq_stdAddChar,mul_comm _ x]
  split_ifs with h
  · simp [h,ZMod.card]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar N h)

/-- Unnormalized Parseval for any injective list of residues, here proved by
additive-character orthogonality. -/
theorem parseval_injective_phases {N T : ℕ} [NeZero N] (u : Fin T → ZMod N) (hu : Function.Injective u) :
    ∑ ξ : ZMod N, ‖∑ i : Fin T, Erdos10.Variance.ee N (ξ*u i)‖^2 = (N:ℝ)*T := by
  let a (ξ : ZMod N) (i : Fin T) := Erdos10.Variance.ee N (ξ*u i)
  have hSq (ξ : ZMod N) : ((‖∑ i, a ξ i‖^2 : ℝ):ℂ) = (∑ i:Fin T, a ξ i)*conj (∑ j : Fin T,a ξ j) := by
    rw [Complex.mul_conj,Complex.sq_norm]
  have hExpand : (∑ ξ : ZMod N, (‖∑ i : Fin T,a ξ i‖^2:ℝ):ℝ) = (N:ℝ)*T := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum,Complex.ofReal_mul]
    simp_rw [hSq,map_sum,Finset.sum_mul,Finset.mul_sum]
    have hComm : (∑ ξ : ZMod N,∑ i : Fin T,∑ j : Fin T,a ξ i*conj (a ξ j)) =
        ∑ i : Fin T, ∑ j : Fin T, ∑ ξ : ZMod N, a ξ i*conj (a ξ j) := by
      rw [Finset.sum_comm (s := (univ : Finset (ZMod N))) (t := (univ : Finset (Fin T)))]
      apply Finset.sum_congr rfl
      intro i _
      exact Finset.sum_comm
    rw [hComm]
    have hPoint (i j : Fin T) : (∑ ξ : ZMod N,a ξ i*conj (a ξ j)) = if i=j then (N:ℂ) else 0 := by
      unfold a
      simp_rw [←Erdos10.Variance.ee_mul_sub]
      rw [fin_char_sum]
      simp [sub_eq_zero,hu.eq_iff]
    simp_rw [hPoint]
    simp [Finset.sum_ite_eq,mul_comm]
  exact hExpand

lemma odd_two_unit {N : ℕ} (hN : Odd N) : IsUnit (2:ZMod N) := by
  rw [←Nat.cast_two,ZMod.isUnit_iff_coprime,Nat.prime_two.coprime_iff_not_dvd]
  obtain ⟨m,hm⟩ := hN
  omega

/-- Exact order is a positive return time for two in an odd residue ring. -/
lemma odd_order_positive {N : ℕ} (hN : Odd N) : 0<orderOf (2:ZMod N) := by
  have hN0 : NeZero N := ⟨by obtain ⟨m,hm⟩ := hN; omega⟩
  obtain ⟨u,hu⟩ := odd_two_unit hN
  rw [←hu,orderOf_units]
  exact orderOf_pos u

/-- Parseval for the normalized complete doubling orbit in E6's model. -/
theorem phi_parseval {N : ℕ} [NeZero N] (hN : Odd N) :
    ∑ ξ : ZMod N, ‖Erdos10.Variance.phi N ξ‖^2 = (N:ℝ)/(Erdos10.Variance.ordTwo N:ℝ) := by
  let T := Erdos10.Variance.ordTwo N
  let u (i : Fin T) : ZMod N := (2:ZMod N)^i.val
  have hT : 0<T := odd_order_positive hN
  have hInj : Function.Injective u := by
    intro i j h
    apply Fin.ext
    have hEq : (2:ZMod N)^i.val=(2:ZMod N)^j.val := h
    obtain ⟨v,hv⟩ := odd_two_unit hN
    have he : v^i.val=v^j.val := by
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val,hv] using hEq
    have hm := pow_inj_mod.mp he
    rw [←orderOf_units,hv] at hm
    exact (Nat.mod_eq_of_lt i.isLt).symm.trans (hm.trans (Nat.mod_eq_of_lt j.isLt))
  have hh := parseval_injective_phases u hInj
  have hT0 : 0<(T:ℝ) := by exact_mod_cast hT
  have hPhi (ξ : ZMod N) : ‖Erdos10.Variance.phi N ξ‖^2 = (T:ℝ)⁻¹ ^2 *
      ‖∑ i : Fin T, Erdos10.Variance.ee N (ξ*u i)‖^2 := by
    unfold Erdos10.Variance.phi
    rw [norm_mul,norm_inv,Complex.norm_natCast,mul_pow]
    congr 3
    exact (Fin.sum_univ_eq_sum_range (fun j => Erdos10.Variance.ee N (ξ*(2:ZMod N)^j)) T).symm
  simp_rw [hPhi]
  rw [←Finset.mul_sum,hh]
  change ((T:ℝ)⁻¹)^2*((N:ℝ)*(T:ℝ))=(N:ℝ)/(T:ℝ)
  field_simp

/-- Exact Fourier coefficient bound for E6's `phi`, including the stronger
constant from `doubling_fourier_strong`. -/
theorem phi_gap {N : ℕ} [NeZero N] (hN : Odd N) (ξ : ZMod N) (hξ : ξ≠0) :
    ‖Erdos10.Variance.phi N ξ‖ ≤ 1-(1/2:ℝ)/(Erdos10.Variance.ordTwo N:ℝ) := by
  unfold Erdos10.Variance.phi Erdos10.Variance.ordTwo
  simp_rw [Erdos10.Variance.ee_eq_stdAddChar,mul_comm ξ]
  rw [mul_comm,←div_eq_mul_inv]
  exact doubling_fourier_strong (odd_order_positive hN) hξ (by rw [pow_orderOf_eq_one,one_mul])

open scoped BigOperators

/-- Dyadic grouping with nonnegative monotone shell damping. Uses the exact
classification of prime-factor sets already proved for the Romanoff sum. -/
theorem weighted_romanoff_finite_le_shells (Y : ℕ) (I : Finset (Finset ℕ))
    (f : ℕ → ℝ) (hf : Monotone f) (h0 : ∀ n, 0≤f n) :
    let good := I.filter (fun e => e.Nonempty ∧ ∀ q∈e, TailPrime Y q)
    let bins := good.image (fun e => Nat.log 2 (reducedOrder Y e)-1)
    ∑ e∈I, RomanoffTerm Y e * f (reducedOrder Y e) ≤ ∑ b∈bins,
      (Real.exp (shortPrimeWeight Y (2^(b+2)))-1)/(2:ℝ)^(b+1)*f (2^(b+2)) := by
  classical
  let good := I.filter (fun e => e.Nonempty ∧ ∀ q∈e, TailPrime Y q)
  let idx (e : Finset ℕ) := Nat.log 2 (reducedOrder Y e)-1
  let bins := good.image idx
  let shell (b : ℕ) := (Real.exp (shortPrimeWeight Y (2^(b+2)))-1)/(2:ℝ)^(b+1)
  change (∑ e∈I,RomanoffTerm Y e*f (reducedOrder Y e))≤∑ b∈bins,shell b*f (2^(b+2))
  have hG : (∑ e∈I,RomanoffTerm Y e*f (reducedOrder Y e)) = ∑ e∈good,RomanoffTerm Y e*f (reducedOrder Y e) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro e he h
    have h' : ¬(e.Nonempty ∧ ∀ q∈e,TailPrime Y q) := fun hh => h (Finset.mem_filter.mpr ⟨he,hh⟩)
    simp [RomanoffTerm,h']
  rw [hG,←Finset.sum_fiberwise_of_maps_to (g := idx) (t := bins) (fun e he => Finset.mem_image.mpr ⟨e,he,rfl⟩)]
  apply Finset.sum_le_sum
  intro b hb
  let G := good.filter (fun e => idx e=b)
  have heq : G.filter (fun e => e.Nonempty ∧ ∀ q∈e,TailPrime Y q) = G := by
    apply Finset.filter_true_of_mem
    intro e he
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
  have hBin : G.image idx⊆{b} := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_singleton.mpr (Finset.mem_filter.mp he).2
  have hShell : ∑ e∈G,RomanoffTerm Y e ≤ shell b := by
    have h := romanoff_finite_le_shells Y G
    dsimp only at h
    rw [heq] at h
    change (∑ e∈G,RomanoffTerm Y e) ≤ ∑ b∈G.image idx,shell b at h
    refine h.trans ?_
    rw [←Finset.sum_singleton (f := shell) (a := b)]
    apply Finset.sum_le_sum_of_subset_of_nonneg hBin
    intro i _ _
    have h' : 1 ≤ Real.exp (shortPrimeWeight Y (2^(i+2))) := by
      simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (shortPrimeWeight_nonneg Y (2^(i+2)))
    exact div_nonneg (by linarith) (by positivity)
  change (∑ e∈G,RomanoffTerm Y e*f (reducedOrder Y e))≤_
  calc
    _ ≤ ∑ e∈G,RomanoffTerm Y e*f (2^(b+2)) := by
      apply Finset.sum_le_sum
      intro e he
      have hgood := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
      have hh := reducedOrder_ge_two hgood.1 hgood.2
      have hEq := (Finset.mem_filter.mp he).2
      have hLog : 1≤Nat.log 2 (reducedOrder Y e) := (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by simpa using hh)
      change Nat.log 2 (reducedOrder Y e)-1=b at hEq
      have hlt : reducedOrder Y e < 2^(b+2) := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp (by omega)
      exact mul_le_mul_of_nonneg_left (hf hlt.le) (romanoffTerm_nonneg _ _)
    _ = (∑ e∈G,RomanoffTerm Y e)*f (2^(b+2)) := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hShell (h0 _)

lemma weight_cc_le (e : ℕ) (hs : ∀ q∈e.primeFactors, 2<q) (he : ∏ q∈e.primeFactors,q=e) :
    Erdos10.Variance.cc e*(e:ℝ) ≤ Erdos10.Variance.ww e := by
  unfold Erdos10.Variance.cc Erdos10.Variance.ww
  have hn : (e:ℝ)=∏ q∈e.primeFactors,(q:ℝ) := by rw [←Nat.cast_prod,he]
  conv_lhs => rw [hn, ←Finset.prod_mul_distrib]
  apply Finset.prod_le_prod₀
  · intro _ _; positivity
  · intro q hq
    have hq2 : (2:ℝ)<q := by exact_mod_cast hs q hq
    have h1 : (q:ℝ)-1>0 := by linarith
    have h2 : (q:ℝ)-2>0 := by linarith
    field_simp [h1.ne',h2.ne']
    nlinarith

lemma prod_primeFactors_eq_of_primes (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime) :
    (∏ q∈Q,q).primeFactors=Q := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a Q ha ih =>
      have hp := hQ a (Finset.mem_insert_self ..)
      have h' (q : ℕ) (hq : q∈Q) := hQ q (Finset.mem_insert_of_mem hq)
      have hne : (∏ q∈Q,q)≠0 := (Finset.prod_pos fun q hq => (h' q hq).pos).ne'
      rw [Finset.prod_insert ha,Nat.primeFactors_mul hp.ne_zero hne,hp.primeFactors,ih h',Finset.singleton_union]

private lemma prod_odd_of_primes (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q) : Odd (∏q∈Q,q) := by
  induction Q using Finset.induction_on with
  | empty => simp
  | insert a Q ha ih =>
      rw [Finset.prod_insert ha]
      have h := hQ a (Finset.mem_insert_self a Q)
      exact (h.1.odd_of_ne_two (by have := h.2; omega)).mul (ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq)))

private lemma tailOne_iff (q : ℕ) : TailPrime 1 q ↔ q.Prime ∧ 2<q := by
  have hM : headPeriod 1=1 := by decide
  unfold TailPrime
  rw [hM,Nat.dvd_one]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  intro ho
  have he := (@orderOf_eq_one_iff (ZMod q) _ 2).mp ho
  have hq : 2<q := h.2
  have hl := congrArg ZMod.val he
  rw [←Nat.cast_two,←Nat.cast_one,ZMod.val_natCast_of_lt hq,ZMod.val_natCast_of_lt (by omega)] at hl
  omega

private lemma tailOrderOne (q : ℕ) : tailOrder 1 q=ordTwo q := by
  unfold tailOrder ordTwo
  have hM : headPeriod 1=1 := by decide
  rw [hM,pow_one]

private lemma ord_prod_eq_reduced (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime) :
    Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q) = reducedOrder 1 Q := by
  have : Fact (∀ q∈Q,q.Prime) := ⟨hQ⟩
  unfold Erdos10.Variance.ordTwo reducedOrder
  rw [show tailOrder 1=ordTwo from funext tailOrderOne]
  let c := Erdos10.Variance.crt Q
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply c.injective
    simp only [map_pow,map_ofNat,map_one,Pi.pow_def,Pi.one_def]
    funext q
    exact (orderOf_dvd_iff_pow_eq_one).mp (Finset.dvd_lcm q.2)
  · apply Finset.lcm_dvd
    intro q hq
    apply orderOf_dvd_of_pow_eq_one
    have h := congrArg (fun r : ZMod (Erdos10.Variance.PP Q) => c r ⟨q,hq⟩)
      (pow_orderOf_eq_one (2:ZMod (Erdos10.Variance.PP Q)))
    change c ((2:ZMod (Erdos10.Variance.PP Q))^orderOf (2:ZMod (Erdos10.Variance.PP Q))) ⟨q,hq⟩ = c 1 ⟨q,hq⟩ at h
    simp only [map_pow,map_ofNat,map_one,Pi.pow_apply,Pi.one_apply] at h
    exact h

/-- Exactly the nonnegative `e`-summand in Theorem V; the filter is full
support (`gcd(m,e)=1`). -/
def deltaTerm (k e : ℕ) : ℝ := Erdos10.Variance.cc e *
  ∑ m∈(Finset.range e).filter (fun m => Nat.Coprime m e), ‖Erdos10.Variance.phi e (m:ZMod e)‖^(2*k)

private def damp (k T : ℕ) : ℝ := if T=0 then 0 else (1-(1/2:ℝ)/(T:ℝ))^(2*(k-1))

private lemma damp_nonneg (k T : ℕ) : 0≤damp k T := by
  unfold damp
  split
  · exact le_rfl
  · rw [pow_mul]
    positivity

private lemma damp_mono (k : ℕ) : Monotone (damp k) := by
  intro a b hab
  by_cases h : a=0
  · simpa [damp,h] using damp_nonneg k b
  have hb : b≠0 := by omega
  simp only [damp,ite_eq_right h,ite_eq_right hb]
  have ha0 : (0:ℝ)<a := by exact_mod_cast (Nat.pos_of_ne_zero h)
  have haa : (1:ℝ)≤a := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  have hab' : (a:ℝ)≤b := by exact_mod_cast hab
  have hfrac : (1/2:ℝ)/(b:ℝ)≤(1/2:ℝ)/(a:ℝ) := div_le_div_of_nonneg_left (by norm_num) ha0 hab'
  have hbase : 0≤1-(1/2:ℝ)/(a:ℝ) := sub_nonneg.mpr ((div_le_one ha0).mpr (by linarith))
  exact pow_le_pow_left₀ hbase (sub_le_sub_left hfrac 1) _

private lemma varianceTerm_le_weighted (k : ℕ) (hk : 1≤k) (Q : Finset ℕ) (hne : Q.Nonempty)
    (hQ : ∀ q∈Q,q.Prime ∧ 2<q) :
    deltaTerm k (Erdos10.Variance.PP Q) ≤ RomanoffTerm 1 Q * damp k (reducedOrder 1 Q) := by
  let e := Erdos10.Variance.PP Q
  let T := Erdos10.Variance.ordTwo e
  have hOdd : Odd e := prod_odd_of_primes Q hQ
  have he : 1<e := by
    obtain ⟨q,hq⟩ := hne
    have hdiv : q∣e := Finset.dvd_prod_of_mem _ hq
    have hPos : 0<e := Finset.prod_pos fun w hw => (hQ w hw).1.pos
    have hle := Nat.le_of_dvd hPos hdiv
    have h := (hQ q hq).2
    omega
  have : NeZero e := ⟨by omega⟩
  have hOrder : T=reducedOrder 1 Q := ord_prod_eq_reduced Q (fun q hq => (hQ q hq).1)
  have hT : 0<T := odd_order_positive hOdd
  have hTa : (1:ℝ)≤T := by exact_mod_cast hT
  have hTail : ∀ q∈Q,TailPrime 1 q := fun q hq => (tailOne_iff q).mpr (hQ q hq)
  have heQ : e.primeFactors=Q := prod_primeFactors_eq_of_primes Q fun q hq => (hQ q hq).1
  have hCC : 0≤Erdos10.Variance.cc e := by unfold Erdos10.Variance.cc; positivity
  let S := (Finset.range e).filter (fun m => m.Coprime e)
  let u (m : ℕ) := ‖Erdos10.Variance.phi e (m:ZMod e)‖
  have hΦ (m : ℕ) (hm : m∈S) : u m^(2*k) ≤ u m^2*damp k T := by
    obtain ⟨hR,hC⟩ := Finset.mem_filter.mp hm
    have hlt := Finset.mem_range.mp hR
    have hn : (m:ZMod e)≠0 := by
      intro hz
      have hh := congrArg ZMod.val hz
      rw [ZMod.val_natCast_of_lt hlt,ZMod.val_zero] at hh
      subst m
      have hE : e=1 := by simpa using hC
      omega
    have hφ := phi_gap hOdd (m:ZMod e) hn
    have hp := pow_le_pow_left₀ (show 0≤u m by unfold u; positivity) hφ (2*(k-1))
    have heq : 2*k = 2+2*(k-1) := by omega
    rw [heq,pow_add,damp,ite_eq_right hT.ne']
    exact mul_le_mul_of_nonneg_left hp (by positivity)
  have hInject : (S:Set ℕ).InjOn (fun m : ℕ => (m:ZMod e)) := by
    intro m hm m' hm' h
    have hp := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
    have hp' := Finset.mem_range.mp (Finset.mem_filter.mp hm').1
    have h' := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt hp,ZMod.val_natCast_of_lt hp'] using h'
  have hParse : (∑ m∈S,u m^2) ≤ (e:ℝ)/(T:ℝ) := by
    rw [←phi_parseval hOdd]
    exact Finset.sum_le_sum_of_injOn (fun m : ℕ => (m:ZMod e)) hInject
      (fun _ _ => Finset.mem_univ _) (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  have hW : Erdos10.Variance.ww e=divisorWeight Q := by
    unfold Erdos10.Variance.ww divisorWeight primeWeight
    rw [heQ]
    simp [one_div]
  have hC := weight_cc_le e (fun q hq => (hQ q (heQ ▸ hq)).2) (by rw [heQ])
  change Erdos10.Variance.cc e*(∑ m∈S,u m^(2*k)) ≤ _
  calc
    _ ≤ Erdos10.Variance.cc e*(∑ m∈S,u m^2*damp k T) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hΦ) hCC
    _ ≤ Erdos10.Variance.cc e*((e:ℝ)/(T:ℝ)*damp k T) := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hParse (damp_nonneg k T)) hCC
    _ = (Erdos10.Variance.cc e*(e:ℝ))/(T:ℝ)*damp k T := by ring
    _ ≤ _ := by
      have hh : Q.Nonempty ∧ ∀ q∈Q,TailPrime 1 q := ⟨hne,hTail⟩
      simp only [RomanoffTerm,ite_eq_left hh,←hOrder]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hC.trans_eq hW) (by positivity)) (damp_nonneg k T)

/-- The sole explicit analytic envelope premise used below. It is the
G2 EFFECTIVITY §3 bound after exponentiation, with the two small cutoffs
kept distinct. The uniform numeric summation is not assumed. -/
def ExplicitOrderEnvelope : Prop := ∀ b : ℕ,
  Real.exp (shortPrimeWeight 1 (2^(b+2)))-1 ≤ explicitEnvelope b

/-- Uniform finite subsum bound on the exact right-hand side of Theorem V,
conditional only on the explicit prime-envelope estimates. -/
theorem delta_finite_le_57 (hEnv : ExplicitOrderEnvelope) {k : ℕ} (hk : 10≤k)
    (I : Finset (Finset ℕ)) (hI : ∀ Q∈I,Q.Nonempty ∧ ∀ q∈Q,q.Prime ∧ 2<q) :
    ∑ Q∈I,deltaTerm k (Erdos10.Variance.PP Q) ≤ 57*Real.log k/(k:ℝ) := by
  have hT := weighted_romanoff_finite_le_shells 1 I (damp k) (damp_mono k) (damp_nonneg k)
  have hsum := Finset.sum_le_sum (fun Q hQ => varianceTerm_le_weighted k (by omega) Q (hI Q hQ).1 (hI Q hQ).2)
  refine hsum.trans (hT.trans ?_)
  let B := (I.filter (fun e => e.Nonempty ∧ ∀ q∈e,TailPrime 1 q)).image (fun e => Nat.log 2 (reducedOrder 1 e)-1)
  have hPoint (b : ℕ) : (Real.exp (shortPrimeWeight 1 (2^(b+2)))-1)/(2:ℝ)^(b+1)*damp k (2^(b+2)) ≤ fourierSeries k b := by
    unfold damp fourierSeries
    have hp : (2:ℕ)^(b+2)≠0 := by positivity
    rw [ite_eq_right hp,Nat.cast_pow,Nat.cast_two,
      show (1/2:ℝ)/2^(b+2)=1/2^(b+3) by rw [show b+3=b+2+1 by omega,pow_succ]; ring]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hEnv b) (by positivity)) (by
      rw [pow_mul]; positivity)
  refine (Finset.sum_le_sum (fun b _ => hPoint b)).trans ?_
  have hBound := (series_summable k).sum_le_tsum B (fun b _ => series_nonneg k b)
  exact hBound.trans (fourier_series_le_57 hk)

def deltaFactorTerm (k : ℕ) (Q : Finset ℕ) : ℝ :=
  if Q.Nonempty ∧ ∀ q∈Q,q.Prime ∧ 2<q then deltaTerm k (Erdos10.Variance.PP Q) else 0

/-- Global variance constant in the paper: the E6 summands over all nonempty
finite odd-prime factor sets, equivalently over odd squarefree moduli > 1. -/
def delta (k : ℕ) : ℝ := ∑' Q : Finset ℕ, deltaFactorTerm k Q

private lemma deltaTerm_nonneg (k e : ℕ) : 0≤deltaTerm k e := by
  unfold deltaTerm Erdos10.Variance.cc
  positivity

lemma deltaFactor_nonneg (k : ℕ) (Q : Finset ℕ) : 0≤deltaFactorTerm k Q := by
  unfold deltaFactorTerm
  split
  · exact deltaTerm_nonneg ..
  · exact le_rfl

theorem delta_le_57 (hEnv : ExplicitOrderEnvelope) {k : ℕ} (hk : 10≤k) :
    Summable (deltaFactorTerm k) ∧ delta k ≤ 57*Real.log k/(k:ℝ) := by
  have hBound (I : Finset (Finset ℕ)) : (∑ e∈I,deltaFactorTerm k e)≤57*Real.log k/(k:ℝ) := by
    have h := delta_finite_le_57 hEnv hk (I.filter (fun Q => Q.Nonempty ∧ ∀ q∈Q,q.Prime ∧ 2<q))
      (fun Q hQ => (Finset.mem_filter.mp hQ).2)
    simpa [deltaFactorTerm,Finset.sum_filter] using h
  have hs := summable_of_sum_le (deltaFactor_nonneg k) hBound
  exact ⟨hs,hs.tsum_le_of_sum_le hBound⟩

/-- Restriction of global Δ to the finite variance sum in Theorem V. -/
def finiteDelta (k : ℕ) (Q : Finset ℕ) : ℝ :=
  ∑ e∈(Erdos10.Variance.PP Q).divisors.filter (1<·),deltaTerm k e

lemma finiteDelta_le_delta {k : ℕ} (h : Summable (deltaFactorTerm k)) (Q : Finset ℕ)
    (hQ : ∀ q∈Q,q.Prime ∧ 2<q) : finiteDelta k Q ≤ delta k := by
  have : Fact (∀ q∈Q,q.Prime) := ⟨fun q h => (hQ q h).1⟩
  let p := Erdos10.Variance.PP
  let S := Q.powerset.erase ∅
  have hProd (e : Finset ℕ) (he : e∈Q.powerset) : (1 < p e) ↔ e.Nonempty := by
    constructor
    · intro hne
      by_contra! h0
      simp [p,h0] at hne
    · intro hne
      obtain ⟨q,hq⟩ := hne
      have hSub := Finset.mem_powerset.mp he
      have hpos : 0 < p e := Finset.prod_pos fun x hx => (hQ x (hSub hx)).1.pos
      have hh := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem id hq)
      change q ≤ p e at hh
      have hq' := (hQ q (hSub hq)).2
      omega
  have hh : (p Q).divisors.filter (1<·) = S.image p := by
    rw [Erdos10.Variance.divisors_eq Q]
    ext e
    simp only [Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨t,ht,ht'⟩,he⟩
      have hp : 1 < p t := by change 1 < ∏ q∈t,q; rw [ht']; exact he
      refine ⟨t,Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp ((hProd t ht).mp hp),ht⟩,ht'⟩
    · rintro ⟨t,ht,ht'⟩
      obtain ⟨htne,htP⟩ := Finset.mem_erase.mp ht
      exact ⟨⟨t,htP,ht'⟩,ht' ▸ (hProd t htP).mpr (Finset.nonempty_iff_ne_empty.mpr htne)⟩
  have hRe : finiteDelta k Q = ∑ t∈S,deltaFactorTerm k t := by
    unfold finiteDelta
    rw [show (Erdos10.Variance.PP Q).divisors.filter (1<·) = S.image p from hh,
      Finset.sum_image (fun x hx y hy he => Erdos10.Variance.prod_injOn Q (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hy).2 he)]
    apply Finset.sum_congr rfl
    intro e he
    have ⟨hne,hP⟩ := Finset.mem_erase.mp he
    have hgood : e.Nonempty ∧ ∀ q∈e,q.Prime ∧ 2<q := ⟨Finset.nonempty_iff_ne_empty.mpr hne,fun q h => hQ q ((Finset.mem_powerset.mp hP) h)⟩
    rw [deltaFactorTerm,ite_eq_left hgood]
  rw [hRe]
  exact h.sum_le_tsum S (fun e _ => deltaFactor_nonneg k e)

/-- Probability of a zero local density at a finite prime set, with the
exact-period Haar law in E6's model. -/
def finiteCoverProbability (k : ℕ) (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] : ℝ :=
  ((Finset.univ.filter (fun r : ZMod (Erdos10.Variance.PP Q) =>
    Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) r=0)).card:ℝ) /
      (Erdos10.Variance.PP Q:ℝ)

theorem finite_variance_centered (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] :
    (Erdos10.Variance.PP Q:ℝ)⁻¹ * (∑ r,
      (Erdos10.Variance.Dens Q k (Erdos10.Variance.ordTwo (Erdos10.Variance.PP Q)) r-1)^2)=finiteDelta k Q := by
  let P := Erdos10.Variance.PP Q
  let T := Erdos10.Variance.ordTwo P
  let f := Erdos10.Variance.Dens Q k T
  have hP : 0<(P:ℝ) := by exact_mod_cast (show 0<P from Finset.prod_pos fun q hq => (hQ q hq).1.pos)
  have hv := Erdos10.Variance.thm_fixed_variance Q (fun q hq => (hQ q hq).2.ne') k T
    (odd_order_positive (prod_odd_of_primes Q hQ)) (pow_orderOf_eq_one _)
  change (P:ℝ)⁻¹*(∑ r,(f r-1)^2)=finiteDelta k Q
  have hE (r : ZMod P) : (f r-1)^2 = (f r)^2 + (-2)*f r+1 := by ring
  simp_rw [hE,Finset.sum_add_distrib,←Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  have h := hv.1
  have hh := hv.2
  change (P:ℝ)⁻¹*(∑ r, f r)=1 at h
  change (P:ℝ)⁻¹*(∑ r, f r^2)-1=finiteDelta k Q at hh
  have hp := inv_mul_cancel₀ hP.ne'
  linarith only [h,hh,hp]

/-- The finite covering probability is bounded by the E6 variance sum. -/
theorem finite_cover_le_finiteDelta (k : ℕ) (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q)
    [Fact (∀ q∈Q,q.Prime)] : finiteCoverProbability k Q≤finiteDelta k Q := by
  let P := Erdos10.Variance.PP Q
  let T := Erdos10.Variance.ordTwo P
  let f := Erdos10.Variance.Dens Q k T
  rw [←finite_variance_centered k Q hQ]
  unfold finiteCoverProbability
  rw [div_eq_mul_inv,mul_comm _ ((P:ℝ)⁻¹)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Erdos10.Variance.card_filter_eq_sum]
  refine Finset.sum_le_sum (fun r _ => ?_)
  change (if f r=0 then (1:ℝ) else 0) ≤ (f r-1)^2
  split
  · rename_i h; simp [h]
  · positivity

end Erdos10.E1
