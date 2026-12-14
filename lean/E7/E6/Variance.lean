module
public import Mathlib
@[expose] public section

/-!
# Erdős #10, paper v23, Theorem 8.11 (`thm:fixed-variance`), the exact variance identity
("Theorem V"), and its finite consequences.

Setting (paper, Section 8, "Local densities: a variance identity"). `Q` is a finite set of odd
primes, `P = ∏_{q ∈ Q} q`, `V = ∏_{q ∈ Q} (1 - 1/q)`. The exponents `a ∈ \hat{ℤ}^K` are
Haar-distributed; the shift `s(a) = Σ_i 2^{a_i}` modulo `P` depends only on `a` modulo any period
`T` of `2` modulo `P`, and the push-forward of Haar measure to `(ℤ/T)^K` is uniform. We therefore
state everything for `a` uniform in `Fin T → …`, for EVERY `T > 0` with `2^T ≡ 1 (mod P)`
(this includes `T = ord_P(2)`).

`D(r) = V⁻¹ Pr_a[(r - s(a), P) = 1]` for `r ∈ ℤ/Pℤ`; `(x, P) = 1` is `IsUnit x` in `ZMod P`.
For odd squarefree `e`: `T_e = ord_e(2)`, `φ_e(ξ) = T_e⁻¹ Σ_{j<T_e} e(ξ 2^j / e)`,
`c_e = ∏_{q | e} (q-1)⁻²`, `w(e) = ∏_{q | e} (q-2)⁻¹`. "`supp ξ = e`" (ξ nonzero modulo every
prime of `e`) is `IsUnit ξ` in `ZMod e` (`isUnit_iff_supp`).
-/

open Finset
open scoped Classical

namespace Erdos10.Variance

/-! ## Definitions -/

/-- `e(x/e) = exp(2πi x/e)` for `x ∈ ℤ/eℤ` (via the least nonnegative residue). -/
noncomputable def ee (e : ℕ) (x : ZMod e) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (x.val : ℂ) / e)

/-- `T_e = ord_e(2)`. -/
noncomputable def ordTwo (e : ℕ) : ℕ := orderOf (2 : ZMod e)

/-- `φ_e(ξ) = T_e⁻¹ Σ_{j < T_e} e(ξ 2^j / e)`. -/
noncomputable def phi (e : ℕ) (ξ : ZMod e) : ℂ :=
  (ordTwo e : ℂ)⁻¹ * ∑ j ∈ range (ordTwo e), ee e (ξ * 2 ^ j)

/-- `c_e = ∏_{q | e} (q - 1)⁻²`. -/
noncomputable def cc (e : ℕ) : ℝ := ∏ q ∈ e.primeFactors, (((q : ℝ) - 1)⁻¹) ^ 2

/-- `w(e) = ∏_{q | e} (q - 2)⁻¹`. -/
noncomputable def ww (e : ℕ) : ℝ := ∏ q ∈ e.primeFactors, ((q : ℝ) - 2)⁻¹

/-- `Σ_{ξ mod e, supp ξ = e} f(ξ)`, written as the sum over the residues `0 ≤ m < e` coprime
to `e` (these are exactly the `ξ ∈ ℤ/eℤ` that are nonzero modulo every prime of `e`). -/
noncomputable def sumUnits (e : ℕ) (f : ZMod e → ℂ) : ℂ :=
  ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), f (m : ZMod e)

/-- `P = ∏_{q ∈ Q} q`. -/
abbrev PP (Q : Finset ℕ) : ℕ := ∏ q ∈ Q, q

instance neZero_prod (S : Finset ℕ) [h : Fact (∀ q ∈ S, q.Prime)] : NeZero (∏ q ∈ S, q) :=
  ⟨(Finset.prod_pos fun q hq => (h.out q hq).pos).ne'⟩

instance neZero_mem (S : Finset ℕ) [h : Fact (∀ q ∈ S, q.Prime)] (i : S) : NeZero (i : ℕ) :=
  ⟨(h.out i i.2).ne_zero⟩

instance fact_prime_mem (S : Finset ℕ) [h : Fact (∀ q ∈ S, q.Prime)] (i : S) :
    Fact (i : ℕ).Prime :=
  ⟨h.out i i.2⟩

/-- `V = ∏_{q ∈ Q} (1 - 1/q)`. -/
noncomputable def VV (Q : Finset ℕ) : ℝ := ∏ q ∈ Q, (1 - ((q : ℝ))⁻¹)

/-- The shift `s(a) = Σ_{i<K} 2^{a_i}` modulo `n`. -/
def shift {K T : ℕ} (n : ℕ) (a : Fin K → Fin T) : ZMod n := ∑ i, (2 : ZMod n) ^ (a i : ℕ)

/-- `D(r) = V⁻¹ Pr_a[(r - s(a), P) = 1]`, `a` uniform in `(ℤ/T)^K`. -/
noncomputable def Dens (Q : Finset ℕ) [Fact (∀ q ∈ Q, q.Prime)] (K T : ℕ) (r : ZMod (PP Q)) : ℝ :=
  (VV Q)⁻¹ * (((T : ℝ) ^ K)⁻¹ *
    ((univ.filter fun a : Fin K → Fin T => IsUnit (r - shift (PP Q) a)).card : ℝ))

/-! ## Basic facts -/

lemma isUnit_iff_supp {e : ℕ} (he : e ≠ 0) (ξ : ZMod e) :
    IsUnit ξ ↔ ∀ q, q.Prime → q ∣ e → ¬ q ∣ ξ.val := by
  haveI : NeZero e := ⟨he⟩
  rw [← ZMod.natCast_zmod_val ξ, ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val ξ]
  constructor
  · intro h q hq hqe hqx
    exact hq.one_lt.ne' (Nat.dvd_one.mp (h ▸ Nat.dvd_gcd hqx hqe))
  · intro h
    refine Nat.coprime_of_dvd (fun q hq hqx hqe => h q hq hqe hqx)

lemma ee_eq_stdAddChar {e : ℕ} [NeZero e] (x : ZMod e) : ee e x = ZMod.stdAddChar x := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]; rfl

lemma stdAddChar_eq_one_iff {e : ℕ} [NeZero e] (x : ZMod e) :
    (ZMod.stdAddChar x : ℂ) = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : ZMod.toCircle x = ZMod.toCircle (0 : ZMod e) := by
      apply Subtype.ext
      rw [ZMod.stdAddChar_apply] at h
      rw [h, map_zero_eq_one_toCircle]
    exact ZMod.injective_toCircle h1
  · rintro rfl; exact AddChar.map_zero_eq_one _
where
  map_zero_eq_one_toCircle : ((ZMod.toCircle (0 : ZMod e) : Circle) : ℂ) = 1 := by
    rw [ZMod.toCircle_apply]; simp

/-! ## Chinese remainder theorem over a finite set of primes -/

section CRT

variable (S : Finset ℕ) [hS : Fact (∀ q ∈ S, q.Prime)]

lemma pairwise_coprime :
    Pairwise (Function.onFun Nat.Coprime (fun i : S => (i : ℕ))) := by
  intro i j hij
  exact (Nat.coprime_primes (hS.out i i.2) (hS.out j j.2)).2 (fun h => hij (Subtype.ext h))

/-- CRT ring isomorphism `ℤ/(∏ S) ≃ ∏_{q ∈ S} ℤ/q`. -/
noncomputable def crt : ZMod (∏ q ∈ S, q) ≃+* ((i : S) → ZMod (i : ℕ)) :=
  (ZMod.ringEquivCongr (Finset.prod_coe_sort S id).symm).trans
    (ZMod.prodEquivPi (fun i : S => (i : ℕ)) (pairwise_coprime S))

lemma dvd_prod_of_mem {q : ℕ} (hq : q ∈ S) : q ∣ ∏ q ∈ S, q :=
  Finset.dvd_prod_of_mem _ hq

lemma crt_apply (r : ZMod (∏ q ∈ S, q)) (i : S) :
    crt S r i = ZMod.castHom (dvd_prod_of_mem S i.2) (ZMod (i : ℕ)) r := by
  have : (Pi.evalRingHom (fun i : S => ZMod (i : ℕ)) i).comp (crt S).toRingHom =
      ZMod.castHom (dvd_prod_of_mem S i.2) (ZMod (i : ℕ)) := Subsingleton.elim _ _
  exact congrFun (congrArg DFunLike.coe this) r

lemma isUnit_iff_crt (r : ZMod (∏ q ∈ S, q)) :
    IsUnit r ↔ ∀ i : S, IsUnit (crt S r i) := by
  rw [← Pi.isUnit_iff, isUnit_map_iff]

/-- Counting through CRT. -/
lemma card_filter_crt (p : (i : S) → ZMod (i : ℕ) → Prop) [∀ i, DecidablePred (p i)] :
    (univ.filter fun r : ZMod (∏ q ∈ S, q) => ∀ i : S, p i (crt S r i)).card =
      ∏ i : S, (univ.filter (p i)).card := by
  rw [← Fintype.card_piFinset]
  refine Finset.card_bij (fun r _ => crt S r) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    simp [Fintype.mem_piFinset, hr]
  · intro r _ r' _ h; exact (crt S).injective h
  · intro y hy
    refine ⟨(crt S).symm y, ?_, by simp⟩
    simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hy
    simp [hy]

end CRT

/-! ## Per-prime counts -/

lemma card_units_prime (q : ℕ) [Fact q.Prime] :
    (univ.filter fun r : ZMod q => IsUnit r).card = q - 1 := by
  have : (univ.filter fun r : ZMod q => IsUnit r) = univ.erase 0 := by
    ext r; simp [isUnit_iff_ne_zero]
  rw [this, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]

lemma card_units_pair_prime (q : ℕ) [Fact q.Prime] (x : ZMod q) :
    (univ.filter fun r : ZMod q => IsUnit r ∧ IsUnit (r + x)).card =
      if x = 0 then q - 1 else q - 2 := by
  split_ifs with hx
  · subst hx; simpa using card_units_prime q
  · have : (univ.filter fun r : ZMod q => IsUnit r ∧ IsUnit (r + x)) = (univ.erase 0).erase (-x) := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_erase, isUnit_iff_ne_zero, ne_eq, and_true]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨fun h => h2 (by rw [h]; ring), h1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h2, fun h => h1 (by linear_combination h)⟩
    rw [this, card_erase_of_mem, card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    · omega
    · simp [hx]

/-! ## The Ramanujan-type sum `R_e(y) = Σ_{ξ unit} e(ξ y / e)` factors over the primes of `e` -/

section Ramanujan

lemma addChar_map_sum {A : Type*} [AddCommMonoid A] {ι : Type*} (ψ : AddChar A ℂ) (s : Finset ι)
    (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, prod_insert ha, AddChar.map_add_eq_mul, ih]

variable (S : Finset ℕ) [hS : Fact (∀ q ∈ S, q.Prime)]

lemma sum_units_char_prime (q : ℕ) [Fact q.Prime] (χ : AddChar (ZMod q) ℂ) :
    ∑ u ∈ univ.filter (fun u : ZMod q => IsUnit u), χ u = (if χ = 1 then (q : ℂ) else 0) - 1 := by
  have hsplit : ∑ u : ZMod q, χ u = χ 0 + ∑ u ∈ univ.filter (fun u : ZMod q => IsUnit u), χ u := by
    have : (univ.filter fun u : ZMod q => IsUnit u) = univ.erase 0 := by
      ext r; simp [isUnit_iff_ne_zero]
    rw [this, add_sum_erase _ _ (mem_univ _)]
  have hall : ∑ u : ZMod q, χ u = if χ = 1 then (q : ℂ) else 0 := by
    split_ifs with h
    · rw [AddChar.sum_eq_card_of_eq_one h, ZMod.card]
    · exact AddChar.sum_eq_zero_iff_ne_zero.2 h
  rw [AddChar.map_zero_eq_one] at hsplit
  linear_combination hall - hsplit

theorem ramanujan_factor (y : ZMod (∏ q ∈ S, q)) :
    ∑ ξ ∈ univ.filter (fun ξ : ZMod (∏ q ∈ S, q) => IsUnit ξ), ee _ (ξ * y) =
      ∏ q ∈ S.attach, ((if ZMod.castHom (dvd_prod_of_mem S q.2) (ZMod (q : ℕ)) y = 0
        then (q : ℂ) else 0) - 1) := by
  let ψ : AddChar (ZMod (∏ q ∈ S, q)) ℂ := (ZMod.stdAddChar).mulShift y
  let ψ' : AddChar ((i : S) → ZMod (i : ℕ)) ℂ :=
    ψ.compAddMonoidHom (crt S).symm.toAddEquiv.toAddMonoidHom
  let χ : (i : S) → AddChar (ZMod (i : ℕ)) ℂ := fun i =>
    ψ'.compAddMonoidHom (AddMonoidHom.single (fun i : S => ZMod (i : ℕ)) i)
  -- rewrite the sum through CRT
  have h1 : ∑ ξ ∈ univ.filter (fun ξ : ZMod (∏ q ∈ S, q) => IsUnit ξ), ee _ (ξ * y) =
      ∑ η ∈ Fintype.piFinset (fun i : S => univ.filter (fun u : ZMod (i : ℕ) => IsUnit u)),
        ∏ i : S, χ i (η i) := by
    refine Finset.sum_bij (fun ξ _ => crt S ξ) ?_ ?_ ?_ ?_
    · intro ξ hξ
      simp only [mem_filter, mem_univ, true_and] at hξ
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and]
      exact (isUnit_iff_crt S ξ).1 hξ
    · intro ξ _ ξ' _ h; exact (crt S).injective h
    · intro η hη
      refine ⟨(crt S).symm η, ?_, by simp⟩
      simp only [Fintype.mem_piFinset, mem_filter, mem_univ, true_and] at hη
      simp only [mem_filter, mem_univ, true_and]
      rw [isUnit_iff_crt S]; simpa using hη
    · intro ξ _
      have hsum : crt S ξ = ∑ i : S, Pi.single i (crt S ξ i) := (univ_sum_single _).symm
      have : ee _ (ξ * y) = ψ' (crt S ξ) := by
        simp only [ψ', ψ, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
          RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, RingEquiv.symm_apply_apply,
          AddChar.mulShift_apply, ee_eq_stdAddChar, mul_comm]
      rw [this, hsum, addChar_map_sum]
      simp [χ]
  rw [h1, ← Finset.prod_univ_sum, ← Finset.univ_eq_attach]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [sum_units_char_prime]
  congr 2
  -- χ i = 1 ↔ the i-th CRT coordinate of y vanishes
  have key : χ i = 1 ↔ crt S y i = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun f : AddChar (ZMod (i : ℕ)) ℂ => f 1) h
      simp only [χ, ψ', ψ, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
        RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, AddChar.mulShift_apply,
        AddMonoidHom.single_apply, AddChar.one_apply] at h1
      rw [stdAddChar_eq_one_iff] at h1
      have h2 := congrArg (fun z => crt S z i) h1
      simp only [map_mul, RingEquiv.apply_symm_apply, Pi.mul_apply, Pi.single_eq_same, mul_one,
        map_zero, Pi.zero_apply] at h2
      exact h2
    · intro h
      ext u
      simp only [χ, ψ', ψ, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
        RingEquiv.toAddEquiv_eq_coe, RingEquiv.coe_toAddEquiv, AddChar.mulShift_apply,
        AddMonoidHom.single_apply, AddChar.one_apply]
      rw [stdAddChar_eq_one_iff]
      apply (crt S).injective
      funext j
      simp only [map_mul, RingEquiv.apply_symm_apply, Pi.mul_apply, map_zero, Pi.zero_apply]
      by_cases hj : j = i
      · subst hj; rw [h, zero_mul]
      · rw [Pi.single_eq_of_ne hj, mul_zero]
  rw [crt_apply] at key
  simp only [key]

end Ramanujan

lemma sumUnits_eq (e : ℕ) [NeZero e] (f : ZMod e → ℂ) :
    sumUnits e f = ∑ ξ ∈ univ.filter (fun ξ : ZMod e => IsUnit ξ), f ξ := by
  unfold sumUnits
  refine Finset.sum_bij (fun m _ => (m : ZMod e)) ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_range] at hm
    simp only [mem_filter, mem_univ, true_and]
    exact (ZMod.isUnit_iff_coprime m e).2 hm.2
  · intro m hm m' hm' h
    simp only [mem_filter, mem_range] at hm hm'
    have := congrArg ZMod.val h
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hm.1, Nat.mod_eq_of_lt hm'.1] at this
  · intro ξ hξ
    refine ⟨ξ.val, ?_, ZMod.natCast_zmod_val ξ⟩
    simp only [mem_filter, mem_univ, true_and] at hξ
    simp only [mem_filter, mem_range]
    refine ⟨ZMod.val_lt ξ, ?_⟩
    rw [← ZMod.isUnit_iff_coprime, ZMod.natCast_zmod_val]; exact hξ
  · intro m _; rfl

/-! ## Divisors of a squarefree product -/

section Divisors

variable (S : Finset ℕ) [hS : Fact (∀ q ∈ S, q.Prime)]

lemma prod_injOn : Set.InjOn (fun t : Finset ℕ => ∏ q ∈ t, q) (S.powerset : Set (Finset ℕ)) := by
  intro t ht t' ht' h
  simp only [coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, coe_subset] at ht ht'
  have h1 := Nat.primeFactors_prod (s := t) (fun p hp => hS.out p (ht hp))
  have h2 := Nat.primeFactors_prod (s := t') (fun p hp => hS.out p (ht' hp))
  simp only at h
  rw [← h1, ← h2, h]

lemma divisors_eq : (∏ q ∈ S, q).divisors = S.powerset.image (fun t => ∏ q ∈ t, q) := by
  have hsq : Squarefree (∏ q ∈ S, q) := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (hS.out q hq).squarefree)
    intro q hq q' hq' hne
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS.out q hq) (hS.out q' hq')).2 hne)
  have hne : (∏ q ∈ S, q) ≠ 0 := NeZero.ne _
  ext d
  simp only [Nat.mem_divisors, mem_image, mem_powerset]
  constructor
  · rintro ⟨hd, -⟩
    refine ⟨d.primeFactors, ?_, Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hd)⟩
    calc d.primeFactors ⊆ (∏ q ∈ S, q).primeFactors := Nat.primeFactors_mono hd hne
      _ = S := Nat.primeFactors_prod (fun p hp => hS.out p hp)
  · rintro ⟨t, ht, rfl⟩
    exact ⟨Finset.prod_dvd_prod_of_subset _ _ _ ht, hne⟩

end Divisors

/-! ## The pair count and the Fourier side -/

section Main

variable (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)]

lemma cast_cast_eq {n e q : ℕ} (he : e ∣ n) (hq : q ∣ e) (x : ZMod n) :
    ((x.cast : ZMod e).cast : ZMod q) = (x.cast : ZMod q) := by
  have h := congrFun (congrArg DFunLike.coe (ZMod.castHom_comp hq he)) x
  rw [RingHom.comp_apply, ZMod.castHom_apply, ZMod.castHom_apply, ZMod.castHom_apply] at h
  exact h

/-- Pair count through CRT: `#{r : (r,P) = 1, (r+x,P) = 1} = ∏_q (q - ν_q)`. -/
lemma count_pair (x : ZMod (PP Q)) :
    ((univ.filter fun r : ZMod (PP Q) => IsUnit r ∧ IsUnit (r + x)).card : ℝ) =
      ∏ q ∈ Q, (if (x.cast : ZMod q) = 0 then (q : ℝ) - 1 else (q : ℝ) - 2) := by
  have hf : (univ.filter fun r : ZMod (PP Q) => IsUnit r ∧ IsUnit (r + x)) =
      univ.filter fun r : ZMod (PP Q) => ∀ i : Q,
        (fun i u => IsUnit u ∧ IsUnit (u + crt Q x i)) i (crt Q r i) := by
    ext r
    simp only [mem_filter, mem_univ, true_and]
    rw [isUnit_iff_crt Q r, isUnit_iff_crt Q (r + x), ← forall_and]
    simp [map_add]
  rw [hf]
  erw [card_filter_crt Q (fun i u => IsUnit u ∧ IsUnit (u + crt Q x i))]
  push_cast
  rw [← Finset.prod_coe_sort Q (fun q => if (x.cast : ZMod q) = 0 then (q : ℝ) - 1 else (q : ℝ) - 2)]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [card_units_pair_prime, crt_apply, ZMod.castHom_apply]
  have h2 := (hQ.out i i.2).two_le
  split_ifs <;> push_cast [Nat.cast_sub (by omega : 1 ≤ (i : ℕ)), Nat.cast_sub h2] <;> ring

lemma VV_pos (hodd : ∀ q ∈ Q, q ≠ 2) : 0 < VV Q := by
  apply Finset.prod_pos
  intro q hq
  have h3 : (3 : ℝ) ≤ q := by
    have := (hQ.out q hq).two_le; have := hodd q hq
    exact_mod_cast (by omega : 3 ≤ q)
  have : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-- The local factor identity. -/
lemma local_factor (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (z : Prop) [Decidable z] :
    (q : ℝ)⁻¹ * (if z then (q : ℝ) - 1 else (q : ℝ) - 2) * ((1 - (q : ℝ)⁻¹)⁻¹) ^ 2 =
      1 + (((q : ℝ) - 1)⁻¹) ^ 2 * ((if z then (q : ℝ) else 0) - 1) := by
  have h3 : (3 : ℝ) ≤ q := by
    have := hq.two_le; exact_mod_cast (by omega : 3 ≤ q)
  have h1 : (q : ℝ) - 1 ≠ 0 := by linarith
  have h0 : (q : ℝ) ≠ 0 := by linarith
  have : (1 - (q : ℝ)⁻¹) = ((q : ℝ) - 1) / q := by field_simp
  rw [this]
  split_ifs <;> field_simp <;> ring

/-- The Fourier side summed over all divisors of `P`. -/
lemma fourier_side (x : ZMod (PP Q)) :
    ∑ e ∈ (PP Q).divisors, (cc e : ℂ) * sumUnits e (fun ξ => ee e (ξ * (x.cast : ZMod e))) =
      ∏ q ∈ Q, ((((((q : ℝ) - 1)⁻¹) ^ 2 : ℝ) : ℂ) *
        ((if (x.cast : ZMod q) = 0 then (q : ℂ) else 0) - 1) + 1) := by
  rw [Finset.prod_add, divisors_eq Q, Finset.sum_image (prod_injOn Q)]
  refine Finset.sum_congr rfl (fun t ht => ?_)
  rw [mem_powerset] at ht
  haveI : Fact (∀ q ∈ t, q.Prime) := ⟨fun q hq => hQ.out q (ht hq)⟩
  have hR : ∏ q ∈ t.attach, ((if ZMod.castHom (dvd_prod_of_mem t q.2) (ZMod (q : ℕ))
      (x.cast : ZMod (∏ q ∈ t, q)) = 0 then (q : ℂ) else 0) - 1)
      = ∏ q ∈ t, ((if (x.cast : ZMod q) = 0 then (q : ℂ) else 0) - 1) := by
    rw [← Finset.prod_attach t (fun q => (if (x.cast : ZMod q) = 0 then (q : ℂ) else 0) - 1)]
    refine Finset.prod_congr rfl (fun q _ => ?_)
    rw [ZMod.castHom_apply, cast_cast_eq (Finset.prod_dvd_prod_of_subset _ _ _ ht)
      (dvd_prod_of_mem t q.2)]
  rw [sumUnits_eq, ramanujan_factor t, hR, prod_const_one, mul_one, cc,
    Nat.primeFactors_prod (fun p hp => hQ.out p (ht hp))]
  push_cast
  rw [← Finset.prod_mul_distrib]

/-- Per-pair identity: `P⁻¹ V⁻² #{r : (r,P)=(r+x,P)=1} = Σ_{e | P} c_e Σ_{ξ unit} e(ξx/e)`. -/
lemma pair_identity (hodd : ∀ q ∈ Q, q ≠ 2) (x : ZMod (PP Q)) :
    ((((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹) ^ 2 *
      ((univ.filter fun r : ZMod (PP Q) => IsUnit r ∧ IsUnit (r + x)).card : ℝ) : ℝ) : ℂ) =
    ∑ e ∈ (PP Q).divisors, (cc e : ℂ) * sumUnits e (fun ξ => ee e (ξ * (x.cast : ZMod e))) := by
  rw [fourier_side, count_pair, VV]
  simp only [PP]
  rw [Nat.cast_prod, ← Finset.prod_inv_distrib,
    ← Finset.prod_inv_distrib, ← Finset.prod_pow, mul_comm (∏ q ∈ Q, (q : ℝ)⁻¹),
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  push_cast
  refine Finset.prod_congr rfl (fun q hq => ?_)
  have := local_factor q (hQ.out q hq) (hodd q hq) ((x.cast : ZMod q) = 0)
  have h := congrArg (fun z : ℝ => (z : ℂ)) this
  split_ifs at h ⊢ <;> push_cast at h ⊢ <;> linear_combination h

end Main

/-! ## Assembling Theorem V -/

section Assembly

lemma ee_mul_sub {e : ℕ} [NeZero e] (ξ u v : ZMod e) :
    ee e (ξ * (u - v)) = ee e (ξ * u) * (starRingEnd ℂ) (ee e (ξ * v)) := by
  rw [ee_eq_stdAddChar, ee_eq_stdAddChar, ee_eq_stdAddChar, mul_sub, sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]

lemma ee_sum {e : ℕ} [NeZero e] {ι : Type*} (s : Finset ι) (f : ι → ZMod e) :
    ee e (∑ i ∈ s, f i) = ∏ i ∈ s, ee e (f i) := by
  rw [ee_eq_stdAddChar, addChar_map_sum]
  exact Finset.prod_congr rfl (fun i _ => (ee_eq_stdAddChar _).symm)

lemma periodic_mul (f : ℕ → ℂ) (d : ℕ) (hf : ∀ j, f (j + d) = f j) (m j : ℕ) :
    f (m * d + j) = f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, show m * d + d + j = (m * d + j) + d by ring, hf, ih]

lemma sum_range_periodic (f : ℕ → ℂ) (d m : ℕ) (hf : ∀ j, f (j + d) = f j) :
    ∑ j ∈ range (m * d), f j = m * ∑ j ∈ range d, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    simp only [periodic_mul f d hf]
    push_cast; ring

/-- Averaging over any period `T` of `2` modulo `e` gives `φ_e`. -/
lemma avg_eq_phi {e : ℕ} [NeZero e] (T : ℕ) (hT : 0 < T) (h2 : (2 : ZMod e) ^ T = 1)
    (ξ : ZMod e) :
    (T : ℂ)⁻¹ * ∑ j ∈ range T, ee e (ξ * 2 ^ j) = phi e ξ := by
  have hd : ordTwo e ∣ T := orderOf_dvd_of_pow_eq_one h2
  have hpos : 0 < ordTwo e := by
    rcases Nat.eq_zero_or_pos (ordTwo e) with h | h
    · rw [h, zero_dvd_iff] at hd; omega
    · exact h
  obtain ⟨m, hm⟩ := hd
  have hper : ∀ j, ee e (ξ * 2 ^ (j + ordTwo e)) = ee e (ξ * 2 ^ j) := by
    intro j; rw [pow_add, ordTwo, pow_orderOf_eq_one, mul_one]
  rw [hm, mul_comm (ordTwo e) m, sum_range_periodic (fun j => ee e (ξ * 2 ^ j)) _ m hper, phi]
  have hm0 : (m : ℂ) ≠ 0 := by
    have : 0 < m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h] at hm; omega
      · exact h
    exact_mod_cast this.ne'
  have ho : (ordTwo e : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  push_cast
  field_simp

lemma shift_cast {n e K T : ℕ} (he : e ∣ n) (a : Fin K → Fin T) :
    ((shift n a).cast : ZMod e) = shift e a := by
  have := map_sum (ZMod.castHom he (ZMod e)) (fun i => (2 : ZMod n) ^ (a i : ℕ)) univ
  simp only [map_pow, map_ofNat] at this
  rw [shift, shift, ← ZMod.castHom_apply (h := he), this]

lemma sum_ee_shift {e : ℕ} [NeZero e] (K T : ℕ) (ξ : ZMod e) :
    ∑ a : Fin K → Fin T, ee e (ξ * shift e a) = (∑ j ∈ range T, ee e (ξ * 2 ^ j)) ^ K := by
  have h1 : ∀ a : Fin K → Fin T, ee e (ξ * shift e a) = ∏ i, ee e (ξ * 2 ^ (a i : ℕ)) := by
    intro a; rw [shift, Finset.mul_sum, ee_sum]
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin K) (j : Fin T) => ee e (ξ * 2 ^ (j : ℕ))), prod_const, card_univ,
    Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun j => ee e (ξ * 2 ^ j))]

/-- The inner average: `T^{-2K} Σ_{a,a'} e(ξ(s(a) - s(a'))/e) = |φ_e(ξ)|^{2K}`. -/
lemma inner_avg {e : ℕ} [NeZero e] (K T : ℕ) (hT : 0 < T) (h2 : (2 : ZMod e) ^ T = 1)
    (ξ : ZMod e) :
    (((T : ℂ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
      ee e (ξ * (shift e a - shift e a')) = ((‖phi e ξ‖ ^ (2 * K) : ℝ) : ℂ) := by
  simp only [ee_mul_sub]
  rw [← Finset.sum_mul_sum, ← map_sum, sum_ee_shift, ← avg_eq_phi T hT h2]
  set z := ∑ j ∈ range T, ee e (ξ * 2 ^ j)
  have : ((T : ℂ) ^ K)⁻¹ ^ 2 * (z ^ K * (starRingEnd ℂ) (z ^ K)) =
      ((T : ℂ)⁻¹ * z) ^ K * (starRingEnd ℂ) (((T : ℂ)⁻¹ * z) ^ K) := by
    rw [map_pow, map_pow, map_mul, map_inv₀, Complex.conj_natCast]; ring
  rw [this, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow]
  push_cast; ring

end Assembly

section TheoremV

variable (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)]

lemma card_shifted_pair (u v : ZMod (PP Q)) :
    (univ.filter fun r : ZMod (PP Q) => IsUnit (r - u) ∧ IsUnit (r - v)).card =
      (univ.filter fun r : ZMod (PP Q) => IsUnit r ∧ IsUnit (r + (u - v))).card := by
  refine Finset.card_bij (fun r _ => r - u) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨hr.1, by rw [show r - u + (u - v) = r - v by ring]; exact hr.2⟩
  · intro r _ r' _ h; simpa using h
  · intro y hy
    refine ⟨y + u, ?_, by ring⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨by rw [show y + u - u = y by ring]; exact hy.1,
      by rw [show y + u - v = y + (u - v) by ring]; exact hy.2⟩

lemma card_filter_eq_sum {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((univ.filter p).card : ℝ) = ∑ a, if p a then (1 : ℝ) else 0 := by
  rw [Finset.sum_boole]

theorem PP_ne_zero : PP Q ≠ 0 := NeZero.ne _

lemma two_pow_dvd {e : ℕ} (he : e ∣ PP Q) {T : ℕ} (h2 : (2 : ZMod (PP Q)) ^ T = 1) :
    (2 : ZMod e) ^ T = 1 := by
  have := congrArg (ZMod.castHom he (ZMod e)) h2
  rwa [map_pow, map_ofNat, map_one] at this

/-- The `e = 1` term is `1`. -/
lemma term_one (K : ℕ) :
    cc 1 * ∑ m ∈ (range 1).filter (fun m => Nat.Coprime m 1), ‖phi 1 (m : ZMod 1)‖ ^ (2 * K) = 1 := by
  have h1 : ordTwo 1 = 1 := by
    rw [ordTwo, show (2 : ZMod 1) = 1 from Subsingleton.elim _ _, orderOf_one]
  have : phi 1 0 = 1 := by
    rw [phi, h1]; simp [ee]
  simp [cc, this]

/-- `Σ_r N(r)² = Σ_{a,a'} #{r : (r,P) = (r + s(a) - s(a'), P) = 1}`. -/
lemma sum_sq_count (K T : ℕ) :
    ∑ r : ZMod (PP Q), ((univ.filter fun a : Fin K → Fin T => IsUnit (r - shift (PP Q) a)).card : ℝ) ^ 2 =
      ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
        ((univ.filter fun r : ZMod (PP Q) =>
          IsUnit r ∧ IsUnit (r + (shift (PP Q) a - shift (PP Q) a'))).card : ℝ) := by
  simp only [card_filter_eq_sum, sq, Finset.sum_mul_sum, ← ite_and, ← card_shifted_pair]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a' _ => ?_)
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs <;> simp_all

/-- **Theorem 8.11 (exact variance identity), paper v23 (`thm:fixed-variance`), "Theorem V".**
Let `Q` be a finite set of odd primes, `P = ∏ Q`, `K ≥ 0`, and let `T > 0` be any period of `2`
modulo `P` (exponents uniform modulo `T`, the push-forward of Haar measure on `\hat ℤ^K`).
For `r` uniform modulo `P`: `E D = 1` and
`E D² - 1 = Σ_{e | P, e > 1} c_e Σ_{ξ mod e, supp ξ = e} |φ_e(ξ)|^{2K}`.
(The inner sum runs over the residues `0 ≤ m < e` coprime to `e`, i.e. `supp ξ = e`.) -/
theorem thm_fixed_variance (hodd : ∀ q ∈ Q, q ≠ 2) (K T : ℕ) (hT : 0 < T)
    (h2 : (2 : ZMod (PP Q)) ^ T = 1) :
    ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r = 1 ∧
    ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 - 1 =
      ∑ e ∈ (PP Q).divisors.filter (1 < ·),
        cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) := by
  have hV := VV_pos Q hodd
  have hP : (0 : ℝ) < PP Q := by exact_mod_cast Nat.pos_of_ne_zero (PP_ne_zero Q)
  have hTK : (0 : ℝ) < (T : ℝ) ^ K := by positivity
  constructor
  · -- `E D = 1`
    have hcount : ∀ a : Fin K → Fin T,
        ((univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card : ℝ) =
          (PP Q : ℝ) * VV Q := by
      intro a
      have h1 : (univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card =
          (univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a) ∧
            IsUnit (r - shift (PP Q) a)).card := by simp
      rw [h1, card_shifted_pair, sub_self, count_pair]
      simp only [ZMod.cast_zero, if_true, PP, VV]
      rw [Nat.cast_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl (fun q hq => ?_)
      have : (q : ℝ) ≠ 0 := by exact_mod_cast (hQ.out q hq).ne_zero
      field_simp
    have hsum : ∑ r : ZMod (PP Q), Dens Q K T r =
        (VV Q)⁻¹ * (((T : ℝ) ^ K)⁻¹ * ∑ a : Fin K → Fin T,
          ((univ.filter fun r : ZMod (PP Q) => IsUnit (r - shift (PP Q) a)).card : ℝ)) := by
      simp only [Dens, ← Finset.mul_sum, card_filter_eq_sum]
      congr 2
      rw [Finset.sum_comm]
    rw [hsum]
    simp only [hcount, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    exact div_self (by rw [← Nat.cast_prod]; exact hP.ne')
  · -- the variance identity, first as a complex identity over all divisors
    have key : ((((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 : ℝ) : ℂ) =
        ∑ e ∈ (PP Q).divisors, (cc e : ℂ) *
          ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            ((‖phi e (m : ZMod e)‖ ^ (2 * K) : ℝ) : ℂ) := by
      have hreal : ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 =
          (((T : ℝ) ^ K)⁻¹) ^ 2 * ∑ a : Fin K → Fin T, ∑ a' : Fin K → Fin T,
            ((PP Q : ℝ))⁻¹ * ((VV Q)⁻¹) ^ 2 *
              ((univ.filter fun r : ZMod (PP Q) =>
                IsUnit r ∧ IsUnit (r + (shift (PP Q) a - shift (PP Q) a'))).card : ℝ) := by
        simp only [Dens, mul_pow, ← Finset.mul_sum, sum_sq_count]
        ring
      rw [hreal, Complex.ofReal_mul]
      simp only [Complex.ofReal_sum]
      simp only [pair_identity Q hodd]
      have hcomm : ∀ (F : (Fin K → Fin T) → (Fin K → Fin T) → ℕ → ℕ → ℂ),
          ∑ a, ∑ a', ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            F a a' e m =
          ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
            ∑ a, ∑ a', F a a' e m := by
        intro F
        calc _ = ∑ a, ∑ e ∈ (PP Q).divisors, ∑ a', ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
              F a a' e m := Finset.sum_congr rfl (fun a _ => Finset.sum_comm)
          _ = ∑ a, ∑ e ∈ (PP Q).divisors, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ∑ a',
              F a a' e m :=
            Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))
          _ = ∑ e ∈ (PP Q).divisors, ∑ a, ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ∑ a',
              F a a' e m := Finset.sum_comm
          _ = _ := Finset.sum_congr rfl (fun e _ => Finset.sum_comm)
      simp only [sumUnits, Finset.mul_sum]
      rw [hcomm]
      refine Finset.sum_congr rfl (fun e he => ?_)
      refine Finset.sum_congr rfl (fun m _ => ?_)
      haveI : NeZero e := ⟨(Nat.pos_of_mem_divisors he).ne'⟩
      have hed : e ∣ PP Q := Nat.dvd_of_mem_divisors he
      rw [← inner_avg K T hT (two_pow_dvd Q hed h2) (m : ZMod e)]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun a' _ => ?_))
      rw [ZMod.cast_sub hed, shift_cast hed, shift_cast hed]
      push_cast
      ring
    have key' : ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 =
        ∑ e ∈ (PP Q).divisors, cc e *
          ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) := by
      apply Complex.ofReal_injective
      rw [key]; push_cast; rfl
    rw [key', ← Finset.sum_filter_add_sum_filter_not _ (fun e => 1 < e)]
    have h1 : (PP Q).divisors.filter (fun e => ¬ 1 < e) = {1} := by
      ext e
      simp only [mem_filter, Nat.mem_divisors, mem_singleton, not_lt]
      constructor
      · rintro ⟨⟨hd, hne⟩, hle⟩
        have : 0 < e := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hne)
        omega
      · rintro rfl; exact ⟨⟨one_dvd _, PP_ne_zero Q⟩, le_rfl⟩
    rw [h1, sum_singleton, term_one]
    ring

end TheoremV

end Erdos10.Variance
