import E5.Lower47Residues

/-!
# The residue class and its covering property

The class is counted in `[0,X)`, so every successor of a surviving odd member still lies at
most `X`. The combined modulus uses the individual Fermat primes and item primes, plus 32.
-/

namespace E5.Lower

open Finset

structure Cover47 extends Residues47 where
  X : ℕ
  hH : H = Nat.log 2 X
  m : ℕ
  hm : 0 < m
  hrange : H < 2*K*2^m
  gamma : Fin m → ℕ
  gamma_prime : ∀ s, (gamma s).Prime
  gamma_dvd : ∀ s, gamma s ∣ Nat.fermatNumber s.val
  item_prime : ∀ q : P, q.val.Prime
  item_odd : ∀ q : P, q.val ≠ 2
  period_eq : ∀ q : P, d q = orderOf (2 : ZMod q.val)
  gamma_not_item : ∀ s, gamma s ∉ P

namespace Cover47

variable (S : Cover47)

def F : Finset ℕ := (univ : Finset (Fin S.m)).image S.gamma

def primeSet : Finset ℕ := S.F ∪ S.P

def T : Finset ℕ := insert 32 S.primeSet

def W₀ : ℕ := ∏ p ∈ S.F, p

def W₁ : ℕ := ∏ p ∈ S.P, p

def W : ℕ := 32 * (∏ p ∈ S.primeSet, p)

lemma F_disj_P : Disjoint S.F S.P := by
  refine disjoint_left.mpr ?_
  intro p hp hP
  obtain ⟨s,_,rfl⟩ := mem_image.mp hp
  exact S.gamma_not_item s hP

lemma W_eq : S.W = 32 * S.W₀ * S.W₁ := by
  unfold W W₀ W₁ primeSet
  rw [prod_union S.F_disj_P, mul_assoc]

lemma gamma_ne_two (s : Fin S.m) : S.gamma s ≠ 2 := by
  intro he
  have hd := S.gamma_dvd s
  rw [he] at hd
  exact (Nat.odd_fermatNumber s.val).not_two_dvd_nat hd

lemma gamma_injective : Function.Injective S.gamma := by
  intro s t h
  apply Fin.ext
  have h₁ := (fermat_prime_order s.val (S.gamma s) (S.gamma_prime s) (S.gamma_dvd s)).1
  have h₂ := (fermat_prime_order t.val (S.gamma t) (S.gamma_prime t) (S.gamma_dvd t)).1
  rw [h,h₂] at h₁
  have h₃ := (Nat.pow_right_inj (by decide : 1 < 2)).mp h₁
  omega

lemma F_prime (p : ℕ) (hp : p ∈ S.F) : p.Prime ∧ p ≠ 2 := by
  obtain ⟨s,_,rfl⟩ := mem_image.mp hp
  exact ⟨S.gamma_prime s,S.gamma_ne_two s⟩

lemma primeSet_prime (p : ℕ) (hp : p ∈ S.primeSet) : p.Prime ∧ p ≠ 2 := by
  rcases mem_union.mp hp with hp | hp
  · exact S.F_prime p hp
  · exact ⟨S.item_prime ⟨p,hp⟩,S.item_odd ⟨p,hp⟩⟩

lemma primeSet_ne_32 (p : ℕ) (hp : p ∈ S.primeSet) : p ≠ 32 := by
  have h := (S.primeSet_prime p hp).1
  intro e
  rw [e] at h
  norm_num at h

lemma W_pos : 0 < S.W := Nat.mul_pos (by decide) (prod_pos (fun p hp => (S.primeSet_prime p hp).1.pos))

lemma T_prod : ∏ p ∈ S.T, p = S.W := by
  unfold T W
  rw [prod_insert (fun h => S.primeSet_ne_32 32 h rfl)]

lemma dvd_W (p : ℕ) (hp : p ∈ S.T) : p ∣ S.W := S.T_prod ▸ dvd_prod_of_mem id hp

lemma T_ne_zero (p : ℕ) (hp : p ∈ S.T) : p ≠ 0 := by
  rcases mem_insert.mp hp with rfl | hp
  · decide
  · exact (S.primeSet_prime p hp).1.ne_zero

lemma coprime_32 (p : ℕ) (hp : p ∈ S.primeSet) : Nat.Coprime 32 p := by
  rw [show (32:ℕ) = 2^5 by decide]
  apply Nat.Coprime.pow_left
  exact (Nat.coprime_primes Nat.prime_two (S.primeSet_prime p hp).1).2 (S.primeSet_prime p hp).2.symm

lemma T_pairwise : Set.Pairwise (S.T : Set ℕ) (Function.onFun Nat.Coprime id) := by
  intro p hp q hq hne
  simp only [T,coe_insert,Set.mem_insert_iff,mem_coe] at hp hq
  rcases hp with rfl | hp <;> rcases hq with rfl | hq
  · exact (hne rfl).elim
  · exact S.coprime_32 q hq
  · exact (S.coprime_32 p hp).symm
  · exact (Nat.coprime_primes (S.primeSet_prime p hp).1 (S.primeSet_prime q hq).1).2 hne

/-- The sum of the two powers indexed by a candidate slice pair. -/
def shift (p : S.toResidues47.Pair) : ℕ := 2^p.1 + 2^(p.1 + p.2.val * 2^S.m)

lemma shift_factor (p : S.toResidues47.Pair) : S.shift p = 2^p.1 * (1+2^(p.2.val*2^S.m)) := by
  unfold shift
  rw [pow_add]
  ring

/-- The residue at 32 is 31, at a Fermat prime it is zero, and at an item it is the
sum prescribed by the item's chosen first residue and slice label. -/
def resid (r : S.P → ℕ) (p : ℕ) : ℕ :=
  if p = 32 then 31 else if hp : p ∈ S.P then S.shift (r ⟨p,hp⟩,S.tag ⟨p,hp⟩) else 0

noncomputable def beta (r : S.P → ℕ) : ℕ :=
  (Nat.chineseRemainderOfFinset (S.resid r) id S.T S.T_ne_zero S.T_pairwise).1

lemma beta_spec (r : S.P → ℕ) (p : ℕ) (hp : p ∈ S.T) : S.beta r ≡ S.resid r p [MOD p] :=
  (Nat.chineseRemainderOfFinset (S.resid r) id S.T S.T_ne_zero S.T_pairwise).2 p hp

noncomputable def cls (r : S.P → ℕ) : Finset ℕ := (range S.X).filter (fun n => n ≡ S.beta r [MOD S.W])

lemma cls_mem (r : S.P → ℕ) {n : ℕ} : n ∈ S.cls r ↔ n < S.X ∧ n ≡ S.beta r [MOD S.W] := by
  simp [cls]

lemma cls_resid (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) (p : ℕ) (hp : p ∈ S.T) : n ≡ S.resid r p [MOD p] :=
  (Nat.ModEq.of_dvd (S.dvd_W p hp) ((S.cls_mem r).mp hn).2).trans (S.beta_spec r p hp)

lemma cls_31 (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) : n % 32 = 31 := by
  have h := S.cls_resid r hn 32 (mem_insert_self ..)
  simpa [resid,Nat.ModEq] using h

lemma gamma_mem_T (s : Fin S.m) : S.gamma s ∈ S.T :=
  mem_insert_of_mem <| mem_union_left _ <| mem_image.mpr ⟨s,mem_univ _,rfl⟩

lemma cls_gamma (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) (s : Fin S.m) : S.gamma s ∣ n := by
  have h := S.cls_resid r hn (S.gamma s) (S.gamma_mem_T s)
  have hne : S.gamma s ≠ 32 := S.primeSet_ne_32 _ (mem_union_left _ (mem_image.mpr ⟨s,mem_univ _,rfl⟩))
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [resid,hne,S.gamma_not_item s] using h

lemma item_mem_T (q : S.P) : q.val ∈ S.T := mem_insert_of_mem (mem_union_right _ q.property)

lemma cls_item (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) (q : S.P) :
    n ≡ S.shift (r q,S.tag q) [MOD q.val] := by
  have h := S.cls_resid r hn q.val (S.item_mem_T q)
  have hne := S.primeSet_ne_32 q.val (mem_union_right S.F q.property)
  simpa [resid,hne,q.property] using h

lemma cls_three (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) : 3 ∣ n := by
  let z : Fin S.m := ⟨0,S.hm⟩
  have hp := S.gamma_prime z
  have hd := S.gamma_dvd z
  change S.gamma z ∣ Nat.fermatNumber 0 at hd
  have hp3 : Nat.Prime 3 := by decide
  have hg : S.gamma z = 3 := ((Nat.dvd_prime hp3).mp (by simpa [Nat.fermatNumber] using hd)).resolve_left hp.ne_one
  simpa only [hg] using S.cls_gamma r hn z

/-- An initial segment of each residue progression gives a lower bound without rounding loss. -/
theorem cls_card (r : S.P → ℕ) : S.X / S.W ≤ (S.cls r).card := by
  let g (j : ℕ) := S.beta r % S.W + j * S.W
  have hW := S.W_pos
  rw [← Finset.card_range (S.X / S.W)]
  refine card_le_card_of_injOn g ?_ ?_
  · intro j hj
    have hj' : j < S.X/S.W := mem_range.mp hj
    have hβ := Nat.mod_lt (S.beta r) hW
    have hjm : (j+1)*S.W ≤ (S.X/S.W)*S.W := Nat.mul_le_mul_right _ (by omega)
    have ht : (S.X/S.W)*S.W ≤ S.X := Nat.div_mul_le_self _ _
    apply (S.cls_mem r).mpr
    refine ⟨?_,?_⟩
    · calc g j < (j+1)*S.W := by unfold g; rw [Nat.add_mul,one_mul,add_comm]; omega
           _ ≤ S.X := hjm.trans ht
    · unfold Nat.ModEq g
      rw [Nat.add_mul_mod_self_right, Nat.mod_mod]
  · intro a _ b _ hab
    unfold g at hab
    exact Nat.eq_of_mul_eq_mul_right hW (Nat.add_left_cancel hab)

/-- On the odd class a prime-plus-at-most-two representation may be taken to have exactly two
powers; a lone nonunit power is split into two equal powers. -/
lemma rep_pair (r : S.P → ℕ) {n : ℕ} (hn : n ∈ S.cls r) (hrep : Rep 2 n) :
    ∃ p a b : ℕ, p.Prime ∧ a ≤ b ∧ b ≤ S.H ∧ n = p + (2^a+2^b) := by
  have h31 := S.cls_31 r hn
  have h3 := S.cls_three r hn
  obtain ⟨p,hp,l,hl,he⟩ := hrep
  have hnne : n ≠ p := by
    intro e
    have hp' : 3 ∣ p := e ▸ h3
    have hpp : (3:ℕ) = p := ((Nat.dvd_prime hp).mp hp').resolve_left (by decide)
    omega
  have hX := ((S.cls_mem r).mp hn).1
  have bound (a : ℕ) (h : 2^a ≤ n) : a ≤ S.H := by
    rw [S.hH]
    exact Nat.le_log_of_pow_le (by decide) (h.trans hX.le)
  cases l with
  | nil =>
    simp only [List.map_nil,List.sum_nil,add_zero] at he
    exact (hnne he).elim
  | cons a l =>
    cases l with
    | nil =>
      simp at he
      cases a with
      | zero =>
        rw [pow_zero] at he
        rcases hp.eq_two_or_odd' with rfl | ⟨k,hk⟩ <;> omega
      | succ a =>
        have he' : n = p + (2^a+2^a) := by rw [he,pow_succ]; ring
        exact ⟨p,a,a,hp,le_rfl,bound _ (by omega),he'⟩
    | cons b l =>
      cases l with
      | nil =>
        simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at he
        have ha' : a ≤ S.H := bound a (by
          rw [he]
          exact (Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
        have hb' : b ≤ S.H := bound b (by
          rw [he]
          exact (Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
        rcases le_total a b with hab | hba
        · exact ⟨p,a,b,hp,hab,hb',he⟩
        · exact ⟨p,b,a,hp,hba,ha',by simpa only [add_comm (2^b) (2^a)] using he⟩
      | cons c l => simp at hl

/-- An exponent difference not divisible by `2^m` is detected by one of the Fermat primes. -/
lemma difference_dvd (r : S.P → ℕ) {n p a b : ℕ} (hn : n ∈ S.cls r) (hp : p.Prime) (hpW : ¬ p ∣ S.W)
    (ha : a ≤ b) (he : n = p + (2^a+2^b)) : 2^S.m ∣ b-a := by
  rcases eq_or_lt_of_le ha with rfl | hab
  · simp
  obtain ⟨s,u,hu,hs⟩ := Nat.exists_eq_two_pow_mul_odd (n := b-a) (by omega)
  rcases lt_or_ge s S.m with hsm | hsm
  · let i : Fin S.m := ⟨s,hsm⟩
    have hf := fermat_dvd s a u hu
    rw [← hs, Nat.add_sub_cancel' ha] at hf
    have hγ := (S.gamma_dvd i).trans hf
    have hγp : S.gamma i ∣ p := by
      have h := Nat.dvd_sub (S.cls_gamma r hn i) hγ
      rwa [he,Nat.add_sub_cancel] at h
    rcases (Nat.dvd_prime hp).mp hγp with h₁ | h₂
    · exact ((S.gamma_prime i).ne_one h₁).elim
    · exact (hpW (h₂ ▸ S.dvd_W _ (S.gamma_mem_T i))).elim
  · rw [hs]
    exact Dvd.dvd.mul_right (Nat.pow_dvd_pow 2 hsm) _

lemma period_shift_modEq (q : S.P) (t : Fin (2*S.K+1)) (a b : ℕ) (he : a % S.d q = b % S.d q) :
    S.shift (a,t) ≡ S.shift (b,t) [MOD q.val] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [S.shift_factor,S.shift_factor]
  push_cast
  have h : (2 : ZMod q.val)^a = 2^b := by
    rw [← pow_mod_orderOf (2:ZMod q.val) a,← pow_mod_orderOf (2:ZMod q.val) b,← S.period_eq,he]
  rw [h]

/-- Every representation not using a prime divisor of the modulus gives an uncovered pair. -/
theorem covering (r : S.P → ℕ) (hr : r ∈ S.toResidues47.R) {n p a b : ℕ} (hn : n ∈ S.cls r)
    (hp : p.Prime) (hpW : ¬ p ∣ S.W) (ha : a ≤ b) (hb : b ≤ S.H) (he : n = p + (2^a+2^b)) :
    ∃ k ∈ S.toResidues47.missedPairs r, S.shift k = 2^a + 2^b := by
  classical
  obtain ⟨t,ht⟩ := S.difference_dvd r hn hp hpW ha he
  have h2 : 0 < 2 ^ S.m := by positivity
  have htl : t < 2*S.K+1 := by
    have hl : (2^S.m)*t < (2^S.m)*(2*S.K) := by
      rw [← ht,mul_comm (2^S.m)]
      exact (Nat.sub_le _ _).trans_lt (hb.trans_lt S.hrange)
    have h := Nat.lt_of_mul_lt_mul_left hl
    omega
  let v : Fin (2*S.K+1) := ⟨t,htl⟩
  let k := (a,v)
  have hk : S.shift k = 2^a+2^b := by
    unfold shift
    change 2^a + 2^(a+t*2^S.m) = 2^a + 2^b
    rw [mul_comm t,← ht,Nat.add_sub_cancel' ha]
  refine ⟨k, ?_, hk⟩
  rw [Residues47.missedPairs, Finset.mem_filter]
  refine ⟨mem_product.mpr ⟨mem_range.mpr (show a < S.H+1 from Nat.lt_succ_of_le (ha.trans hb)),mem_univ _⟩,?_⟩
  intro q htag hhit
  have hh : a % S.d q = (r q)%S.d q := hhit.trans (Nat.mod_eq_of_lt (S.toResidues47.res_lt r hr q)).symm
  have hs := S.period_shift_modEq q v a (r q) hh
  have hq := S.cls_item r hn q
  change S.tag q = v at htag
  rw [htag] at hq
  have hns := hq.trans hs.symm
  change n ≡ S.shift k [MOD q.val] at hns
  rw [hk,he] at hns
  have hp0 : p ≡ 0 [MOD q.val] := Nat.ModEq.add_right_cancel' (2^a+2^b) (by simpa only [zero_add] using hns)
  have hqp := Nat.modEq_zero_iff_dvd.mp hp0
  have hpeq := ((Nat.dvd_prime hp).mp hqp).resolve_left (S.item_prime q).ne_one
  exact hpW (hpeq ▸ S.dvd_W q.val (S.item_mem_T q))

end Cover47

end E5.Lower
