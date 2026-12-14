import E5.Lower47Count
import E5.Lower47Supply
import E5.Lower47Greedy

/-! # Turning the prime supply and greedy packing into a covering system -/

namespace E5.Lower

open Finset

noncomputable def order47 (q : ℕ) : ℕ := orderOf (2 : ZMod q)

namespace Supply47

variable (S : Supply47)

open Classical in
noncomputable def firstOrders (M : ℕ) : Finset ℕ :=
  (Icc S.cutoff M).filter (fun d => ¬ ∃ s : ℕ, d = 2^s)

noncomputable def secondOrders (M : ℕ) : Finset ℕ :=
  (S.firstOrders M).filter (fun d => d%8=4)

noncomputable def firstItems (M : ℕ) : Finset ℕ := (S.firstOrders M).image S.first
noncomputable def secondItems (M : ℕ) : Finset ℕ := (S.secondOrders M).image S.second
noncomputable def items (M : ℕ) : Finset ℕ := S.firstItems M ∪ S.secondItems M

lemma firstOrder_spec {M d : ℕ} (h : d ∈ S.firstOrders M) : S.cutoff ≤ d ∧ d ≤ M ∧ ¬ ∃ s : ℕ, d=2^s := by
  classical
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  exact ⟨(mem_Icc.mp h₁).1,(mem_Icc.mp h₁).2,h₂⟩

lemma first_prime_ord {M d : ℕ} (h : d ∈ S.firstOrders M) : (S.first d).Prime ∧ order47 (S.first d) = d :=
  ⟨(S.first_spec d (S.firstOrder_spec h).1).1,(S.first_spec d (S.firstOrder_spec h).1).2.1⟩

lemma second_prime_ord {M d : ℕ} (h : d ∈ S.secondOrders M) : (S.second d).Prime ∧ order47 (S.second d) = d ∧
    S.second d ≠ S.first d := by
  obtain ⟨h₁,h₂⟩ := mem_filter.mp h
  obtain ⟨hp,he,_,hne⟩ := S.second_spec d (S.firstOrder_spec h₁).1 h₂
  exact ⟨hp,he,hne⟩

lemma first_inj (M : ℕ) : Set.InjOn S.first (S.firstOrders M : Set ℕ) := by
  intro a ha b hb he
  have e := congrArg order47 he
  rwa [(S.first_prime_ord ha).2,(S.first_prime_ord hb).2] at e

lemma second_inj (M : ℕ) : Set.InjOn S.second (S.secondOrders M : Set ℕ) := by
  intro a ha b hb he
  have e := congrArg order47 he
  rwa [(S.second_prime_ord ha).2.1,(S.second_prime_ord hb).2.1] at e

lemma items_disjoint (M : ℕ) : Disjoint (S.firstItems M) (S.secondItems M) := by
  refine disjoint_left.mpr ?_
  intro p ha hb
  obtain ⟨a,ha,ea⟩ := mem_image.mp ha
  obtain ⟨b,hb,eb⟩ := mem_image.mp hb
  have he : S.first a = S.second b := ea.trans eb.symm
  have hab := congrArg order47 he
  rw [(S.first_prime_ord ha).2,(S.second_prime_ord hb).2.1] at hab
  subst b
  exact (S.second_prime_ord hb).2.2 he.symm

lemma items_ord {M q : ℕ} (h : q ∈ S.items M) : q.Prime ∧ order47 q ∈ S.firstOrders M := by
  rcases mem_union.mp h with hp | hp
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have h := S.first_prime_ord hd
    exact ⟨h.1,by simpa only [h.2] using hd⟩
  · obtain ⟨d,hd,rfl⟩ := mem_image.mp hp
    have h := S.second_prime_ord hd
    exact ⟨h.1,by simpa only [h.2.1] using (mem_filter.mp hd).1⟩

lemma items_order_pos {M q : ℕ} (h : q ∈ S.items M) : 0 < order47 q := by
  exact (by decide : 0 < 16).trans_le (S.cutoff_ge.trans (S.firstOrder_spec (S.items_ord h).2).1)

lemma items_ne_two {M q : ℕ} (h : q ∈ S.items M) : q ≠ 2 := by
  intro e
  subst q
  have hpos := S.items_order_pos h
  have he : (2 : ZMod 2) ^ order47 2 = 1 := pow_orderOf_eq_one _
  rw [show (2 : ZMod 2) = 0 by decide,zero_pow hpos.ne'] at he
  exact zero_ne_one he

lemma item_mass_eq (M : ℕ) :
    (∑ q ∈ S.items M, 1/(order47 q:ℝ)) =
      (∑ d ∈ S.firstOrders M, 1/(d:ℝ)) + ∑ d ∈ S.secondOrders M, 1/(d:ℝ) := by
  unfold items
  rw [sum_union (S.items_disjoint M)]
  unfold firstItems secondItems
  rw [sum_image (S.first_inj M),sum_image (S.second_inj M)]
  congr 1
  · exact sum_congr rfl fun d hd => by rw [(S.first_prime_ord hd).2]
  · exact sum_congr rfl fun d hd => by rw [(S.second_prime_ord hd).2.1]

lemma item_mass_lower : ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 1 ≤ M →
    (9/8:ℝ)*Real.log M-C ≤ ∑ q ∈ S.items M, 1/(order47 q:ℝ) := by
  obtain ⟨C,hC,h⟩ := harmonic_nonpowers_four_mod_eight_lower S.cutoff S.cutoff_ge
  refine ⟨C,hC,fun M hM => ?_⟩
  rw [S.item_mass_eq]
  exact h M hM

lemma order_dvd_mersenne (q d : ℕ) (h : order47 q = d) : q ∣ 2^d-1 := by
  have he : (2 : ZMod q)^d = 1 := h ▸ pow_orderOf_eq_one (2:ZMod q)
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  rw [he,sub_self]

lemma items_prod_le (M : ℕ) (P : Finset ℕ) (hP : P ⊆ S.items M) : ∏ q ∈ P, q ≤ 2^(M^2) := by
  classical
  have hD (q : ℕ) (hq : q ∈ P) : order47 q ∈ Icc 1 M := by
    have hp := S.items_order_pos (hP hq)
    have hh := S.firstOrder_spec (S.items_ord (hP hq)).2
    exact mem_Icc.mpr ⟨hp,hh.2.1⟩
  rw [← Finset.prod_fiberwise_of_maps_to hD (fun q : ℕ => q)]
  have hf (d : ℕ) (hd : d ∈ Icc 1 M) : ∏ q ∈ P.filter (fun q => order47 q = d), q ≤ 2^d := by
    have hdiv : (∏ q ∈ P.filter (fun q => order47 q = d), q) ∣ 2 ^ d - 1 := by
      refine Finset.prod_primes_dvd _ (fun q hq => ?_) (fun q hq => order_dvd_mersenne q d (mem_filter.mp hq).2)
      exact ((S.items_ord (hP (mem_filter.mp hq).1)).1).prime
    have hd' : 0 < 2 ^ d - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt (mem_Icc.mp hd).1))
    exact (Nat.le_of_dvd hd' hdiv).trans (Nat.sub_le _ _)
  calc
    _ ≤ ∏ d ∈ Icc 1 M, 2^d := prod_le_prod' hf
    _ = 2 ^ (∑ d ∈ Icc 1 M, d) := by
      induction (Icc 1 M) using Finset.induction_on with
      | empty => simp
      | @insert d I hd ih => rw [prod_insert hd, sum_insert hd, ih, pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      calc
        _ ≤ ∑ _d ∈ Icc 1 M, M := sum_le_sum fun d hd => (mem_Icc.mp hd).2
        _ = _ := by simp [Nat.card_Icc,smul_eq_mul,pow_two]

lemma items_log_prod_le (M : ℕ) (P : Finset ℕ) (hP : P ⊆ S.items M) :
    Real.log ((∏ q ∈ P, q : ℕ):ℝ) ≤ (M:ℝ)^2 := by
  have hpos : 0 < ∏ q ∈ P, q := prod_pos (fun q hq => (S.items_ord (hP hq)).1.pos)
  have h : ((∏ q ∈ P, q : ℕ):ℝ) ≤ ((2^(M^2):ℕ):ℝ) := by exact_mod_cast S.items_prod_le M P hP
  have h₁ := Real.log_le_log (by exact_mod_cast hpos) h
  rw [Nat.cast_pow,Real.log_pow] at h₁
  have h₂ : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  exact h₁.trans (by push_cast; simpa using mul_le_mul_of_nonneg_left h₂ (sq_nonneg (M:ℝ)))

/-- Prime families are packed greedily and indexed by their unique slice. -/
theorem pack47 (X K M m : ℕ) (L : ℝ) (hL : 0 ≤ L) (hm : 0 < m)
    (hrange : Nat.log 2 X < 2*K*2^m)
    (hmass : ((2*K+1:ℕ):ℝ)*(L+1) ≤ ∑ q ∈ S.items M, 1/(order47 q:ℝ)) :
    ∃ U : Cover47, U.X = X ∧ U.K = K ∧ U.H = Nat.log 2 X ∧ U.m = m ∧ U.P ⊆ S.items M ∧
      ∀ t : Fin (2*U.K+1), L ≤ ∑ q ∈ (univ : Finset U.P).filter (fun q => U.tag q = t), 1/(U.d q:ℝ) := by
  classical
  have hw (q : ℕ) (hq : q ∈ S.items M) : 0 ≤ 1/(order47 q:ℝ) ∧ 1/(order47 q:ℝ) ≤ 1 := by
    have hq1 : (1:ℝ) ≤ order47 q := by exact_mod_cast S.items_order_pos hq
    exact ⟨by positivity,(div_le_one (by linarith)).2 hq1⟩
  obtain ⟨f,hf,hd⟩ := exists_disjoint_finsets_of_mass (S.items M) (fun q => 1/(order47 q:ℝ)) L (2*K+1) hw hL hmass
  let P := (univ : Finset (Fin (2*K+1))).biUnion f
  have hP : P ⊆ S.items M := by
    intro q hq
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp hq
    exact (hf t).1 ht
  have htag₀ (q : P) : ∃ t, q.val ∈ f t := by
    obtain ⟨t,_,ht⟩ := mem_biUnion.mp q.property
    exact ⟨t,ht⟩
  let tag (q : P) := Classical.choose (htag₀ q)
  have htag (q : P) (t : Fin (2*K+1)) : tag q = t ↔ q.val ∈ f t := by
    have hq := Classical.choose_spec (htag₀ q)
    change q.val ∈ f (tag q) at hq
    refine ⟨fun he => he ▸ hq,fun h => ?_⟩
    by_contra! hn
    exact disjoint_left.mp (hd hn) hq h
  let g (s : Fin m) := (Nat.fermatNumber s.val).minFac
  have hg (s : Fin m) : (g s).Prime := Nat.minFac_prime (Nat.fermatNumber_ne_one _)
  have hgd (s : Fin m) : g s ∣ Nat.fermatNumber s.val := Nat.minFac_dvd _
  have hgi (s : Fin m) : g s ∉ P := by
    intro hs
    have hs' := (S.firstOrder_spec (S.items_ord (hP hs)).2).2.2
    exact hs' ⟨s.val+1,(fermat_prime_order _ _ (hg s) (hgd s)).1⟩
  let U : Cover47 :=
    { H := Nat.log 2 X, K := K, P := P, d := fun q => order47 q.val,
      pos := fun q => S.items_order_pos (hP q.property), tag := tag,
      X := X, hH := rfl, m := m, hm := hm, hrange := hrange, gamma := g, gamma_prime := hg, gamma_dvd := hgd,
      item_prime := fun q => (S.items_ord (hP q.property)).1, item_odd := fun q => S.items_ne_two (hP q.property),
      period_eq := fun _ => rfl, gamma_not_item := hgi }
  refine ⟨U,rfl,rfl,rfl,rfl,hP,fun t => ?_⟩
  have him : ((univ : Finset P).filter (fun q => tag q = t)).image Subtype.val = f t := by
    ext q
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (htag j t).mp (mem_filter.mp hj).2
    · intro h
      have hqP : q ∈ P := mem_biUnion.mpr ⟨t,mem_univ _,h⟩
      exact mem_image.mpr ⟨⟨q,hqP⟩,mem_filter.mpr ⟨mem_univ _,(htag ⟨q,hqP⟩ t).mpr h⟩,rfl⟩
  change L ≤ ∑ q ∈ (univ : Finset P).filter (fun q => tag q = t), 1/(order47 q.val:ℝ)
  have hs := Finset.sum_image (s := (univ : Finset P).filter (fun q => tag q = t))
    (f := fun q : ℕ => 1/(order47 q:ℝ)) (g := Subtype.val) Subtype.val_injective.injOn
  rw [him] at hs
  rw [← hs]
  exact (hf t).2

end Supply47

end E5.Lower
