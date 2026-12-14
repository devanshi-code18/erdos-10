import E3.Inputs

/-!
# The complete model on Chinese-remainder blocks (foundation for paper v26, Thm 10.20 / 10.28)

* `Cplx K M = Fin K → ZMod M`: `K` exponents uniform modulo `M` (the complete model `U`).
* `crtEquiv`: for coprime `m, n`, `Cplx K (m*n) ≃ Cplx K m × Cplx K n` (exponentwise CRT); the
  two factors are independent blocks of coordinates.
* `DependsOn E d`: `E` is a function of the exponents modulo `d`.
* `hitC q t`: the test `B_q = {∑ 2^{a_j} ≡ t_q (mod q)}`; it depends on the exponents modulo
  `ord_q 2`.
* `cnt_lift`: enlarging the modulus does not change the probability of an event that depends on
  the exponents modulo a divisor.
* `fibre_count_bounds`: if `E` is measurable on the first block and the conditional count of `B`
  on every fibre of the first block lies in `[α, β]` (normalized), then
  `α #E ≤ #(E ∩ B) ≤ β #E`.
* `lower_step`, `upper_step`: the local-deletion recurrences, abstractly.
-/

namespace E3

open Finset

/-- The complete model: `K` exponents in `ZMod M`. -/
abbrev Cplx (K M : ℕ) := Fin K → ZMod M

/-- Number of tuples satisfying `E`. -/
noncomputable def cntC {K M : ℕ} [NeZero M] (E : Cplx K M → Prop) [DecidablePred E] : ℕ :=
  (univ.filter E).card

/-- `U(E) = #E / M^K`. -/
noncomputable def probC {K M : ℕ} [NeZero M] (E : Cplx K M → Prop) [DecidablePred E] : ℝ :=
  (cntC E : ℝ) / (M : ℝ) ^ K

lemma card_cplx (K M : ℕ) [NeZero M] : Fintype.card (Cplx K M) = M ^ K := by
  simp [Cplx, ZMod.card]

/-- The test `B_q`: `∑_j 2^{a_j} ≡ t_q (mod q)` (with `a_j` read as its least residue). -/
def hitC {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) (a : Cplx K M) : Prop :=
  (∑ j, 2 ^ (a j).val) % q = t q % q

instance {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) : DecidablePred (hitC (K := K) (M := M) q t) := by
  unfold hitC; infer_instance

/-- `E` depends only on the exponents modulo `d`. -/
def DependsOn {K M : ℕ} (E : Cplx K M → Prop) (d : ℕ) : Prop :=
  ∀ a b : Cplx K M, (∀ j, (a j).val % d = (b j).val % d) → (E a ↔ E b)

lemma pow_mod_ord {q : ℕ} (x y : ℕ) (h : x % ord2 q = y % ord2 q) : 2 ^ x % q = 2 ^ y % q := by
  have hpow : (2 : ZMod q) ^ x = 2 ^ y := by
    rw [← Nat.mod_add_div x (ord2 q), ← Nat.mod_add_div y (ord2 q), pow_add, pow_add, pow_mul,
      pow_mul, h]
    unfold ord2; rw [pow_orderOf_eq_one, one_pow, one_pow]
  have : ((2 ^ x : ℕ) : ZMod q) = ((2 ^ y : ℕ) : ZMod q) := by push_cast; exact hpow
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).1 this

/-- `B_q` depends on the exponents modulo any multiple of `ord_q 2`. -/
lemma hitC_dependsOn {K M : ℕ} (q : ℕ) (t : ℕ → ℕ) (d : ℕ) (hd : ord2 q ∣ d) :
    DependsOn (hitC (K := K) (M := M) q t) d := by
  intro a b hab
  unfold hitC
  have : (∑ j, 2 ^ (a j).val) % q = (∑ j, 2 ^ (b j).val) % q := by
    rw [Finset.sum_nat_mod, Finset.sum_nat_mod (s := univ) (f := fun j => 2 ^ (b j).val)]
    congr 1
    refine sum_congr rfl (fun j _ => pow_mod_ord _ _ ?_)
    have h := hab j
    exact (Nat.mod_mod_of_dvd _ hd).symm.trans ((congrArg (· % ord2 q) h).trans (Nat.mod_mod_of_dvd _ hd))
  rw [this]

/-! ## Exponentwise Chinese remainder theorem -/

/-- The block projection `a ↦ (a mod m, a mod n)`. -/
def crtMap (K m n : ℕ) (a : Cplx K (m * n)) : Cplx K m × Cplx K n :=
  (fun j => ((a j).val : ZMod m), fun j => ((a j).val : ZMod n))

lemma crtMap_injective (K m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n] :
    Function.Injective (crtMap K m n) := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  intro a b hab
  simp only [crtMap, Prod.mk.injEq] at hab
  funext j
  have h1 := congrFun hab.1 j
  have h2 := congrFun hab.2 j
  rw [ZMod.natCast_eq_natCast_iff'] at h1 h2
  have h3 : (a j).val ≡ (b j).val [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).1 ⟨h1, h2⟩
  exact ZMod.val_injective _ (Nat.ModEq.eq_of_lt_of_lt h3 (ZMod.val_lt _) (ZMod.val_lt _))

/-- `Cplx K (m n) ≃ Cplx K m × Cplx K n` for coprime `m, n` (exponentwise CRT). -/
noncomputable def crtEquiv (K m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n] :
    Cplx K (m * n) ≃ Cplx K m × Cplx K n := by
  haveI : NeZero (m * n) := ⟨Nat.mul_ne_zero (NeZero.ne m) (NeZero.ne n)⟩
  refine Equiv.ofBijective (crtMap K m n) ((Fintype.bijective_iff_injective_and_card _).2
    ⟨crtMap_injective K m n h, ?_⟩)
  rw [Fintype.card_prod, card_cplx, card_cplx, card_cplx, mul_pow]

lemma crtEquiv_fst_val (K m n : ℕ) (h : Nat.Coprime m n) [NeZero m] [NeZero n] (a : Cplx K (m * n))
    (j : Fin K) : ((crtEquiv K m n h a).1 j).val = (a j).val % m := by
  change (((a j).val : ZMod m)).val = (a j).val % m
  exact ZMod.val_natCast _ _

/-- An event depending on the exponents modulo `d ∣ m` is measurable on the first block. -/
lemma dependsOn_fst {K m n : ℕ} (h : Nat.Coprime m n) [NeZero m] [NeZero n]
    (E : Cplx K (m * n) → Prop) (d : ℕ) (hd : d ∣ m) (hE : DependsOn E d) :
    ∀ a b, (crtEquiv K m n h a).1 = (crtEquiv K m n h b).1 → (E a ↔ E b) := by
  intro a b hab
  apply hE
  intro j
  have := congrArg (fun x => (x j).val) hab
  simp only [crtEquiv_fst_val] at this
  rw [← Nat.mod_mod_of_dvd (a j).val hd, ← Nat.mod_mod_of_dvd (b j).val hd, this]

/-! ## Fibres -/

lemma card_filter_equiv_prod {Ω O I : Type*} [Fintype Ω] [Fintype O] [Fintype I]
    (e : Ω ≃ O × I) (P : Ω → Prop) [DecidablePred P] :
    (univ.filter P).card = ∑ o : O, (univ.filter (fun i : I => P (e.symm (o, i)))).card := by
  classical
  rw [Finset.card_filter]
  rw [← Fintype.sum_equiv e.symm (fun x : O × I => if P (e.symm x) then 1 else 0)
    (fun a => if P a then 1 else 0) (fun x => rfl)]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl (fun o _ => ?_)
  rw [Finset.card_filter]

/-- **Fibre lemma.** `Ω ≃ O × I`; if `E` depends only on the `O`-coordinate and on every fibre
`{o} × I` the event `B` has between `α|I|` and `β|I|` points, then `α#E ≤ #(E∩B) ≤ β#E`. -/
theorem fibre_count_bounds {Ω O I : Type*} [Fintype Ω] [Fintype O] [Fintype I]
    (e : Ω ≃ O × I) (E B : Ω → Prop) [DecidablePred E] [DecidablePred B]
    (hE : ∀ a b, (e a).1 = (e b).1 → (E a ↔ E b)) (α β : ℝ)
    (hB : ∀ o : O, α * Fintype.card I ≤ ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ) ∧
      ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ) ≤ β * Fintype.card I) :
    α * ((univ.filter E).card : ℝ) ≤ ((univ.filter (fun a => E a ∧ B a)).card : ℝ) ∧
      ((univ.filter (fun a => E a ∧ B a)).card : ℝ) ≤ β * ((univ.filter E).card : ℝ) := by
  classical
  -- on a fibre, `E` is constant
  have hconst : ∀ o i i', E (e.symm (o, i)) ↔ E (e.symm (o, i')) := fun o i i' =>
    hE _ _ (by simp)
  have hfibE : ∀ o, ((univ.filter (fun i : I => E (e.symm (o, i)))).card : ℝ)
      = if (∃ i, E (e.symm (o, i))) then (Fintype.card I : ℝ) else 0 := by
    intro o
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      rw [Finset.filter_true_of_mem (fun i _ => (hconst o i₀ i).1 hi₀), card_univ]
    · push_neg at h
      rw [Finset.filter_false_of_mem (fun i _ => h i)]; simp
  have hfibEB : ∀ o, ((univ.filter (fun i : I => E (e.symm (o, i)) ∧ B (e.symm (o, i)))).card : ℝ)
      = if (∃ i, E (e.symm (o, i))) then ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ) else 0 := by
    intro o
    split_ifs with h
    · obtain ⟨i₀, hi₀⟩ := h
      congr 2; ext i; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨(hconst o i₀ i).1 hi₀, h⟩⟩
    · push_neg at h
      rw [Finset.filter_false_of_mem (fun i _ hi => h i hi.1)]; simp
  rw [card_filter_equiv_prod e E, card_filter_equiv_prod e (fun a => E a ∧ B a)]
  push_cast
  simp_rw [hfibE, hfibEB]
  rw [Finset.mul_sum, Finset.mul_sum]
  constructor
  · refine sum_le_sum (fun o _ => ?_)
    split_ifs
    · exact (hB o).1
    · simp
  · refine sum_le_sum (fun o _ => ?_)
    split_ifs
    · exact (hB o).2
    · simp

/-! ## Local deletion (abstract recurrences) -/

/-- **Lower recurrence.** `E ⊆ F`, `F` measurable on the first block, `F \ E` covered by the
deleted tests `B_p` (`p ∈ D`), and `B` of fibre density at most `β ≥ 0`. Then
`#(E \ B) ≥ (1-β)#E - β ∑_{p∈D} #B_p`. -/
theorem lower_step {Ω O I ι : Type*} [Fintype Ω] [Fintype O] [Fintype I]
    (e : Ω ≃ O × I) (E F B : Ω → Prop) [DecidablePred E] [DecidablePred F] [DecidablePred B]
    (D : Finset ι) (Bp : ι → Ω → Prop) [∀ p, DecidablePred (Bp p)]
    (hEF : ∀ a, E a → F a) (hF : ∀ a b, (e a).1 = (e b).1 → (F a ↔ F b))
    (hdel : ∀ a, F a → ¬ E a → ∃ p ∈ D, Bp p a) (β : ℝ) (hβ : 0 ≤ β)
    (hB : ∀ o : O, ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ) ≤ β * Fintype.card I) :
    (1 - β) * ((univ.filter E).card : ℝ) - β * ∑ p ∈ D, ((univ.filter (Bp p)).card : ℝ)
      ≤ ((univ.filter (fun a => E a ∧ ¬ B a)).card : ℝ) := by
  classical
  have hFB := (fibre_count_bounds e F B hF 0 β (fun o => ⟨by
    simp only [zero_mul]; positivity, hB o⟩)).2
  have hsplit : ((univ.filter E).card : ℝ) = ((univ.filter (fun a => E a ∧ B a)).card : ℝ)
      + ((univ.filter (fun a => E a ∧ ¬ B a)).card : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := univ.filter E) (fun a => B a)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    exact_mod_cast this.symm
  have hEBle : ((univ.filter (fun a => E a ∧ B a)).card : ℝ) ≤ ((univ.filter (fun a => F a ∧ B a)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ⟨hEF a ha.1, ha.2⟩)
  have hFle : ((univ.filter F).card : ℝ) ≤ ((univ.filter E).card : ℝ)
      + ∑ p ∈ D, ((univ.filter (Bp p)).card : ℝ) := by
    have h1 : univ.filter F ⊆ univ.filter E ∪ D.biUnion (fun p => univ.filter (Bp p)) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      by_cases hE : E a
      · exact mem_union.2 (Or.inl (by simpa using hE))
      · obtain ⟨p, hp, hBp⟩ := hdel a ha hE
        exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨p, hp, by simpa using hBp⟩))
    have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
    have h3 := Finset.card_biUnion_le (s := D) (t := fun p => univ.filter (Bp p))
    have h4 : (univ.filter F).card ≤ (univ.filter E).card + ∑ p ∈ D, (univ.filter (Bp p)).card := by omega
    exact_mod_cast h4
  nlinarith

/-- **Upper recurrence.** Same set-up, with fibre density of `B` at least `α ≥ 0`. Then
`#(E ∩ B) ≥ α #E - ∑_{p∈D} #(B_p ∩ B)`. -/
theorem upper_step {Ω O I ι : Type*} [Fintype Ω] [Fintype O] [Fintype I]
    (e : Ω ≃ O × I) (E F B : Ω → Prop) [DecidablePred E] [DecidablePred F] [DecidablePred B]
    (D : Finset ι) (Bp : ι → Ω → Prop) [∀ p, DecidablePred (Bp p)]
    (hEF : ∀ a, E a → F a) (hF : ∀ a b, (e a).1 = (e b).1 → (F a ↔ F b))
    (hdel : ∀ a, F a → ¬ E a → ∃ p ∈ D, Bp p a) (α : ℝ) (hα : 0 ≤ α)
    (hB : ∀ o : O, α * Fintype.card I ≤ ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ)) :
    α * ((univ.filter E).card : ℝ) - ∑ p ∈ D, ((univ.filter (fun a => Bp p a ∧ B a)).card : ℝ)
      ≤ ((univ.filter (fun a => E a ∧ B a)).card : ℝ) := by
  classical
  have hFB := (fibre_count_bounds e F B hF α (Fintype.card I) (fun o => ⟨hB o, by
    have := Finset.card_le_univ (univ.filter (fun i : I => B (e.symm (o, i))))
    have h2 : ((univ.filter (fun i : I => B (e.symm (o, i)))).card : ℝ) ≤ Fintype.card I := by exact_mod_cast this
    have h3 : (1 : ℝ) ≤ Fintype.card I ∨ Fintype.card I = 0 := by
      rcases Nat.eq_zero_or_pos (Fintype.card I) with h | h
      · right; exact h
      · left; exact_mod_cast h
    rcases h3 with h3 | h3
    · nlinarith
    · rw [h3] at h2 ⊢; simp at h2 ⊢; exact h2⟩)).1
  have hEF' : ((univ.filter E).card : ℝ) ≤ ((univ.filter F).card : ℝ) := by
    exact_mod_cast Finset.card_le_card (fun a ha => by
      simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact hEF a ha)
  have hcover : univ.filter (fun a => F a ∧ B a) ⊆
      univ.filter (fun a => E a ∧ B a) ∪ D.biUnion (fun p => univ.filter (fun a => Bp p a ∧ B a)) := by
    intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    by_cases hE : E a
    · exact mem_union.2 (Or.inl (by simp [hE, ha.2]))
    · obtain ⟨p, hp, hBp⟩ := hdel a ha.1 hE
      exact mem_union.2 (Or.inr (mem_biUnion.2 ⟨p, hp, by simp [hBp, ha.2]⟩))
  have h2 := (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
  have h3 := Finset.card_biUnion_le (s := D) (t := fun p => univ.filter (fun a => Bp p a ∧ B a))
  have h4 : ((univ.filter (fun a => F a ∧ B a)).card : ℝ) ≤ ((univ.filter (fun a => E a ∧ B a)).card : ℝ)
      + ∑ p ∈ D, ((univ.filter (fun a => Bp p a ∧ B a)).card : ℝ) := by
    have : (univ.filter (fun a => F a ∧ B a)).card ≤ (univ.filter (fun a => E a ∧ B a)).card
        + ∑ p ∈ D, (univ.filter (fun a => Bp p a ∧ B a)).card := by omega
    exact_mod_cast this
  have h5 : α * ((univ.filter E).card : ℝ) ≤ α * ((univ.filter F).card : ℝ) := mul_le_mul_of_nonneg_left hEF' hα
  linarith

end E3
