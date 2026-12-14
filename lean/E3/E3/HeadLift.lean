import E3.FibreHit

/-!
# Moving between moduli in the complete model

* `card_fin_eq_cplx`: counts over `Fin K → Fin L` (as in `completeAvoid`) equal counts over
  `Cplx K L = Fin K → ZMod L` for predicates on the least residues.
* `count_lift`: for `d ∣ M` and an event depending on the exponents modulo `d`,
  `#_M(E) · d^K = #_d(E) · M^K` (enlarging the modulus does not change probabilities).
-/

namespace E3

open Finset

lemma finEquiv_val (n : ℕ) [NeZero n] (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n => rfl

/-- Counts over `Fin K → Fin L` equal counts over `Cplx K L`. -/
lemma card_fin_eq_cplx (K L : ℕ) [NeZero L] (E : (Fin K → ℕ) → Prop) [DecidablePred E] :
    (univ.filter (fun c : Fin K → Fin L => E (fun i => (c i : ℕ)))).card
      = (univ.filter (fun a : Cplx K L => E (fun i => (a i).val))).card := by
  refine Finset.card_bij (fun c _ => fun i => ZMod.finEquiv L (c i)) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    simpa [finEquiv_val] using hc
  · intro c _ c' _ h
    funext i
    exact (ZMod.finEquiv L).injective (congrFun h i)
  · intro a ha
    refine ⟨fun i => (ZMod.finEquiv L).symm (a i), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at ha ⊢
      have : (fun i => (((ZMod.finEquiv L).symm (a i) : Fin L) : ℕ)) = fun i => (a i).val := by
        funext i
        rw [← finEquiv_val L, RingEquiv.apply_symm_apply]
      rw [this]; exact ha
    · funext i; simp

/-- Residues of `ZMod M` in a fixed class modulo `d ∣ M`: exactly `M/d` of them. -/
lemma card_zmod_mod_eq (M d r : ℕ) [NeZero M] (hd : d ∣ M) (hd0 : 0 < d) (hr : r < d) :
    (univ.filter (fun x : ZMod M => x.val % d = r)).card = M / d := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have h1 : (univ.filter (fun x : ZMod M => x.val % d = r)).card = (prog M d r).card := by
    refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx
      rw [mem_prog hd0 hr]; exact ⟨ZMod.val_lt x, hx⟩
    · intro x _ y _ h; exact ZMod.val_injective _ h
    · intro a ha
      rw [mem_prog hd0 hr] at ha
      refine ⟨(a : ZMod M), ?_, ZMod.val_cast_of_lt ha.1⟩
      simp only [mem_filter, mem_univ, true_and]
      rw [ZMod.val_cast_of_lt ha.1]; exact ha.2
  rw [h1, card_prog _ _ _ hd0]
  unfold progLen
  obtain ⟨k, rfl⟩ := hd
  have : d * k + d - 1 - r = d * k + (d - 1 - r) := by omega
  rw [this, Nat.mul_add_div hd0, Nat.div_eq_of_lt (by omega), add_zero, Nat.mul_div_cancel_left _ hd0]

/-- **Lifting the modulus.** For `d ∣ M` and `E` depending on the exponents modulo `d`. -/
lemma count_lift (K d M : ℕ) [NeZero d] [NeZero M] (hd : d ∣ M) (E : (Fin K → ℕ) → Prop)
    [DecidablePred E] (hE : ∀ x y : Fin K → ℕ, (∀ i, x i % d = y i % d) → (E x ↔ E y)) :
    ((univ.filter (fun a : Cplx K M => E (fun i => (a i).val))).card : ℝ) * (d : ℝ) ^ K
      = ((univ.filter (fun b : Cplx K d => E (fun i => (b i).val))).card : ℝ) * (M : ℝ) ^ K := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  set π : Cplx K M → Cplx K d := fun a i => ((a i).val : ZMod d) with hπ
  have hπval : ∀ a i, (π a i).val = (a i).val % d := fun a i => ZMod.val_natCast _ _
  -- E a ↔ E (π a)
  have hEπ : ∀ a : Cplx K M, E (fun i => (a i).val) ↔ E (fun i => (π a i).val) := by
    intro a; apply hE; intro i; rw [hπval, Nat.mod_mod]
  -- fibres
  have hfib : ∀ b : Cplx K d, (univ.filter (fun a : Cplx K M => π a = b)).card = (M / d) ^ K := by
    intro b
    have : univ.filter (fun a : Cplx K M => π a = b)
        = Fintype.piFinset (fun i => univ.filter (fun x : ZMod M => x.val % d = (b i).val)) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · intro h i; rw [← hπval, h]
      · intro h; funext i; apply ZMod.val_injective; rw [hπval, h i]
    rw [this, Fintype.card_piFinset]
    simp_rw [card_zmod_mod_eq M d _ hd hd0 (ZMod.val_lt _)]
    rw [Finset.prod_const, card_univ, Fintype.card_fin]
  have hcount : (univ.filter (fun a : Cplx K M => E (fun i => (a i).val))).card
      = (univ.filter (fun b : Cplx K d => E (fun i => (b i).val))).card * (M / d) ^ K := by
    rw [Finset.card_eq_sum_card_fiberwise (f := π) (t := univ.filter (fun b : Cplx K d => E (fun i => (b i).val)))
      (fun a ha => by
        simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha ⊢
        exact (hEπ a).1 ha)]
    rw [Finset.sum_congr rfl (g := fun _ => (M / d) ^ K) (fun b hb => by
      rw [← hfib b]
      congr 1; ext a
      simp only [mem_filter, mem_univ, true_and] at hb ⊢
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨(hEπ a).2 (by rw [h]; exact hb), h⟩)]
    rw [sum_const, smul_eq_mul]
  rw [hcount]
  push_cast
  obtain ⟨k, rfl⟩ := hd
  rw [Nat.mul_div_cancel_left _ hd0]
  push_cast
  ring

end E3
