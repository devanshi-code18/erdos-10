import ErdosE0.Step1Gen

/-!
# Theorem 9.4, Step 1: mixing on a fixed finite set of primes

For a fixed finite set `F` of odd primes (all of `Q`-smooth order) contained in the structure set,
the `K`-fold sum `∑ 2^{a_k}` with `a_k` uniform in block `0` is close to uniform modulo
`N = ∏_{p∈F} p`: for any `T ⊆ F` and residues, the probability of avoiding `r_p` at every
`p ∈ T` is at least `∏_{p∈T}(1 − 1/p) − N λ^K` with `λ < 1` depending only on `F`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable (F : Finset ℕ)

/-- `N = ∏_{p ∈ F} p`. -/
def NF : ℕ := ∏ i : F, (i : ℕ)

variable {F}

theorem NF_pos (hF : ∀ p ∈ F, p.Prime) : 0 < NF F :=
  Finset.prod_pos fun i _ => (hF i i.2).pos

theorem coprime_two_NF (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) : Nat.Coprime 2 (NF F) := by
  unfold NF
  apply Nat.Coprime.prod_right
  intro i _
  exact (Nat.coprime_primes Nat.prime_two (hF i i.2).1).2 (hF i i.2).2.symm

theorem pairwise_coprime_F (hF : ∀ p ∈ F, p.Prime) :
    Pairwise (Function.onFun Nat.Coprime (fun i : F => (i : ℕ))) := by
  intro i j hij
  exact (Nat.coprime_primes (hF i i.2) (hF j j.2)).2 (fun h => hij (Subtype.ext h))

/-- The CRT isomorphism `ZMod N ≃ ∏_{p∈F} ZMod p`. -/
noncomputable def crtF (hF : ∀ p ∈ F, p.Prime) : ZMod (NF F) ≃+* ((i : F) → ZMod (i : ℕ)) :=
  ZMod.prodEquivPi (fun i : F => (i : ℕ)) (pairwise_coprime_F hF)

theorem crtF_apply (hF : ∀ p ∈ F, p.Prime) (y : ZMod (NF F)) (i : F) :
    crtF hF y i = ZMod.castHom (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)) (ZMod (i : ℕ)) y :=
  ZMod.prodEquivPi_apply _ _ _ _

/-- `2` as a unit modulo `N`. -/
noncomputable def g2 (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) : (ZMod (NF F))ˣ :=
  ZMod.unitOfCoprime 2 (coprime_two_NF hF)

theorem g2_val (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) : ((g2 hF : (ZMod (NF F))ˣ) : ZMod (NF F)) = 2 := by
  simp [g2, ZMod.unitOfCoprime]

/-- `2^n = 1` modulo `N` as soon as `d(p) ∣ n` for every `p ∈ F`. -/
theorem g2_pow_eq_one (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) {n : ℕ} (hn : ∀ p ∈ F, ordTwo p ∣ n) :
    g2 hF ^ n = 1 := by
  have hF' : ∀ p ∈ F, p.Prime := fun p hp => (hF p hp).1
  ext
  rw [Units.val_pow_eq_pow_val, g2_val, Units.val_one]
  apply (crtF hF').injective
  rw [map_pow, map_one, map_ofNat]
  funext i
  rw [Pi.pow_apply, Pi.one_apply]
  show (2 : ZMod (i : ℕ)) ^ n = 1
  rw [← orderOf_dvd_iff_pow_eq_one]
  exact hn i i.2

theorem orderOf_g2_dvd (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) {n : ℕ} (hn : ∀ p ∈ F, ordTwo p ∣ n) :
    orderOf (g2 hF) ∣ n :=
  orderOf_dvd_of_pow_eq_one (g2_pow_eq_one hF hn)

theorem orderOf_g2_smooth (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) {Q : ℕ}
    (hsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q) :
    ∀ q, q.Prime → q ∣ orderOf (g2 hF) → q ≤ Q := by
  intro q hq hqd
  have h1 : orderOf (g2 hF) ∣ ∏ p ∈ F, ordTwo p :=
    orderOf_g2_dvd hF (fun p hp => Finset.dvd_prod_of_mem _ hp)
  obtain ⟨p, hp, hqp⟩ := hq.prime.exists_mem_finset_dvd (hqd.trans h1)
  exact hsm p hp q hq hqp

/-- Distinct unit complex numbers have `|a + b| < 2`. -/
theorem norm_add_lt_two {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : a ≠ b) : ‖a + b‖ < 2 := by
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
    have := parallelogram_law_with_norm ℝ a b
    rw [ha, hb] at this
    linarith
  have hpos : 0 < ‖a - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hab)
  have : ‖a + b‖ ^ 2 < 4 := by nlinarith
  nlinarith [norm_nonneg (a + b)]

/-- `μ̂_{⟨2⟩}(t) < 1` for `t ≠ 0` modulo an odd `N ≥ 3`. -/
theorem muHat_zpowers_lt_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (g : (ZMod n)ˣ)
    (hg : (g : ZMod n) = 2) (t : ZMod n) (ht : t ≠ 0) : muHat (Subgroup.zpowers g) t < 1 := by
  classical
  set H := Subgroup.zpowers g
  have hd : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  unfold muHat
  rw [div_lt_one hd]
  have h1 : (1 : (ZMod n)ˣ) ∈ subFinset H := by simp [subFinset, H.one_mem]
  have hgm : g ∈ subFinset H := by simp [subFinset, H, Subgroup.mem_zpowers]
  have hne : (1 : (ZMod n)ˣ) ≠ g := by
    intro h
    have : ((1 : (ZMod n)ˣ) : ZMod n) = (g : ZMod n) := by rw [h]
    rw [hg, Units.val_one] at this
    have h2 : ((1 : ℕ) : ZMod n) = ((2 : ℕ) : ZMod n) := by exact_mod_cast this
    rw [ZMod.natCast_eq_natCast_iff'] at h2
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h2
    omega
  unfold expSum
  rw [← Finset.add_sum_erase _ _ h1, ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, hgm⟩)]
  have hψ : ∀ x : ZMod n, ‖(ZMod.stdAddChar x : ℂ)‖ = 1 := fun x => by
    rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  have hdiff : (ZMod.stdAddChar (t * ((1 : (ZMod n)ˣ) : ZMod n)) : ℂ) ≠
      ZMod.stdAddChar (t * (g : ZMod n)) := by
    rw [Units.val_one, mul_one, hg]
    intro h
    have h2 : (ZMod.stdAddChar (t * 2) : ℂ) = ZMod.stdAddChar t * ZMod.stdAddChar t := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    rw [h2] at h
    have h3 : (ZMod.stdAddChar t : ℂ) = 1 := by
      have hne0 : (ZMod.stdAddChar t : ℂ) ≠ 0 := by
        intro h0; have := hψ t; rw [h0, norm_zero] at this; norm_num at this
      exact mul_left_cancel₀ hne0 (h.symm.trans (mul_one _).symm)
    have h4 : (ZMod.stdAddChar t : ℂ) = ZMod.stdAddChar (0 : ZMod n) := by
      rw [h3, AddChar.map_zero_eq_one]
    simp only [ZMod.stdAddChar_apply] at h4
    exact ht (ZMod.injective_toCircle (Subtype.ext (by exact_mod_cast h4)))
  calc ‖ZMod.stdAddChar (t * ((1 : (ZMod n)ˣ) : ZMod n)) + (ZMod.stdAddChar (t * (g : ZMod n)) +
        ∑ x ∈ ((subFinset H).erase 1).erase g, (ZMod.stdAddChar (t * (x : ZMod n)) : ℂ))‖
      ≤ ‖(ZMod.stdAddChar (t * ((1 : (ZMod n)ˣ) : ZMod n)) : ℂ) + ZMod.stdAddChar (t * (g : ZMod n))‖ +
          ∑ x ∈ ((subFinset H).erase 1).erase g, ‖(ZMod.stdAddChar (t * (x : ZMod n)) : ℂ)‖ := by
        rw [← add_assoc]
        exact (norm_add_le _ _).trans (by gcongr; exact norm_sum_le _ _)
    _ < 2 + (((subFinset H).erase 1).erase g).card := by
        rw [Finset.sum_congr rfl (fun x _ => hψ _), Finset.sum_const, nsmul_eq_mul, mul_one]
        gcongr
        exact norm_add_lt_two (hψ _) (hψ _) hdiff
    _ = Nat.card H := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hne.symm, hgm⟩),
          Finset.card_erase_of_mem h1, card_subFinset]
        have : 2 ≤ Nat.card H := by
          have := Finset.card_le_card (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 hgm))
          rw [Finset.card_insert_of_notMem (by simpa using hne), Finset.card_singleton,
            card_subFinset] at this
          exact this
        push_cast [Nat.sub_sub, this]
        ring

end Erdos10.E0.Avoid

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort

variable {F : Finset ℕ}

open Classical in
/-- The avoidance set modulo `N`. -/
noncomputable def Eset (hF : ∀ p ∈ F, p.Prime) [NeZero (NF F)] (T : Finset ℕ) (r : ℕ → ℕ) :
    Finset (ZMod (NF F)) :=
  Finset.univ.filter (fun y => ∀ i : F, (i : ℕ) ∈ T → crtF hF y i ≠ ((r i : ℕ) : ZMod (i : ℕ)))

theorem card_Eset (hF : ∀ p ∈ F, p.Prime) [NeZero (NF F)] {T : Finset ℕ} (hT : T ⊆ F) (r : ℕ → ℕ) :
    ((Eset hF T r).card : ℝ) / (NF F : ℝ) = ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  classical
  have hnz : ∀ i : F, NeZero (i : ℕ) := fun i => ⟨(hF i i.2).ne_zero⟩
  have hNpos : (0 : ℝ) < NF F := by exact_mod_cast NF_pos hF
  have e1 : (Eset hF T r).card = (Fintype.piFinset (fun i : F =>
      if (i : ℕ) ∈ T then (Finset.univ : Finset (ZMod (i : ℕ))).erase ((r i : ℕ) : ZMod (i : ℕ))
      else Finset.univ)).card := by
    apply Finset.card_nbij' (fun y => crtF hF y) (fun z => (crtF hF).symm z)
    · intro y hy
      simp only [Eset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hy
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      intro i
      split_ifs with hi
      · simpa using hy i hi
      · simp
    · intro z hz
      rw [Finset.mem_coe, Fintype.mem_piFinset] at hz
      simp only [Eset, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
      intro i hi
      have := hz i
      rw [if_pos hi] at this
      simpa using this
    · intro y _; simp
    · intro z _; simp
  rw [e1, Fintype.card_piFinset]
  have e2 : ∀ i : F, ((if (i : ℕ) ∈ T then (Finset.univ : Finset (ZMod (i : ℕ))).erase ((r i : ℕ) : ZMod (i : ℕ))
      else Finset.univ).card : ℝ) = (if (i : ℕ) ∈ T then (1 - 1 / (i : ℝ)) else 1) * (i : ℝ) := by
    intro i
    have hi0 : (0 : ℝ) < (i : ℕ) := by exact_mod_cast (hF i i.2).pos
    split_ifs with h
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card,
        Nat.cast_sub (hF i i.2).one_lt.le, Nat.cast_one]
      field_simp
    · rw [Finset.card_univ, ZMod.card, one_mul]
  push_cast
  rw [Finset.prod_congr rfl (fun i _ => e2 i), Finset.prod_mul_distrib, NF]
  push_cast
  have hne : (∏ i : F, ((i : ℕ) : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i _ => by exact_mod_cast (hF i i.2).ne_zero)
  rw [mul_div_assoc, div_self hne, mul_one]
  rw [Finset.prod_coe_sort F (fun p => if p ∈ T then (1 - 1 / (p : ℝ)) else 1)]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
  congr 1
  ext p
  simp only [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨hT h, h⟩⟩

variable {P : Finset ℕ} {Q K : ℕ} [NeZero (bigM P)]

theorem crtF_two_pow_sum (hF : ∀ p ∈ F, p.Prime) {M : ℕ} (a : Fin K → ZMod M) (i : F) :
    crtF hF (∑ k, (2 : ZMod (NF F)) ^ (a k).val) i = ∑ k, (2 : ZMod (i : ℕ)) ^ (a k).val := by
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_pow, map_ofNat, Pi.pow_apply]
  rfl

open Classical in
/-- **Mixing in block `0`**: avoiding `r_p` for all `p ∈ T ⊆ F` has probability at least
`∏_{p∈T}(1 − 1/p) − N λ^K`, for any `λ ≥ μ̂_{⟨2⟩}(t)`, `t ≠ 0`. -/
theorem mixing_block0 (hP : OddPrimes P) (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2) (hFP : F ⊆ P)
    (hsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q) {T : Finset ℕ} (hT : T ⊆ F)
    (r : ℕ → ℕ) (lam : ℝ) (hlam0 : 0 ≤ lam)
    (hlam : ∀ t : ZMod (NF F), t ≠ 0 →
      haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (hF p hp).1).ne'⟩
      muHat (Subgroup.zpowers (g2 hF)) t ≤ lam) :
    ∏ p ∈ T, (1 - 1 / (p : ℝ)) - (NF F : ℝ) * lam ^ K ≤
      ((S P Q K 0).filter (fun v => ∀ p ∈ T,
          ¬ Ev r p (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v : Fin 1 → Fin K → ZMod (bigM P)))).card /
        ((S P Q K 0).card : ℝ) := by
  have hF' : ∀ p ∈ F, p.Prime := fun p hp => (hF p hp).1
  haveI : NeZero (NF F) := ⟨(NF_pos hF').ne'⟩
  have hNpos : (0 : ℝ) < NF F := by exact_mod_cast NF_pos hF'
  set g := g2 hF
  have hgM : orderOf g ∣ bigM P := orderOf_g2_dvd hF (fun p hp => ordTwo_dvd_bigM (hFP hp))
  have hH : imgSubG g hgM (Iblk P Q 0) = Subgroup.zpowers g :=
    imgSubG_block0 hP g hgM (orderOf_g2_smooth hF hsm)
  set E := Eset hF' T r
  -- the event in terms of the sum modulo N
  have hev : ∀ v ∈ S P Q K 0, (∀ p ∈ T, ¬ Ev r p (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v :
      Fin 1 → Fin K → ZMod (bigM P))) ↔ ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) ∈ E := by
    intro v _
    have hsum : ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) =
        ∑ k, (2 : ZMod (NF F)) ^ (v k).val := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_mul, powg, Units.val_pow_eq_pow_val, g2_val]
    rw [hsum]
    simp only [E, Eset, Finset.mem_filter, Finset.mem_univ, true_and, crtF_two_pow_sum]
    have hexpo : ∀ k, expo (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v :
        Fin 1 → Fin K → ZMod (bigM P)) k = v k := by
      intro k; rw [expo_snoc]; simp [expo]
    simp only [Ev, hexpo]
    constructor
    · intro h i hi; exact h i hi
    · intro h p hp; exact h ⟨p, hT hp⟩ hp
  rw [Finset.filter_congr hev]
  -- fibrewise over y ∈ E
  have hfib : ((S P Q K 0).filter (fun v => ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) ∈ E)).card
      = ∑ y ∈ E, ((S P Q K 0).filter (fun v => ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) = y)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun v : Fin K → ZMod (bigM P) =>
        ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)))
      (s := (S P Q K 0).filter (fun v => ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) ∈ E))
      (t := E) (fun v hv => by simpa using (Finset.mem_filter.1 hv).2)]
    refine Finset.sum_congr rfl fun y hy => ?_
    congr 1
    ext v
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hy⟩, h2⟩
  rw [hfib, Nat.cast_sum, Finset.sum_div]
  have hS : (S P Q K 0).card = (finI (Iblk P Q 0)).card ^ K := by
    rw [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hterm : ∀ y ∈ E, 1 / (NF F : ℝ) - lam ^ K ≤
      (((S P Q K 0).filter (fun v => ∑ k, (1 : ZMod (NF F)) * (powg g (v k) : ZMod (NF F)) = y)).card : ℝ)
        / (S P Q K 0).card := by
    intro y _
    rw [hS]; push_cast
    have hc := count_blockG g hgM (Iblk P Q 0) (fun _ : Fin K => (1 : ZMod (NF F))) y
    rw [show S P Q K 0 = Fintype.piFinset fun _ : Fin K => finI (Iblk P Q 0) from rfl, hc, hH]
    refine le_trans ?_ (prob_ge_fourier (Subgroup.zpowers g) y)
    have hb : (1 / (NF F : ℝ)) * ∑ t ∈ (Finset.univ.erase (0 : ZMod (NF F))),
        muHat (Subgroup.zpowers g) t ^ K ≤ lam ^ K := by
      calc (1 / (NF F : ℝ)) * ∑ t ∈ (Finset.univ.erase (0 : ZMod (NF F))), muHat (Subgroup.zpowers g) t ^ K
          ≤ (1 / (NF F : ℝ)) * ∑ t ∈ (Finset.univ.erase (0 : ZMod (NF F))), lam ^ K := by
            gcongr with t ht
            · exact muHat_nonneg _ _
            · exact hlam t (Finset.ne_of_mem_erase ht)
        _ ≤ (1 / (NF F : ℝ)) * ((NF F : ℝ) * lam ^ K) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            gcongr
            rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
            exact_mod_cast Nat.sub_le _ 1
        _ = lam ^ K := by field_simp
    linarith
  calc ∏ p ∈ T, (1 - 1 / (p : ℝ)) - (NF F : ℝ) * lam ^ K
      = (E.card : ℝ) / NF F - (NF F : ℝ) * lam ^ K := by rw [card_Eset hF' hT r]
    _ ≤ ∑ y ∈ E, (1 / (NF F : ℝ) - lam ^ K) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_sub, mul_one_div]
        have hE : (E.card : ℝ) ≤ NF F := by
          have := Finset.card_le_univ E
          rw [ZMod.card] at this
          exact_mod_cast this
        have : 0 ≤ lam ^ K := by positivity
        nlinarith
    _ ≤ _ := Finset.sum_le_sum hterm

end Erdos10.E0.Avoid
