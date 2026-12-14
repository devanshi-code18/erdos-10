import E3.HUBridge
import E3.HeadLift

/-!
# Theorem 10.20 (3b), upper half: one-test hit probabilities

* `probC_hitC_eq_hitProb`: `U(B_p)` computed modulo any multiple of `ord_p 2` is `hitProb`.
* `hitProb_eq_atom`: `hitProb` is the atom probability of the subgroup atom lemma for
  `⟨2⟩ ⊆ 𝔽_p^×` with all cosets trivial.
* `hitProb_le_sparse`: for sparse `p` (`ord_p(2)^{10} ≤ p`), `hitProb K p t ≤ C_A ord_p(2)^{-4}`
  (atom lemma at `A = 4`, second part).
-/

namespace E3

namespace HU

open Finset

/-- The hit predicate on residue tuples. -/
def hitN (p : ℕ) (t : ℕ → ℕ) {K : ℕ} (x : Fin K → ℕ) : Prop := (∑ i, 2 ^ x i) % p = t p % p

instance {K : ℕ} (p : ℕ) (t : ℕ → ℕ) : DecidablePred (hitN (K := K) p t) := by
  unfold hitN; infer_instance

lemma probC_hitC_eq_hitProb (K M p : ℕ) [NeZero M] (hp : p.Prime) (hp2 : p ≠ 2) (t : ℕ → ℕ)
    (hM : ord2 p ∣ M) : probC (hitC (K := K) (M := M) p t) = hitProb K p t := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hd := ord2_pos_of_odd (hp.odd_of_ne_two hp2)
  haveI : NeZero (ord2 p) := ⟨hd.ne'⟩
  have h1 := count_lift K (ord2 p) M hM (hitN p t)
    (fun x y hxy => hit_congr_of_ord_dvd (dvd_refl _) x y hxy (t p))
  have h2 := card_fin_eq_cplx K (ord2 p) (hitN p t)
  unfold probC cntC hitProb
  have e1 : univ.filter (hitC (K := K) (M := M) p t) = univ.filter (fun a : Cplx K M => hitN p t (fun i => (a i).val)) := rfl
  have e2 : univ.filter (fun c : Fin K → Fin (ord2 p) => (∑ i, 2 ^ (c i : ℕ)) % p = t p % p)
      = univ.filter (fun c : Fin K → Fin (ord2 p) => hitN p t (fun i => (c i : ℕ))) := rfl
  rw [e1, e2, h2]
  have hMr : (0 : ℝ) < (M : ℝ) ^ K := by
    have : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
    positivity
  have hdr : (0 : ℝ) < (ord2 p : ℝ) ^ K := by
    have : (0 : ℝ) < ord2 p := by exact_mod_cast hd
    positivity
  rw [div_eq_div_iff hMr.ne' hdr.ne']
  exact h1

lemma ord2_ge_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 2 ≤ ord2 p := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  have hpos := ord2_pos_of_odd (hp.odd_of_ne_two hp2)
  by_contra h
  have h1 : ord2 p = 1 := by omega
  have h2 : (2 : ZMod p) = 1 := by
    have := pow_orderOf_eq_one (2 : ZMod p)
    unfold ord2 at h1; rw [h1, pow_one] at this; exact this
  have h3 : ((2 : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by exact_mod_cast h2
  rw [ZMod.natCast_eq_natCast_iff'] at h3
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  omega

open Classical in
/-- `hitProb` as an atom probability over `⟨2⟩ ⊆ 𝔽_p^×`. -/
lemma card_hit_eq_atom (K p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (t : ℕ → ℕ) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    (univ.filter (fun c : Fin K → Fin (ord2 p) => (∑ i, 2 ^ (c i : ℕ)) % p = t p % p)).card
      = (univ.filter (fun h : Fin K → Subgroup.zpowers (isUnit_two_of_odd (hp.odd_of_ne_two hp2)).unit =>
          ∑ i, ((((1 : Fin K → (ZMod p)ˣ) i * (h i : (ZMod p)ˣ) : (ZMod p)ˣ)) : ZMod p) = ((t p : ℕ) : ZMod p))).card := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set u := (isUnit_two_of_odd (hp.odd_of_ne_two hp2)).unit
  have hu : (u : ZMod p) = 2 := IsUnit.unit_spec _
  have hfin : IsOfFinOrder u := isOfFinOrder_of_finite u
  have hord : orderOf u = ord2 p := orderOf_unit_two (hp.odd_of_ne_two hp2)
  let e : Fin (ord2 p) ≃ Subgroup.zpowers u := (finCongr hord.symm).trans (finEquivZPowers hfin)
  have he : ∀ j, ((e j : (ZMod p)ˣ) : ZMod p) = 2 ^ (j : ℕ) := by
    intro j
    simp only [e, Equiv.trans_apply, finEquivZPowers_apply, finCongr_apply, Fin.val_cast]
    rw [Units.val_pow_eq_pow_val, hu]
  refine Finset.card_bij (fun c _ => fun i => e (c i)) ?_ ?_ ?_
  · intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc ⊢
    simp only [Pi.one_apply, one_mul, he]
    have : ((∑ i, 2 ^ (c i : ℕ) : ℕ) : ZMod p) = ((t p : ℕ) : ZMod p) :=
      (ZMod.natCast_eq_natCast_iff' _ _ _).2 hc
    push_cast at this; exact this
  · intro c _ c' _ h
    funext i
    exact e.injective (congrFun h i)
  · intro h hh
    refine ⟨fun i => e.symm (h i), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and] at hh ⊢
      simp only [Pi.one_apply, one_mul] at hh
      rw [← ZMod.natCast_eq_natCast_iff']
      push_cast
      rw [← hh]
      refine sum_congr rfl (fun i _ => ?_)
      rw [← he, Equiv.apply_symm_apply]
    · funext i; simp

/-- **Sparse one-test bound** (atom lemma at `A = 4`). -/
lemma hitProb_le_sparse (hA : AtomLemma) :
    ∃ (K_A : ℕ) (C_A : ℝ), ∀ K : ℕ, K_A ≤ K → Even K → ∀ (p : ℕ), p.Prime → p ≠ 2 →
      (ord2 p : ℝ) ^ 10 ≤ p → ∀ t : ℕ → ℕ, hitProb K p t ≤ C_A * (ord2 p : ℝ) ^ (-4 : ℝ) := by
  obtain ⟨K_A, C_A, _, hat⟩ := hA 4 (by norm_num)
  refine ⟨K_A, C_A, fun K hK hKe p hp hp2 hsp t => ?_⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  set u := (isUnit_two_of_odd (hp.odd_of_ne_two hp2)).unit
  have hcard : Nat.card (Subgroup.zpowers u) = ord2 p := by
    rw [Nat.card_zpowers, orderOf_unit_two (hp.odd_of_ne_two hp2)]
  have h2 : 2 ≤ Nat.card (Subgroup.zpowers u) := by rw [hcard]; exact ord2_ge_two hp hp2
  have hb := (hat p hp hp2 (Subgroup.zpowers u) h2 K hK hKe 1 ((t p : ℕ) : ZMod p)).2
  rw [hcard] at hb
  have hsp' : (ord2 p : ℝ) ^ (2 * (4 : ℝ) + 2) ≤ p := by
    rw [show (2 * (4 : ℝ) + 2) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact hsp
  have := hb hsp'
  unfold hitProb
  classical
  rw [card_hit_eq_atom K p hp hp2 t]
  convert this using 3

end HU

end E3
