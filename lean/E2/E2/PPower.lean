import E2.Cong10000

/-!
# Paper v22, Theorem 9.7 `thm:cong-ppower` (prime-power orders, `K = 3`)

For every finite set `P` of odd primes whose orders `d(p) = ord_p 2` are prime powers and every choice
of residues `r_p`, there are exponents `0 < a < b < c` with `2^a + 2^b + 2^c ≢ r_p (mod p)` for all
`p ∈ P`.

Structure (paper's proof):
* `exists_two`, `exists_three`: union bounds over exponent pairs/triples modulo a common period;
* `base_odd`, `base_two`: for one order base `q`, two draws (odd `q`, third exponent `≡ 0`) or three
  draws (`q = 2`) avoid all targets;
* `cong_ppower_of`: CRT across the coprime periods of different bases (decoupling), then shifts by
  the period make the exponents positive and distinct.
The analytic input is `TwoDraw`: for `c ≠ 0`, `N₂(c) ≤ t²/p + 4 t^{2/3}`, `t = ord_p 2`.
-/

open Finset

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong Erdos10.E2.AtomEnergy

/-- `t = ord_p 2`. -/
noncomputable def tt (p : ℕ) : ℕ := orderOf (2 : ZMod p)

/-- Ordered pairs `(i, j) ∈ (ℤ/t)²` with `2^i + 2^j = c`. -/
noncomputable def N2 (p : ℕ) (c : ZMod p) : ℕ :=
  (univ.filter fun k : Fin (tt p) × Fin (tt p) => (2 : ZMod p) ^ (k.1 : ℕ) + 2 ^ (k.2 : ℕ) = c).card

/-- Ordered triples with `2^i + 2^j + 2^k = c`. -/
noncomputable def N3 (p : ℕ) (c : ZMod p) : ℕ :=
  (univ.filter fun k : Fin (tt p) × Fin (tt p) × Fin (tt p) =>
    (2 : ZMod p) ^ (k.1 : ℕ) + 2 ^ (k.2.1 : ℕ) + 2 ^ (k.2.2 : ℕ) = c).card

/-- **The two-draw bound** (analytic input of 9.7): for `c ≠ 0`, `μ^{*2}(c) ≤ 1/p + 4 t^{−4/3}`. -/
def TwoDraw : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ c : ZMod p, c ≠ 0 →
    (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3)

theorem tt_pos (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : 0 < tt p := by
  have : Fact p.Prime := ⟨hp⟩
  unfold tt
  apply orderOf_pos_iff.mpr
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨p - 1, by have := hp.two_le; omega, ?_⟩
  exact ZMod.pow_card_sub_one_eq_one (two_ne_zero_of_odd p hp2)

theorem two_pow_tt (p : ℕ) : (2 : ZMod p) ^ tt p = 1 := pow_orderOf_eq_one _

/-! ## Counting lifts -/

theorem card_mod2_aux (t D : ℕ) (hD : 0 < D) (P : ℕ → ℕ → Prop) [∀ a b, Decidable (P a b)] :
    (univ.filter fun l : Fin (t * D) × Fin (t * D) => P (l.1 % D) (l.2 % D)).card =
      t ^ 2 * (univ.filter fun k : Fin D × Fin D => P k.1 k.2).card := by
  let e : Fin (t * D) ≃ Fin t × Fin D := finProdFinEquiv.symm
  have he : ∀ l : Fin (t * D), ((e l).2 : ℕ) = l % D := by
    intro l
    have h := finProdFinEquiv_apply_val (e l)
    simp only [e, Equiv.apply_symm_apply] at h
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e l).2.isLt]
  have h1 : (univ.filter fun l : Fin (t * D) × Fin (t * D) => P (l.1 % D) (l.2 % D)).card =
      (univ.filter fun uk : (Fin t × Fin t) × (Fin D × Fin D) => P uk.2.1 uk.2.2).card := by
    apply card_filter_equiv
      ⟨fun l => (((e l.1).1, (e l.2).1), ((e l.1).2, (e l.2).2)),
       fun uk => (e.symm (uk.1.1, uk.2.1), e.symm (uk.1.2, uk.2.2)),
       fun l => by simp, fun uk => by simp⟩
    intro l
    simp only [Equiv.coe_fn_mk, he]
  rw [h1]
  have h2 : (univ.filter fun uk : (Fin t × Fin t) × (Fin D × Fin D) => P uk.2.1 uk.2.2) =
      (univ : Finset (Fin t × Fin t)) ×ˢ (univ.filter fun k : Fin D × Fin D => P k.1 k.2) := by
    ext ⟨u, k⟩; simp
  rw [h2, Finset.card_product, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_mod2 (m D : ℕ) (hD : 0 < D) (hm : D ∣ m) (P : ℕ → ℕ → Prop)
    [∀ a b, Decidable (P a b)] :
    (univ.filter fun l : Fin m × Fin m => P (l.1 % D) (l.2 % D)).card =
      (m / D) ^ 2 * (univ.filter fun k : Fin D × Fin D => P k.1 k.2).card := by
  have hmt : m = m / D * D := (Nat.div_mul_cancel hm).symm
  rw [← card_mod2_aux (m / D) D hD P]
  apply card_filter_equiv
    ⟨fun l => (Fin.cast hmt l.1, Fin.cast hmt l.2),
     fun l => (Fin.cast hmt.symm l.1, Fin.cast hmt.symm l.2),
     fun l => by simp, fun l => by simp⟩
  intro l; simp

theorem card_bad2 (p : ℕ) (c : ZMod p) (m : ℕ) (ht : 0 < tt p) (hm : tt p ∣ m) :
    (univ.filter fun l : Fin m × Fin m => (2 : ZMod p) ^ (l.1 : ℕ) + 2 ^ (l.2 : ℕ) = c).card =
      (m / tt p) ^ 2 * N2 p c := by
  unfold N2
  rw [← card_mod2 m (tt p) ht hm (fun a b => (2 : ZMod p) ^ a + 2 ^ b = c)]
  congr 1; ext l
  simp only [mem_filter, mem_univ, true_and]
  rw [← pow_mod_of_pow_eq_one _ _ _ (two_pow_tt p), ← pow_mod_of_pow_eq_one _ _ _ (two_pow_tt p)]

theorem card_bad3 (p : ℕ) (c : ZMod p) (m : ℕ) (ht : 0 < tt p) (hm : tt p ∣ m) :
    (univ.filter fun l : Fin m × Fin m × Fin m =>
        (2 : ZMod p) ^ (l.1 : ℕ) + 2 ^ (l.2.1 : ℕ) + 2 ^ (l.2.2 : ℕ) = c).card =
      (m / tt p) ^ 3 * N3 p c := by
  unfold N3
  rw [← card_mod3' m (tt p) ht hm (fun a b d => (2 : ZMod p) ^ a + 2 ^ b + 2 ^ d = c)]
  congr 1; ext l
  simp only [mem_filter, mem_univ, true_and]
  rw [← pow_mod_of_pow_eq_one _ _ _ (two_pow_tt p), ← pow_mod_of_pow_eq_one _ _ _ (two_pow_tt p),
    ← pow_mod_of_pow_eq_one _ _ _ (two_pow_tt p)]

/-- **Union bound, two draws.** -/
theorem exists_two (S : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ tt p ∣ m) (c : ℕ → ℕ)
    (hsum : ∑ p ∈ S, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 < 1) :
    ∃ x y : ℕ, ∀ p ∈ S, (2 : ZMod p) ^ x + 2 ^ y ≠ (c p : ZMod p) := by
  let B : ℕ → Finset (Fin m × Fin m) := fun p =>
    univ.filter fun l => (2 : ZMod p) ^ (l.1 : ℕ) + 2 ^ (l.2 : ℕ) = (c p : ZMod p)
  have hB : ∀ p ∈ S, ((B p).card : ℝ) = (m : ℝ) ^ 2 * ((N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2) := by
    intro p hp
    obtain ⟨hpr, hp2, hdvd⟩ := hS p hp
    have ht := tt_pos p hpr hp2
    simp only [B]
    rw [card_bad2 p _ m ht hdvd]
    have : ((m / tt p : ℕ) : ℝ) * (tt p : ℝ) = m := by exact_mod_cast Nat.div_mul_cancel hdvd
    have ht' : (0 : ℝ) < tt p := by exact_mod_cast ht
    push_cast
    rw [← this]; field_simp
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hsub : (univ : Finset (Fin m × Fin m)) ⊆ S.biUnion B := by
    intro l _
    obtain ⟨p, hp, hl⟩ := hcon l.1 l.2
    exact mem_biUnion.mpr ⟨p, hp, by simp [B, hl]⟩
  have h1 : ((univ : Finset (Fin m × Fin m)).card : ℝ) ≤ ∑ p ∈ S, ((B p).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  rw [Finset.sum_congr rfl hB, ← Finset.mul_sum] at h1
  have h3 : ((univ : Finset (Fin m × Fin m)).card : ℝ) = (m : ℝ) ^ 2 := by
    simp [Finset.card_univ]; ring
  rw [h3] at h1
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  nlinarith

/-- **Union bound, three draws.** -/
theorem exists_three (S : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ tt p ∣ m) (c : ℕ → ℕ)
    (hsum : ∑ p ∈ S, (N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3 < 1) :
    ∃ x y z : ℕ, ∀ p ∈ S, (2 : ZMod p) ^ x + 2 ^ y + 2 ^ z ≠ (c p : ZMod p) := by
  let B : ℕ → Finset (Fin m × Fin m × Fin m) := fun p =>
    univ.filter fun l => (2 : ZMod p) ^ (l.1 : ℕ) + 2 ^ (l.2.1 : ℕ) + 2 ^ (l.2.2 : ℕ) = (c p : ZMod p)
  have hB : ∀ p ∈ S, ((B p).card : ℝ) = (m : ℝ) ^ 3 * ((N3 p (c p) : ℝ) / (tt p : ℝ) ^ 3) := by
    intro p hp
    obtain ⟨hpr, hp2, hdvd⟩ := hS p hp
    have ht := tt_pos p hpr hp2
    simp only [B]
    rw [card_bad3 p _ m ht hdvd]
    have : ((m / tt p : ℕ) : ℝ) * (tt p : ℝ) = m := by exact_mod_cast Nat.div_mul_cancel hdvd
    have ht' : (0 : ℝ) < tt p := by exact_mod_cast ht
    push_cast
    rw [← this]; field_simp
  by_contra hcon
  simp only [not_exists, not_forall, not_not] at hcon
  have hsub : (univ : Finset (Fin m × Fin m × Fin m)) ⊆ S.biUnion B := by
    intro l _
    obtain ⟨p, hp, hl⟩ := hcon l.1 l.2.1 l.2.2
    exact mem_biUnion.mpr ⟨p, hp, by simp [B, hl]⟩
  have h1 : ((univ : Finset (Fin m × Fin m × Fin m)).card : ℝ) ≤ ∑ p ∈ S, ((B p).card : ℝ) := by
    have := (card_le_card hsub).trans card_biUnion_le
    exact_mod_cast this
  rw [Finset.sum_congr rfl hB, ← Finset.mul_sum] at h1
  have h3 : ((univ : Finset (Fin m × Fin m × Fin m)).card : ℝ) = (m : ℝ) ^ 3 := by
    simp [Finset.card_univ]; ring
  rw [h3] at h1
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 3 := by positivity
  nlinarith

end Erdos10.E2.PPower
