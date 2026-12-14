import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Chebyshev

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`: the atom lemma

For a finite set `H` in a field and nonzero `c₁, c₂, c₃`, let
`N(r) = #{(z, x, y) ∈ H³ : c₁x + c₂y + c₃z = r}` and `E(H) = #{(a, b, c, d) ∈ H⁴ : a + b = c + d}`.
Then `N(r) ≤ |H|²` (`atom_le_sq`) and `N(r)² ≤ |H| · E(H)` (`atom_sq_le_energy`).
For `H` a coset of the subgroup of order `d` this is the paper's atom bound
`Pr(c₁x + c₂y + c₃z = r) ≤ min(1/d, √E(H)/d^{5/2})`, used at every removal of the peeling.
-/

namespace Erdos10.E9.Atom

open Finset

variable {F : Type*} [Field F] [DecidableEq F]

/-- Two-term representation count `f(s) = #{(x, y) ∈ H² : c₁x + c₂y = s}`. -/
def rep2 (H : Finset F) (c₁ c₂ s : F) : ℕ :=
  ((H ×ˢ H).filter fun t => c₁ * t.1 + c₂ * t.2 = s).card

/-- `N(r)`: solutions `(z, (x, y))` of `c₁x + c₂y + c₃z = r` in `H³`. -/
def atom (H : Finset F) (c₁ c₂ c₃ r : F) : ℕ :=
  ((H ×ˢ (H ×ˢ H)).filter fun t => c₁ * t.2.1 + c₂ * t.2.2 + c₃ * t.1 = r).card

/-- Additive energy `E(H)`. -/
def energy (H : Finset F) : ℕ :=
  (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun t => t.1.1 + t.1.2 = t.2.1 + t.2.2).card

theorem atom_eq_sum (H : Finset F) (c₁ c₂ c₃ r : F) :
    atom H c₁ c₂ c₃ r = ∑ z ∈ H, rep2 H c₁ c₂ (r - c₃ * z) := by
  unfold atom rep2
  rw [card_filter, sum_product]
  refine sum_congr rfl fun z _ => ?_
  rw [card_filter]
  refine sum_congr rfl fun t _ => ?_
  congr 1
  apply propext
  constructor <;> intro h <;> linear_combination h

theorem atom_le_sq (H : Finset F) (c₁ c₂ c₃ r : F) (h₃ : c₃ ≠ 0) :
    atom H c₁ c₂ c₃ r ≤ H.card ^ 2 := by
  unfold atom
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun t => t.2)
  · intro t ht
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ht
    simp only [coe_product, Set.mem_prod, mem_coe]
    exact ⟨ht.1.2.1, ht.1.2.2⟩
  · intro t ht t' ht' heq
    simp only [coe_filter, Set.mem_ofPred_eq, mem_product] at ht ht'
    have h2 : t.2 = t'.2 := heq
    have : c₃ * t.1 = c₃ * t'.1 := by
      have e1 := ht.2; have e2 := ht'.2
      rw [h2] at e1
      linear_combination e1 - e2
    exact Prod.ext (mul_left_cancel₀ h₃ this) h2

/-- `Σ_{s ∈ T} #{a ∈ A : φ a = s}² ≤ #{(a, a') ∈ A² : φ a = φ a'}` for any finite `T`. -/
theorem sum_sq_fiber_le {α β : Type*} [DecidableEq α] [DecidableEq β] (A : Finset α) (φ : α → β)
    (T : Finset β) :
    ∑ s ∈ T, (A.filter fun a => φ a = s).card ^ 2 ≤
      ((A ×ˢ A).filter fun p => φ p.1 = φ p.2).card := by
  have h1 : ∀ s, (A.filter fun a => φ a = s).card ^ 2 =
      ((A ×ˢ A).filter fun p => φ p.1 = s ∧ φ p.2 = s).card := by
    intro s; rw [sq, ← card_product]; congr 1; ext p; simp only [mem_product, mem_filter]; tauto
  simp_rw [h1]
  rw [← card_biUnion]
  · apply card_le_card
    intro p hp
    simp only [mem_biUnion, mem_filter] at hp ⊢
    obtain ⟨s, _, hp, h1, h2⟩ := hp
    exact ⟨hp, h1.trans h2.symm⟩
  · intro s _ s' _ hss'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro p hp hp'
    simp only [mem_filter] at hp hp'
    exact hss' (hp.2.1.symm.trans hp'.2.1)

/-- Difference count `D(u) = #{(x, x') ∈ H² : x - x' = u}`. -/
def diff (H : Finset F) (u : F) : ℕ := ((H ×ˢ H).filter fun t => t.1 - t.2 = u).card

theorem energy_eq_diff (H : Finset F) :
    energy H = (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter fun p => p.1.1 - p.1.2 = p.2.1 - p.2.2).card := by
  unfold energy
  apply card_nbij' (fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
    (fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1)))
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.1.2.2, hp.1.1.2⟩, by linear_combination hp.2⟩
  · intro p hp
    simp only [coe_filter, mem_product, Set.mem_ofPred_eq] at hp ⊢
    exact ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, hp.1.1.2, hp.1.2.1⟩, by linear_combination hp.2⟩
  · intro p _; rfl
  · intro p _; rfl

theorem sum_diff_sq_le (H : Finset F) (V : Finset F) :
    ∑ u ∈ V, diff H u ^ 2 ≤ energy H := by
  rw [energy_eq_diff]; exact sum_sq_fiber_le (H ×ˢ H) (fun t => t.1 - t.2) V

/-- `#{c₁x + c₂y = c₁x' + c₂y'} ≤ E(H)`. -/
theorem rep_pairs_le_energy (H : Finset F) (c₁ c₂ : F) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) :
    (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
      fun p => c₁ * p.1.1 + c₂ * p.1.2 = c₁ * p.2.1 + c₂ * p.2.2).card ≤ energy H := by
  set lam := c₁ / c₂ with hlam
  have hlam0 : lam ≠ 0 := div_ne_zero h₁ h₂
  set A := H ×ˢ H
  -- re-parametrize as λ (x - x') = y' - y
  have hQ : (((H ×ˢ H) ×ˢ (H ×ˢ H)).filter
      fun p => c₁ * p.1.1 + c₂ * p.1.2 = c₁ * p.2.1 + c₂ * p.2.2).card =
      ((A ×ˢ A).filter fun p => lam * (p.1.1 - p.1.2) = p.2.1 - p.2.2).card := by
    apply card_nbij' (fun p => ((p.1.1, p.2.1), (p.2.2, p.1.2)))
      (fun p => ((p.1.1, p.2.2), (p.1.2, p.2.1)))
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, A] at hp ⊢
      refine ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, hp.1.2.2, hp.1.1.2⟩, ?_⟩
      rw [hlam]; field_simp; linear_combination hp.2
    · intro p hp
      simp only [coe_filter, mem_product, Set.mem_ofPred_eq, A] at hp ⊢
      refine ⟨⟨⟨hp.1.1.1, hp.1.2.2⟩, hp.1.1.2, hp.1.2.1⟩, ?_⟩
      have := hp.2; rw [hlam] at this; field_simp at this; linear_combination this
    · intro p _; rfl
    · intro p _; rfl
  rw [hQ]
  -- Q = Σ_{s ∈ A} D(λ φ s) = Σ_{u ∈ U} D(u) D(λ u)
  have hsum : ((A ×ˢ A).filter fun p => lam * (p.1.1 - p.1.2) = p.2.1 - p.2.2).card =
      ∑ s ∈ A, diff H (lam * (s.1 - s.2)) := by
    rw [card_filter, sum_product]
    refine sum_congr rfl fun s _ => ?_
    rw [diff, card_filter]
    refine sum_congr rfl fun t _ => ?_
    simp only [eq_comm]
  rw [hsum]
  set U := A.image fun s => s.1 - s.2
  have hfib := sum_fiberwise_of_maps_to (s := A) (t := U) (g := fun s => s.1 - s.2)
    (fun s hs => mem_image_of_mem _ hs) (fun s => diff H (lam * (s.1 - s.2)))
  rw [← hfib]
  have hinner : ∀ u ∈ U, ∑ s ∈ A with s.1 - s.2 = u, diff H (lam * (s.1 - s.2)) =
      diff H u * diff H (lam * u) := by
    intro u _
    rw [sum_congr rfl (fun s hs => by rw [(mem_filter.mp hs).2]), sum_const, smul_eq_mul]
    rfl
  rw [sum_congr rfl hinner]
  have hamgm : ∀ u ∈ U, 2 * (diff H u * diff H (lam * u)) ≤ diff H u ^ 2 + diff H (lam * u) ^ 2 :=
    fun u _ => by nlinarith [sq_nonneg ((diff H u : ℤ) - diff H (lam * u))]
  have h2 : 2 * ∑ u ∈ U, diff H u * diff H (lam * u) ≤
      ∑ u ∈ U, diff H u ^ 2 + ∑ u ∈ U, diff H (lam * u) ^ 2 := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum hamgm
  have h3 : ∑ u ∈ U, diff H (lam * u) ^ 2 ≤ energy H := by
    have : ∑ u ∈ U, diff H (lam * u) ^ 2 = ∑ v ∈ U.image (lam * ·), diff H v ^ 2 := by
      rw [Finset.sum_image (s := U) (g := fun x => lam * x)
        (by intro x _ y _ hxy; exact mul_left_cancel₀ hlam0 hxy)]
    rw [this]; exact sum_diff_sq_le H _
  have h4 := sum_diff_sq_le H U
  omega

theorem atom_sq_le_energy (H : Finset F) (c₁ c₂ c₃ r : F) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0)
    (h₃ : c₃ ≠ 0) : atom H c₁ c₂ c₃ r ^ 2 ≤ H.card * energy H := by
  rw [atom_eq_sum]
  have hcs : (∑ z ∈ H, rep2 H c₁ c₂ (r - c₃ * z)) ^ 2 ≤
      H.card * ∑ z ∈ H, rep2 H c₁ c₂ (r - c₃ * z) ^ 2 := sq_sum_le_card_mul_sum_sq
  refine hcs.trans (Nat.mul_le_mul_left _ ?_)
  have himg : ∑ z ∈ H, rep2 H c₁ c₂ (r - c₃ * z) ^ 2 =
      ∑ s ∈ H.image (fun z => r - c₃ * z), rep2 H c₁ c₂ s ^ 2 := by
    rw [sum_image]; intro x _ y _ hxy
    have : c₃ * x = c₃ * y := by simpa using hxy
    exact mul_left_cancel₀ h₃ this
  rw [himg]
  exact (sum_sq_fiber_le (H ×ˢ H) (fun t => c₁ * t.1 + c₂ * t.2) _).trans
    (rep_pairs_le_energy H c₁ c₂ h₁ h₂)

end Erdos10.E9.Atom
