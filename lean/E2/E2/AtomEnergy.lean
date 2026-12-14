import Mathlib

/-!
# Theorem 9.9 `thm:cong-10000`: the atom bounds for random coset elements

`g` of order `d` in `𝔽_p^*` (`k ↦ g^k` injective on `Fin d`), `H = ⟨g⟩`, nonzero `c₁, c₂, c₃`.
`N3 r = #{(k₁,k₂,k₃) ∈ (ℤ/d)³ : c₁g^{k₁} + c₂g^{k₂} + c₃g^{k₃} = r}` counts the ways three independent
uniform elements of the cosets `cᵢH` sum to `r`; `En = E(H) = #{g^a + g^b = g^c + g^e}`.
* `N3_le_sq`: `N3 r ≤ d²` (probability `≤ 1/d`);
* `N3_sq_le`: `(N3 r)² ≤ d · E(H)` (probability `≤ √E(H)/d^{5/2}`; Cauchy–Schwarz twice);
* the `d = 2` bound `3/8` is `Atom.atom_two`.
Kernel proofs.
-/

open Finset

namespace Erdos10.E2.AtomEnergy

/-- `Σ_w #{x : F x = w}² = #{(x, y) : F x = F y}`. -/
theorem sum_sq_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F : α → β) :
    ∑ w : β, (univ.filter fun x => F x = w).card ^ 2 =
      (univ.filter fun xy : α × α => F xy.1 = F xy.2).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun xy : α × α => F xy.1) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro w _
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  aesop

variable {p : ℕ} [hp : Fact p.Prime]

/-- `N3 r`. -/
def N3 (d : ℕ) (g c₁ c₂ c₃ r : ZMod p) : ℕ :=
  (univ.filter fun k : Fin d × Fin d × Fin d =>
    c₁ * g ^ (k.1 : ℕ) + c₂ * g ^ (k.2.1 : ℕ) + c₃ * g ^ (k.2.2 : ℕ) = r).card

/-- Two-coset representation counts. -/
def P2 (d : ℕ) (g c₁ c₂ w : ZMod p) : ℕ :=
  (univ.filter fun k : Fin d × Fin d => c₁ * g ^ (k.1 : ℕ) + c₂ * g ^ (k.2 : ℕ) = w).card

/-- Additive energy of `H = {g^k : k < d}`. -/
def En (d : ℕ) (g : ZMod p) : ℕ :=
  (univ.filter fun k : (Fin d × Fin d) × (Fin d × Fin d) =>
    g ^ (k.1.1 : ℕ) + g ^ (k.1.2 : ℕ) = g ^ (k.2.1 : ℕ) + g ^ (k.2.2 : ℕ)).card

variable {d : ℕ} {g : ZMod p}

theorem N3_eq (c₁ c₂ c₃ r : ZMod p) :
    N3 d g c₁ c₂ c₃ r = ∑ k₃ : Fin d, P2 d g c₁ c₂ (r - c₃ * g ^ (k₃ : ℕ)) := by
  unfold N3 P2
  rw [Finset.card_eq_sum_card_fiberwise (f := fun k : Fin d × Fin d × Fin d => k.2.2) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro k₃ _
  apply Finset.card_bij (fun k _ => (k.1, k.2.1))
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    rw [← hk.2]; linear_combination hk.1
  · intro k hk k' hk' h
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    simp only [Prod.mk.injEq] at h
    ext <;> simp_all
  · intro k hk
    refine ⟨(k.1, k.2, k₃), ?_, rfl⟩
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    exact ⟨by linear_combination hk, trivial⟩

/-- **Atom bound `1/d`.** -/
theorem N3_le_sq (hinj : Function.Injective (fun k : Fin d => g ^ (k : ℕ))) (c₁ c₂ c₃ r : ZMod p)
    (hc₃ : c₃ ≠ 0) : N3 d g c₁ c₂ c₃ r ≤ d ^ 2 := by
  have h : N3 d g c₁ c₂ c₃ r ≤ (univ : Finset (Fin d × Fin d)).card := by
    unfold N3
    apply Finset.card_le_card_of_injOn (fun k => (k.1, k.2.1))
    · intro k _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
    · intro k hk k' hk' h
      simp only [coe_filter, Set.mem_setOf_eq, mem_univ, true_and] at hk hk'
      simp only [Prod.mk.injEq] at h
      have h3 : g ^ (k.2.2 : ℕ) = g ^ (k'.2.2 : ℕ) := by
        have := hk.trans hk'.symm
        rw [h.1, h.2] at this
        have : c₃ * g ^ (k.2.2 : ℕ) = c₃ * g ^ (k'.2.2 : ℕ) := by linear_combination this
        exact mul_left_cancel₀ hc₃ this
      have := hinj h3
      ext <;> simp_all
  simpa [sq] using h

/-- `Σ_w P2(w)² = E₁₂`. -/
theorem sum_P2_sq (c₁ c₂ : ZMod p) :
    ∑ w : ZMod p, P2 d g c₁ c₂ w ^ 2 =
      (univ.filter fun kl : (Fin d × Fin d) × (Fin d × Fin d) =>
        c₁ * g ^ (kl.1.1 : ℕ) + c₂ * g ^ (kl.1.2 : ℕ) =
          c₁ * g ^ (kl.2.1 : ℕ) + c₂ * g ^ (kl.2.2 : ℕ)).card :=
  sum_sq_fiber (fun k : Fin d × Fin d => c₁ * g ^ (k.1 : ℕ) + c₂ * g ^ (k.2 : ℕ))

theorem card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (P : α → Prop)
    (Q : β → Prop) [DecidablePred P] [DecidablePred Q] (h : ∀ x, P x ↔ Q (e x)) :
    (univ.filter P).card = (univ.filter Q).card := by
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx; simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact (h x).mp hx
  · intro x _ y _ hxy; exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, ?_, by simp⟩
    simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact (h _).mpr (by simpa using hy)

/-- `#{(x, y) : F x = G y} = Σ_t #{F = t} · #{G = t}`. -/
theorem card_eq_sum_mul {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] (F G : α → β) :
    (univ.filter fun xy : α × α => F xy.1 = G xy.2).card =
      ∑ t : β, (univ.filter fun x => F x = t).card * (univ.filter fun y => G y = t).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun xy : α × α => F xy.1) (t := univ)
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro t _
  rw [← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [mem_filter, mem_univ, true_and, mem_product]
  aesop

theorem energy_self (c : ZMod p) (hc : c ≠ 0) :
    (univ.filter fun xy : (Fin d × Fin d) × (Fin d × Fin d) =>
      c * (g ^ (xy.1.1 : ℕ) - g ^ (xy.1.2 : ℕ)) = c * (g ^ (xy.2.1 : ℕ) - g ^ (xy.2.2 : ℕ))).card =
      En d g := by
  unfold En
  apply card_filter_equiv
    ⟨fun xy => ((xy.1.1, xy.2.2), (xy.2.1, xy.1.2)), fun xy => ((xy.1.1, xy.2.2), (xy.2.1, xy.1.2)),
      fun _ => rfl, fun _ => rfl⟩
  intro xy
  simp only [Equiv.coe_fn_mk]
  constructor
  · intro h
    have := mul_left_cancel₀ hc h
    linear_combination this
  · intro h
    have : g ^ (xy.1.1 : ℕ) - g ^ (xy.1.2 : ℕ) = g ^ (xy.2.1 : ℕ) - g ^ (xy.2.2 : ℕ) := by
      linear_combination h
    rw [this]

/-- The mixed energy is at most `E(H)`. -/
theorem mixed_le (c₁ c₂ : ZMod p) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (univ.filter fun kl : (Fin d × Fin d) × (Fin d × Fin d) =>
        c₁ * g ^ (kl.1.1 : ℕ) + c₂ * g ^ (kl.1.2 : ℕ) =
          c₁ * g ^ (kl.2.1 : ℕ) + c₂ * g ^ (kl.2.2 : ℕ)).card ≤ En d g := by
  set F₁ : Fin d × Fin d → ZMod p := fun x => c₁ * (g ^ (x.1 : ℕ) - g ^ (x.2 : ℕ))
  set F₂ : Fin d × Fin d → ZMod p := fun y => (-c₂) * (g ^ (y.1 : ℕ) - g ^ (y.2 : ℕ))
  have h1 : (univ.filter fun kl : (Fin d × Fin d) × (Fin d × Fin d) =>
        c₁ * g ^ (kl.1.1 : ℕ) + c₂ * g ^ (kl.1.2 : ℕ) =
          c₁ * g ^ (kl.2.1 : ℕ) + c₂ * g ^ (kl.2.2 : ℕ)).card =
      (univ.filter fun xy : (Fin d × Fin d) × (Fin d × Fin d) => F₁ xy.1 = F₂ xy.2).card := by
    apply card_filter_equiv
      ⟨fun kl => ((kl.1.1, kl.2.1), (kl.1.2, kl.2.2)), fun xy => ((xy.1.1, xy.2.1), (xy.1.2, xy.2.2)),
        fun _ => rfl, fun _ => rfl⟩
    intro kl
    simp only [Equiv.coe_fn_mk, F₁, F₂]
    constructor <;> intro h <;> linear_combination h
  have hA : ∑ t : ZMod p, (univ.filter fun x => F₁ x = t).card ^ 2 = En d g := by
    rw [sum_sq_fiber]; exact energy_self c₁ hc₁
  have hB : ∑ t : ZMod p, (univ.filter fun y => F₂ y = t).card ^ 2 = En d g := by
    rw [sum_sq_fiber]; exact energy_self (-c₂) (neg_ne_zero.mpr hc₂)
  rw [h1, card_eq_sum_mul]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (ZMod p))
    (fun t => (univ.filter fun x => F₁ x = t).card) (fun t => (univ.filter fun y => F₂ y = t).card)
  rw [hA, hB] at hcs
  have : (∑ t : ZMod p, (univ.filter fun x => F₁ x = t).card * (univ.filter fun y => F₂ y = t).card) ^ 2
      ≤ En d g ^ 2 := by rw [sq (En d g)]; exact hcs
  exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).mp this

/-- **Atom bound via energy:** `N3(r)² ≤ d · E(H)`. -/
theorem N3_sq_le (hinj : Function.Injective (fun k : Fin d => g ^ (k : ℕ))) (c₁ c₂ c₃ r : ZMod p)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) : N3 d g c₁ c₂ c₃ r ^ 2 ≤ d * En d g := by
  rw [N3_eq]
  have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin d)))
    (f := fun k₃ : Fin d => P2 d g c₁ c₂ (r - c₃ * g ^ (k₃ : ℕ)))
  rw [Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (Nat.mul_le_mul_left _ ?_)
  have hinj' : Function.Injective (fun k₃ : Fin d => r - c₃ * g ^ (k₃ : ℕ)) := by
    intro a b h
    apply hinj
    have : c₃ * g ^ (a : ℕ) = c₃ * g ^ (b : ℕ) := by simpa using h
    exact mul_left_cancel₀ hc₃ this
  calc ∑ k₃ : Fin d, P2 d g c₁ c₂ (r - c₃ * g ^ (k₃ : ℕ)) ^ 2
      = ∑ w ∈ univ.image (fun k₃ : Fin d => r - c₃ * g ^ (k₃ : ℕ)), P2 d g c₁ c₂ w ^ 2 := by
        rw [Finset.sum_image (fun a _ b _ h => hinj' h)]
    _ ≤ ∑ w : ZMod p, P2 d g c₁ c₂ w ^ 2 :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ En d g := by rw [sum_P2_sq]; exact mixed_le c₁ c₂ hc₁ hc₂

end Erdos10.E2.AtomEnergy
