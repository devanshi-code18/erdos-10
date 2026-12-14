import E7.TailD
import E7.Vendor.Heads

/-!
# E7 / Corollary 10.7 at `Λ = 16`

E2's `Erdos10.E2.Heads.heads_16` (E2 bundle artifact [internal], `E2/Heads.lean`, vendored
verbatim as `E7/Vendor/Heads.lean`; its lower bound uses one `native_decide`) discharges the
survivor-share hypothesis of `heads_tail'` with `u_16 = 1680/4096`: for every `θ ∈ [3/4, 1]` with
`log(1/θ) < 1680/4096`, the head primes `3, 5, 17, 257` together with any primes of order `≥ H^θ`
cannot cover `[0,H)³` (modulo `ShparlinskiL3`).
-/

open Finset Filter

namespace E7.Tail

lemma head16_ord (q : ℕ) (hq : q ∈ ({3, 5, 17, 257} : Finset ℕ)) : E7.Korobov.ordT q ∣ 16 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> decide

/-- the survivor share at `Λ = 16`, from E2 -/
theorem hu16 (ρ : ℕ → ℤ) : (1680 / 4096 : ℝ) * (16 : ℝ) ^ 3 ≤ ((univ.filter (fun a : Fin 3 → Fin 16 =>
    ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ), ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card : ℝ) := by
  have h := (Erdos10.E2.Heads.heads_16).1 (fun q => (ρ q % q).toNat)
  have hcard : ((Finset.univ : Finset (Fin 16 × Fin 16 × Fin 16)).filter fun t =>
      ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ (ρ q % q).toNat % q).card ≤
      (univ.filter (fun a : Fin 3 → Fin 16 =>
        ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ), ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card := by
    apply card_le_card_of_injOn (fun t => ![t.1, t.2.1, t.2.2])
    · intro t ht
      rw [mem_coe, mem_filter] at ht ⊢
      refine ⟨mem_univ _, fun q hq hdiv => ht.2 q hq ?_⟩
      have hq0 : (0 : ℤ) < q := by
        simp only [mem_insert, mem_singleton] at hq; rcases hq with rfl | rfl | rfl | rfl <;> norm_num
      rw [Fin.sum_univ_three] at hdiv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at hdiv
      have h2 : ((2 : ℤ) ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q = ρ q % q :=
        ((Int.modEq_iff_dvd.mpr hdiv) : ρ q ≡ _ [ZMOD q]).symm
      have h3 : ((ρ q % q).toNat : ℤ) = ρ q % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq0.ne')
      have h4 : (((2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q : ℕ) : ℤ) =
          (((ρ q % q).toNat % q : ℕ) : ℤ) := by
        push_cast; rw [h3, Int.emod_emod_of_dvd _ (dvd_refl _)]; exact h2
      exact_mod_cast h4
    · intro t _ s _ hts
      have e0 := congrFun hts 0; have e1 := congrFun hts 1; have e2 := congrFun hts 2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at e0 e1 e2
      exact Prod.ext e0 (Prod.ext e1 e2)
  have : (1680 : ℝ) ≤ ((univ.filter (fun a : Fin 3 → Fin 16 =>
      ∀ q ∈ ({3, 5, 17, 257} : Finset ℕ), ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card : ℝ) := by
    exact_mod_cast h.trans hcard
  have e : (1680 / 4096 : ℝ) * (16 : ℝ) ^ 3 = 1680 := by norm_num
  rw [e]; exact this

/-- **Corollary 10.7 at `Λ = 16`** (modulo `ShparlinskiL3`; one `native_decide` in E2's lemma) -/
theorem heads16_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ) (hθ1 : θ ≤ 1)
    (hθu : Real.log (1 / θ) < 1680 / 4096) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 17, 257} : Finset ℕ) ∨ (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 16 (by norm_num) {3, 5, 17, 257} head16_ord (1680 / 4096) hu16 C θ hC hθ hθ1 hθu

end E7.Tail
