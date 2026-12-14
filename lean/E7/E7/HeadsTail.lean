import E7.TailD
import E7.Vendor.HeadsBig
import E7.Vendor.Heads72
import E7.Vendor.Heads80
import E7.Vendor.Heads96

/-!
# E7 / Corollary 10.7 at `Λ = 48, 60, 64, 72, 80, 96`

E6's exact head minima `Erdos10.E6.Heads.heads_Λ` (E2 tree, `E2/HeadsBig.lean`, `E2/Heads72.lean`,
`E2/Heads80.lean`, `E2/Heads96.lean` with the compiled core `heads/HeadsCore.lean` and the soundness
file `E2/HeadsBB.lean`, vendored verbatim under `E7/Vendor/` and `heads/`; the runs use
`native_decide`) discharge the survivor-share hypothesis of `heads_tail'` with
`u_Λ = min/Λ³`, exactly as `Heads16.lean` does at `Λ = 16`: for every `θ ∈ [3/4, 1]` with
`log(1/θ) < u_Λ`, the head primes together with any primes of order `≥ H^θ` cannot cover `[0,H)³`
(modulo `ShparlinskiL3`).
-/

open Finset Filter

namespace E7.Tail

/-- The survivor share of `heads_Λ` in the form of the hypothesis of `heads_tail'`. -/
theorem hu_of_heads (Λ : ℕ) (head : Finset ℕ) (hpos : ∀ q ∈ head, 0 < q) (m : ℕ)
    (h : ∀ r : ℕ → ℕ, m ≤ ((Finset.univ : Finset (Fin Λ × Fin Λ × Fin Λ)).filter fun t =>
      ∀ q ∈ head, (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card)
    (u : ℝ) (hu : u * (Λ : ℝ) ^ 3 = m) (ρ : ℕ → ℤ) :
    u * (Λ : ℝ) ^ 3 ≤ ((univ.filter (fun a : Fin 3 → Fin Λ =>
      ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card : ℝ) := by
  have h1 := h (fun q => (ρ q % q).toNat)
  have hcard : ((Finset.univ : Finset (Fin Λ × Fin Λ × Fin Λ)).filter fun t =>
      ∀ q ∈ head, (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ (ρ q % q).toNat % q).card ≤
      (univ.filter (fun a : Fin 3 → Fin Λ =>
        ∀ q ∈ head, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (a i : ℕ)) - ρ q)).card := by
    apply card_le_card_of_injOn (fun t => ![t.1, t.2.1, t.2.2])
    · intro t ht
      rw [mem_coe, mem_filter] at ht ⊢
      refine ⟨mem_univ _, fun q hq hdiv => ht.2 q hq ?_⟩
      have hq0 : (0 : ℤ) < q := by exact_mod_cast hpos q hq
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
  rw [hu]
  exact_mod_cast h1.trans hcard

/-! ### Head orders -/

lemma head48_ord (q : ℕ) (hq : q ∈ ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 48 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma head60_ord (q : ℕ) (hq : q ∈ ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 60 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma head64_ord (q : ℕ) (hq : q ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 64 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma head72_ord (q : ℕ) (hq : q ∈ ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 72 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma head80_ord (q : ℕ) (hq : q ∈ ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 80 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

lemma head96_ord (q : ℕ)
    (hq : q ∈ ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ)) :
    E7.Korobov.ordT q ∣ 96 := by
  unfold E7.Korobov.ordT
  apply orderOf_dvd_of_pow_eq_one
  simp only [mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-! ### Corollary 10.7 -/

/-- **Corollary 10.7 at `Λ = 48`** (`u_48 = 30946/110592`; modulo `ShparlinskiL3`) -/
theorem heads48_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 30946 / 110592) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 7, 13, 17, 97, 241, 257, 673} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 48 (by norm_num) _ head48_ord (30946 / 110592)
    (hu_of_heads 48 _ (by simp) 30946 Erdos10.E6.Heads.heads_48.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

/-- **Corollary 10.7 at `Λ = 60`** (`u_60 = 56428/216000`; modulo `ShparlinskiL3`) -/
theorem heads60_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 56428 / 216000) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 60 (by norm_num) _ head60_ord (56428 / 216000)
    (hu_of_heads 60 _ (by simp) 56428 Erdos10.E6.Heads.heads_60.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

/-- **Corollary 10.7 at `Λ = 64`** (`u_64 = 106200/262144`; modulo `ShparlinskiL3`) -/
theorem heads64_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 106200 / 262144) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 17, 257, 65537, 641, 6700417} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 64 (by norm_num) _ head64_ord (106200 / 262144)
    (hu_of_heads 64 _ (by simp) 106200 Erdos10.E6.Heads.heads_64.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

/-- **Corollary 10.7 at `Λ = 72`** (`u_72 = 94946/373248`; modulo `ShparlinskiL3`) -/
theorem heads72_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 94946 / 373248) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 72 (by norm_num) _ head72_ord (94946 / 373248)
    (hu_of_heads 72 _ (by simp) 94946 Erdos10.E6.Heads.heads_72.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

/-- **Corollary 10.7 at `Λ = 80`** (`u_80 = 172694/512000`; modulo `ShparlinskiL3`) -/
theorem heads80_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 172694 / 512000) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors, q ∈ ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 80 (by norm_num) _ head80_ord (172694 / 512000)
    (hu_of_heads 80 _ (by simp) 172694 Erdos10.E6.Heads.heads_80.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

/-- **Corollary 10.7 at `Λ = 96`** (`u_96 = 244270/884736`; modulo `ShparlinskiL3`) -/
theorem heads96_tail (hSV : E7.Capacity.ShparlinskiL3) (C θ : ℝ) (hC : 0 < C) (hθ : 3 / 4 ≤ θ)
    (hθ1 : θ ≤ 1) (hθu : Real.log (1 / θ) < 244270 / 884736) :
    ∀ᶠ H : ℕ in atTop, ∀ W : ℕ, Odd W → Squarefree W → Real.logb 2 W ≤ C * H →
      (∀ q ∈ W.primeFactors,
        q ∈ ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ) ∨
        (H : ℝ) ^ θ ≤ E7.Korobov.ordT q) →
      ∀ r : ℕ → ℤ, ∃ t : Fin 3 → Fin H, ∀ q ∈ W.primeFactors, ¬ (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r q :=
  heads_tail' hSV 96 (by norm_num) _ head96_ord (244270 / 884736)
    (hu_of_heads 96 _ (by simp) 244270 Erdos10.E6.Heads.heads_96.1 _ (by norm_num)) C θ hC hθ hθ1 hθu

end E7.Tail
