import Mathlib
import E2.Barrier

/-!
# Paper v22, Proposition 10.24 (ii), corrected form: adjoining independent events

To a family of `N` events with law `P` (on the set of occurring events) one adjoins `M` further
events, independent of the family and of each other, with probabilities `p j`. The combined law is
`R (S, T) = P S · Π_{j ∈ T} p j · Π_{j ∉ T} (1 − p j)`. `adjoin` shows:
* `R` is a probability law;
* `Pr(∩_{i∈I} A_i ∩ ∩_{j∈J} B_j) = Pr_P(∩_{i∈I} A_i) · Π_{j∈J} p j` for all `I, J`, so if `P` makes
  every `≤ k` of the `A_i` independent with marginal `q`, every `≤ k` events of the combined family
  are independent (marginals `q` and `p j`);
* `Pr(no event) = 0` when `Pr_P(no A_i) = 0`.
The adjoined events have marginal `p j`, so the combined family is exchangeable only if every
`p j = q` (exchangeability is lost in general). Kernel proofs.
-/
namespace Erdos10.E2.Adjoin

open Finset

variable {N M : ℕ}

/-- The independent law of `M` events with probabilities `p j`. -/
def indep (p : Fin M → ℚ) (T : Finset (Fin M)) : ℚ := (∏ j ∈ T, p j) * ∏ j ∈ univ \ T, (1 - p j)

theorem indep_nonneg (p : Fin M → ℚ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) (T : Finset (Fin M)) :
    0 ≤ indep p T :=
  mul_nonneg (Finset.prod_nonneg fun j _ => (hp j).1)
    (Finset.prod_nonneg fun j _ => by linarith [(hp j).2])

/-- `Pr(∩_{j∈J} B_j) = Π_{j∈J} p j` under the independent law. -/
theorem indep_up (p : Fin M → ℚ) (J : Finset (Fin M)) :
    ∑ T ∈ univ.filter (fun T => J ⊆ T), indep p T = ∏ j ∈ J, p j := by
  set b : Fin M → ℚ := fun j => if j ∈ J then 0 else 1 - p j with hb
  have h1 : ∑ T ∈ univ.filter (fun T => J ⊆ T), indep p T =
      ∑ T ∈ (univ : Finset (Fin M)).powerset, (∏ j ∈ T, p j) * ∏ j ∈ univ \ T, b j := by
    rw [Finset.powerset_univ, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    split_ifs with hJ
    · unfold indep
      congr 1
      apply Finset.prod_congr rfl
      intro j hj
      have hjT : j ∉ T := by simpa using hj
      have hjJ : j ∉ J := fun h => hjT (hJ h)
      simp [hb, hjJ]
    · obtain ⟨j, hjJ, hjT⟩ := Finset.not_subset.mp hJ
      symm
      apply mul_eq_zero_of_right
      exact Finset.prod_eq_zero (i := j) (by simp [hjT]) (by simp [hb, hjJ])
  rw [h1, ← Finset.prod_add]
  rw [Finset.prod_congr rfl (g := fun j => if j ∈ J then p j else 1) (fun j _ => by
    by_cases hj : j ∈ J <;> simp [hb, hj])]
  rw [Finset.prod_ite_mem, Finset.univ_inter]

theorem indep_sum (p : Fin M → ℚ) : ∑ T, indep p T = 1 := by
  have := indep_up p ∅
  simpa using this

/-- The combined law. -/
def comb (P : Finset (Fin N) → ℚ) (p : Fin M → ℚ) (x : Finset (Fin N) × Finset (Fin M)) : ℚ :=
  P x.1 * indep p x.2

theorem comb_up (P : Finset (Fin N) → ℚ) (p : Fin M → ℚ) (I : Finset (Fin N)) (J : Finset (Fin M)) :
    ∑ x ∈ univ.filter (fun x : Finset (Fin N) × Finset (Fin M) => I ⊆ x.1 ∧ J ⊆ x.2), comb P p x =
      (∑ S ∈ univ.filter (fun S => I ⊆ S), P S) * ∏ j ∈ J, p j := by
  rw [← indep_up p J, Finset.sum_mul_sum, Finset.sum_filter, Fintype.sum_prod_type,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro S _
  by_cases h1 : I ⊆ S
  · rw [if_pos h1, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro T _
    unfold comb
    by_cases h2 : J ⊆ T <;> simp [h1, h2]
  · rw [if_neg h1]
    apply Finset.sum_eq_zero
    intro T _
    simp [h1]

/-- **Proposition 10.24 (ii), adjoining independent events.** If `P` is a law on the `N` events
`A_i` with `Pr(∩_{i∈I} A_i) = q^{|I|}` for `|I| ≤ k` and `Pr(no A_i) = 0`, then adjoining `M`
independent events `B_j` of probabilities `p j ∈ [0, 1]` gives a law with
`Pr(∩_{I} A_i ∩ ∩_{J} B_j) = q^{|I|} Π_{J} p j` for `|I| ≤ k` (so every `≤ k` events of the
combined family are independent) and `Pr(no event) = 0`. -/
theorem adjoin (k : ℕ) (q : ℚ) (P : Finset (Fin N) → ℚ) (hP0 : ∀ S, 0 ≤ P S) (hP1 : ∑ S, P S = 1)
    (hPk : ∀ I : Finset (Fin N), I.card ≤ k → ∑ S ∈ univ.filter (fun S => I ⊆ S), P S = q ^ I.card)
    (hPnone : ∑ S ∈ univ.filter (fun S : Finset (Fin N) => ∀ i, i ∉ S), P S = 0)
    (p : Fin M → ℚ) (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    (∀ x, 0 ≤ comb P p x) ∧ ∑ x, comb P p x = 1 ∧
    (∀ (I : Finset (Fin N)) (J : Finset (Fin M)), I.card ≤ k →
      ∑ x ∈ univ.filter (fun x : Finset (Fin N) × Finset (Fin M) => I ⊆ x.1 ∧ J ⊆ x.2), comb P p x =
        q ^ I.card * ∏ j ∈ J, p j) ∧
    ∑ x ∈ univ.filter (fun x : Finset (Fin N) × Finset (Fin M) => (∀ i, i ∉ x.1) ∧ (∀ j, j ∉ x.2)),
      comb P p x = 0 := by
  refine ⟨fun x => mul_nonneg (hP0 _) (indep_nonneg p hp _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    simp only [comb, ← Finset.mul_sum, indep_sum, mul_one, hP1]
  · intro I J hI
    rw [comb_up, hPk I hI]
  · rw [Finset.sum_filter, Fintype.sum_prod_type]
    have : ∀ S : Finset (Fin N), ∑ T : Finset (Fin M),
        (if (∀ i, i ∉ S) ∧ (∀ j, j ∉ T) then comb P p (S, T) else 0) =
        (if ∀ i, i ∉ S then P S else 0) * indep p ∅ := by
      intro S
      rw [Finset.sum_eq_single (∅ : Finset (Fin M))]
      · by_cases h : ∀ i, i ∉ S <;> simp [h, comb]
      · intro T _ hT
        have : ¬ ∀ j, j ∉ T := by
          intro h; exact hT (Finset.eq_empty_of_forall_notMem h)
        simp [this]
      · simp
    rw [Finset.sum_congr rfl (fun S _ => this S), ← Finset.sum_mul, ← Finset.sum_filter, hPnone,
      zero_mul]

/-- Marginals: an original event has probability `q`, an adjoined one `p j`. -/
theorem marginals (q : ℚ) (P : Finset (Fin N) → ℚ) (hP1 : ∑ S, P S = 1)
    (hPq : ∀ i, ∑ S ∈ univ.filter (fun S => {i} ⊆ S), P S = q) (p : Fin M → ℚ) :
    (∀ i, ∑ x ∈ univ.filter (fun x : Finset (Fin N) × Finset (Fin M) => {i} ⊆ x.1 ∧ ∅ ⊆ x.2),
      comb P p x = q) ∧
    (∀ j, ∑ x ∈ univ.filter (fun x : Finset (Fin N) × Finset (Fin M) => ∅ ⊆ x.1 ∧ {j} ⊆ x.2),
      comb P p x = p j) := by
  refine ⟨fun i => by rw [comb_up, hPq]; simp, fun j => by rw [comb_up]; simp [hP1]⟩

/-- **Proposition 10.24 (ii), corrected wording, assembled.** For `k ∈ {2,4,6,8}` and any `M`
adjoined independent events of probabilities `p j ∈ [0,1]`: a law on the `60 + M` events in which
every `≤ k` of the original events together with any adjoined ones are independent (marginals
`(k+1)/120` and `p j`) and `Pr(no event) = 0`. -/
theorem barrier_adjoined (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) (p : Fin M → ℚ)
    (hp : ∀ j, 0 ≤ p j ∧ p j ≤ 1) :
    ∃ R : Finset (Fin 60) × Finset (Fin M) → ℚ, (∀ x, 0 ≤ R x) ∧ ∑ x, R x = 1 ∧
    (∀ (I : Finset (Fin 60)) (J : Finset (Fin M)), I.card ≤ k →
      ∑ x ∈ univ.filter (fun x : Finset (Fin 60) × Finset (Fin M) => I ⊆ x.1 ∧ J ⊆ x.2), R x =
        (((k + 1 : ℚ) / 2) / 60) ^ I.card * ∏ j ∈ J, p j) ∧
    ∑ x ∈ univ.filter (fun x : Finset (Fin 60) × Finset (Fin M) => (∀ i, i ∉ x.1) ∧ (∀ j, j ∉ x.2)),
      R x = 0 := by
  obtain ⟨P, h0, h1, _, hk', hnone⟩ := Erdos10.E2.Barrier.bounded_order_barrier k hk
  exact ⟨comb P p, adjoin k _ P h0 h1 hk' hnone p hp⟩

end Erdos10.E2.Adjoin
