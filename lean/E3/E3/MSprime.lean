import E3.HeadIter

/-!
# Theorem 10.28 (`thm:barriers-MSprime`): the middle sieve in the complete model

"Let `K` be a sufficiently large fixed even integer. In the complete model, let `G` be the event of
avoiding a head (primes of order at most `Z₁`, any targets) and let `Q'` be any set of dense middle
primes with any targets. Then `U(G ∩ ⋂_{q∈Q'} B_q^c) ≍ U(G) ∏_{q∈Q'}(1 - 1/q) ≍ ∏_{q ∈ P_head ∪ Q'}(1 - 1/q)`,
with constants depending only on `K`."

The statement below is stronger: `Q` is any finite set of odd primes of order above `Z₁` (dense or
not, with no upper bound on the orders). Complete-model probabilities do not depend on the modulus
(any common multiple of the orders), so `headProb K (P₀ ∪ Q) t = U(G ∩ ⋂_{q∈Q} B_q^c)` and
`headProb K P₀ t = U(G)`. It is a corollary of Theorem 10.20 (`HeadDimOne`), as in the paper's proof
(lower bound by local deletion, upper bound by the upper recurrence, both inside 10.20).
-/

namespace E3

open Finset

def MSprimeComplete : Prop :=
  ∃ K₁ : ℕ, ∀ K : ℕ, K₁ ≤ K → Even K → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (Z₁ : ℝ) (P₀ Q : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ Z₁) →
      (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ Z₁ < (ord2 q : ℝ)) →
      c * headProb K P₀ t * Vprod Q ≤ headProb K (P₀ ∪ Q) t ∧
      headProb K (P₀ ∪ Q) t ≤ C * headProb K P₀ t * Vprod Q ∧
      c * Vprod (P₀ ∪ Q) ≤ headProb K (P₀ ∪ Q) t ∧
      headProb K (P₀ ∪ Q) t ≤ C * Vprod (P₀ ∪ Q)

theorem msPrime_of_headDimOne (h : HeadDimOne) : MSprimeComplete := by
  obtain ⟨K₁, hK₁⟩ := h
  refine ⟨K₁, fun K hK hKe => ?_⟩
  obtain ⟨c0, C0, hc0, hC0, hH⟩ := hK₁ K hK hKe
  refine ⟨min c0 (c0 / C0), max C0 (C0 / c0), lt_min hc0 (div_pos hc0 hC0),
    lt_max_of_lt_left hC0, fun Z₁ P₀ Q t hP₀ hQ => ?_⟩
  have hdisj : Disjoint P₀ Q := by
    rw [Finset.disjoint_left]
    intro p hp hq
    have h1 := (hP₀ p hp).2.2
    have h2 := (hQ p hq).2.2
    linarith
  -- a common order bound
  set z : ℝ := 2 + |Z₁| + ∑ p ∈ P₀ ∪ Q, (ord2 p : ℝ) with hz
  have hsum_nn : 0 ≤ ∑ p ∈ P₀ ∪ Q, (ord2 p : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
  have hz2 : 2 ≤ z := by have := abs_nonneg Z₁; linarith
  have hle : ∀ p ∈ P₀ ∪ Q, (ord2 p : ℝ) ≤ z := by
    intro p hp
    have := Finset.single_le_sum (f := fun p => (ord2 p : ℝ)) (fun _ _ => by positivity) hp
    have := abs_nonneg Z₁
    linarith
  have hPQ : ∀ p ∈ P₀ ∪ Q, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · exact ⟨(hP₀ p h).1, (hP₀ p h).2.1, hle p hp⟩
    · exact ⟨(hQ p h).1, (hQ p h).2.1, hle p hp⟩
  have hP0z : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z :=
    fun p hp => hPQ p (mem_union_left _ hp)
  obtain ⟨hl1, hu1⟩ := hH z hz2 (P₀ ∪ Q) t hPQ
  obtain ⟨hl0, hu0⟩ := hH z hz2 P₀ t hP0z
  have hV : Vprod (P₀ ∪ Q) = Vprod P₀ * Vprod Q := by
    unfold Vprod; rw [Finset.prod_union hdisj]
  have hVQ0 : 0 ≤ Vprod Q := Vprod_nonneg Q (fun q hq => (hQ q hq).1.one_lt.le)
  have hVP0 : 0 ≤ Vprod P₀ := Vprod_nonneg P₀ (fun p hp => (hP₀ p hp).1.one_lt.le)
  have hU0 : 0 ≤ headProb K P₀ t := headProb_nonneg _ _ _
  have hU1 : 0 ≤ headProb K (P₀ ∪ Q) t := headProb_nonneg _ _ _
  have hmin1 : min c0 (c0 / C0) ≤ c0 / C0 := min_le_right _ _
  have hmin2 : min c0 (c0 / C0) ≤ c0 := min_le_left _ _
  have hmax1 : C0 / c0 ≤ max C0 (C0 / c0) := le_max_right _ _
  have hmax2 : C0 ≤ max C0 (C0 / c0) := le_max_left _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- c U(G) V(Q) ≤ (c0/C0) C0 V(P₀) V(Q) = c0 V(P₀ ∪ Q) ≤ U
    calc min c0 (c0 / C0) * headProb K P₀ t * Vprod Q ≤ (c0 / C0) * (C0 * Vprod P₀) * Vprod Q := by
          apply mul_le_mul_of_nonneg_right _ hVQ0
          exact mul_le_mul hmin1 hu0 hU0 (by positivity)
      _ = c0 * Vprod (P₀ ∪ Q) := by rw [hV]; field_simp
      _ ≤ headProb K (P₀ ∪ Q) t := hl1
  · calc headProb K (P₀ ∪ Q) t ≤ C0 * Vprod (P₀ ∪ Q) := hu1
      _ = (C0 / c0) * (c0 * Vprod P₀) * Vprod Q := by rw [hV]; field_simp
      _ ≤ max C0 (C0 / c0) * headProb K P₀ t * Vprod Q := by
          apply mul_le_mul_of_nonneg_right _ hVQ0
          exact mul_le_mul hmax1 hl0 (by positivity) (by positivity)
  · calc min c0 (c0 / C0) * Vprod (P₀ ∪ Q) ≤ c0 * Vprod (P₀ ∪ Q) :=
          mul_le_mul_of_nonneg_right hmin2 (by rw [hV]; positivity)
      _ ≤ _ := hl1
  · calc headProb K (P₀ ∪ Q) t ≤ C0 * Vprod (P₀ ∪ Q) := hu1
      _ ≤ max C0 (C0 / c0) * Vprod (P₀ ∪ Q) := mul_le_mul_of_nonneg_right hmax2 (by rw [hV]; positivity)

end E3
