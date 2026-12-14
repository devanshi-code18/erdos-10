import E7.Identity

/-!
# Theorem `thm:barriers-identity`, consequence: identities live in codimension one

The paper: "any factorization identity that makes `n − Σ_i 2^{(w+Mv)_i} = F(2^v)` composite for all `v` lives on an
exponent family of affine dimension at most `k − 1`, which meets `[0,H)^k` in `O(H^{k−1})` points: no single identity
certifies a positive proportion of the `k`-shifts."

Formal reading. A factorization identity for the family `{w + Mv : v ∈ ℤ^r}` is a nontrivial factorization of
`F = idF n w M` in `ℂ[y^{±1}]`, i.e. `¬ Irreducible F`; the affine dimension of the family is `rank M`.
* `rank_le_of_not_irreducible`: such an identity forces `rank M ≤ k − 1` (from `identityProp`).
* `card_family_le`: a family with `rank M ≤ k − 1` contains at most `H^{k−1}` points of `[0,H)^k`, i.e. at most a
  `1/H` share of the `k`-shifts (`card_family_mul_le`). (A nonzero rational functional vanishes on the columns of `M`,
  so one coordinate of a family point is determined by the others.)
* `identityCodimProp : IdentityCodimProp` combines the two.
-/

namespace E7.IdentityCodim

open E7.BarrierProps

/-- the points of the exponent family `{w + Mv : v ∈ ℤ^r}` in the box `[0,H)^k` -/
noncomputable def familyBox {k r : ℕ} (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ) (H : ℕ) :
    Finset (Fin k → Fin H) := by
  classical
  exact Finset.univ.filter fun a => ∃ v : Fin r → ℤ, (fun i => ((a i : ℕ) : ℤ)) = w + M.mulVec v

lemma rank_le_height {k r : ℕ} (A : Matrix (Fin k) (Fin r) ℚ) : A.rank ≤ k := by
  simpa using A.rank_le_card_height

/-- **a factorization identity forces affine dimension `≤ k − 1`** -/
theorem rank_le_of_not_irreducible {k r : ℕ} (hk : 2 ≤ k) {n : ℤ} (hn : n ≠ 0) (w : Fin k → ℤ)
    (M : Matrix (Fin k) (Fin r) ℤ) (h : ¬ Irreducible (idF n w M)) :
    (M.map (Int.cast : ℤ → ℚ)).rank ≤ k - 1 := by
  have hle := rank_le_height (M.map (Int.cast : ℤ → ℚ))
  have hne : (M.map (Int.cast : ℤ → ℚ)).rank ≠ k := fun hr => h (E7.Identity.identityProp k r hk n hn w M hr)
  omega

/-- **a family of affine dimension `≤ k − 1` meets `[0,H)^k` in at most `H^{k−1}` points** -/
theorem card_family_le {k r : ℕ} (hk : 1 ≤ k) (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ)
    (hrank : (M.map (Int.cast : ℤ → ℚ)).rank ≤ k - 1) (H : ℕ) :
    (familyBox w M H).card ≤ H ^ (k - 1) := by
  classical
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set A := M.map (Int.cast : ℤ → ℚ)
  -- the rows are dependent
  have hdep : ¬ LinearIndependent ℚ (fun i => A i) := by
    intro hli
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin] at hli
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    have : k' + 1 ≤ k' := by
      calc k' + 1 = (Set.range fun i => A i).finrank ℚ := hli
        _ ≤ k' + 1 - 1 := hrank
        _ = k' := by omega
    omega
  obtain ⟨g, hg, t, ht⟩ := Fintype.not_linearIndependent_iff.1 hdep
  -- the functional `g` is constant on the family
  have hconst : ∀ v : Fin r → ℤ, ∑ i, g i * (((w + M.mulVec v) i : ℤ) : ℚ) = ∑ i, g i * (w i : ℚ) := by
    intro v
    have hcol : ∀ j, ∑ i, g i * (M i j : ℚ) = 0 := by
      intro j
      have := congrFun hg j
      simpa [A, Finset.sum_apply, Matrix.map_apply] using this
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Int.cast_add, Int.cast_sum, Int.cast_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∑ j, ∑ i, g i * ((M i j : ℚ) * (v j : ℚ)) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [show ∑ i, g i * ((M i j : ℚ) * (v j : ℚ)) = (∑ i, g i * (M i j : ℚ)) * (v j : ℚ) by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by ring]
      rw [hcol, zero_mul]
    rw [this, add_zero]
  -- forgetting coordinate `t` is injective on the family
  set proj : (Fin (k' + 1) → Fin H) → (Fin k' → Fin H) := fun a j => a (t.succAbove j)
  have hinj : Set.InjOn proj (familyBox w M H : Set (Fin (k' + 1) → Fin H)) := by
    intro a ha b hb hab
    simp only [familyBox, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha hb
    obtain ⟨v, hv⟩ := ha
    obtain ⟨u, hu⟩ := hb
    have hoff : ∀ j, a (t.succAbove j) = b (t.succAbove j) := fun j => congrFun hab j
    have ha' := hconst v
    have hb' := hconst u
    rw [← hv] at ha'; rw [← hu] at hb'
    have hsum : ∑ i, g i * (((a i : ℕ) : ℤ) : ℚ) = ∑ i, g i * (((b i : ℕ) : ℤ) : ℚ) := by
      rw [ha', hb']
    rw [Fin.sum_univ_succAbove _ t, Fin.sum_univ_succAbove _ t] at hsum
    simp only [hoff] at hsum
    have htt : g t * (((a t : ℕ) : ℤ) : ℚ) = g t * (((b t : ℕ) : ℤ) : ℚ) := by linarith
    have htt' : (a t : ℕ) = (b t : ℕ) := by
      have := mul_left_cancel₀ ht htt
      exact_mod_cast this
    funext i
    rcases Fin.eq_self_or_eq_succAbove t i with rfl | ⟨j, rfl⟩
    · exact Fin.ext htt'
    · exact hoff j
  calc (familyBox w M H).card ≤ (Finset.univ : Finset (Fin k' → Fin H)).card :=
        Finset.card_le_card_of_injOn proj (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) hinj
    _ = H ^ (k' + 1 - 1) := by simp

/-- the share of the `k`-shifts in `[0,H)^k` lying in such a family is at most `1/H` -/
theorem card_family_mul_le {k r : ℕ} (hk : 1 ≤ k) (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ)
    (hrank : (M.map (Int.cast : ℤ → ℚ)).rank ≤ k - 1) (H : ℕ) :
    (familyBox w M H).card * H ≤ H ^ k := by
  calc (familyBox w M H).card * H ≤ H ^ (k - 1) * H := Nat.mul_le_mul_right _ (card_family_le hk w M hrank H)
    _ = H ^ k := by rw [← pow_succ]; congr 1; omega

/-- **Theorem `thm:barriers-identity`, consequence clause** -/
def IdentityCodimProp : Prop :=
  ∀ (k r : ℕ), 2 ≤ k → ∀ (n : ℤ), n ≠ 0 → ∀ (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ),
    ¬ Irreducible (idF n w M) →
      (M.map (Int.cast : ℤ → ℚ)).rank ≤ k - 1 ∧
        ∀ H : ℕ, (familyBox w M H).card ≤ H ^ (k - 1) ∧ (familyBox w M H).card * H ≤ H ^ k

theorem identityCodimProp : IdentityCodimProp := by
  intro k r hk n hn w M h
  have hr := rank_le_of_not_irreducible hk hn w M h
  exact ⟨hr, fun H => ⟨card_family_le (by omega) w M hr H, card_family_mul_le (by omega) w M hr H⟩⟩

end E7.IdentityCodim
