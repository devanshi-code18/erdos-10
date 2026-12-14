import E7.IdentityReduce

/-!
# Theorem `thm:barriers-identity` (irreducibility)

`F = n − Σ_i 2^{w_i} y^{M_i}` is irreducible in `ℂ[y^{±1}]` for `k ≥ 2` rows of rank `k` and `n ≠ 0`
(`identityProp : IdentityProp`).

Route (replacing the paper's covering-space argument by Eisenstein's criterion): an automorphism of `ℤ^r`
(`IdentityReduce.reduce`) brings the rows to an upper-triangular shape with nonnegative entries; `F` becomes the image
of the polynomial `IdentityPoly.polyF`, irreducible by `IdentityPoly.poly_main`, and divisible by no variable (its
constant term is `n`); `LaurentR.irreducible_ιr` transfers irreducibility.
-/

open MvPolynomial AddMonoidAlgebra

namespace E7.Identity

open E7.BarrierProps E7.LaurentR E7.IdentityPoly E7.IdentityReduce

lemma ιr_mono {r : ℕ} (a : ℂ) (e : Fin r → ℕ) :
    ιr r (C a * ∏ j, X j ^ e j) = single (fun j => (e j : ℤ)) a := by
  rw [map_mul, map_prod, ιr_C]
  simp only [map_pow, ιr_X, single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rw [single_mul_single, zero_add, mul_one]; congr 1; funext t
  simp [Finset.sum_apply, Pi.single_apply]

/-- **Theorem `thm:barriers-identity`** (irreducibility). -/
theorem identityProp : IdentityProp := by
  intro k r hk n hn w M hrank
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hk' : 1 ≤ k' := by omega
  have hli : LinearIndependent ℚ (fun i => (M.map (Int.cast : ℤ → ℚ)) i) := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    rw [Matrix.rank_eq_finrank_span_row] at hrank
    exact hrank.symm
  have hZ : ZIndep (fun i => M i) := by
    intro c hc
    have := (Fintype.linearIndependent_iff.1 hli) (fun i => (c i : ℚ)) (by
      funext j
      have := congrFun hc j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
      simp only [Matrix.map_apply]
      exact_mod_cast this)
    funext i; exact_mod_cast this i
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := by
    rcases r with _ | s
    · exfalso
      have := hZ (fun _ => 1) (by funext j; exact j.elim0)
      exact one_ne_zero (congrFun this 0)
    · exact ⟨s, rfl⟩
  obtain ⟨V, ht, hd, hl, hnn⟩ := reduce k' s (fun i => M i) hZ
  set H : Fin (k' + 1) → Fin (s + 1) → ℕ := fun i j => (V (M i) j).toNat
  have hVH : ∀ i, V (M i) = fun j => ((H i j : ℕ) : ℤ) := by
    intro i; funext j; simp only [H]; rw [Int.toNat_of_nonneg (hnn i j)]
  have hShape : Shape H := by
    refine ⟨fun i j hij => ?_, fun i => ?_, fun j hj => ?_⟩
    · simp only [H, ht i j hij, Int.toNat_zero]
    · obtain ⟨j, hj, hpos⟩ := hd i
      exact ⟨j, hj, by simp only [H]; omega⟩
    · simp only [H, hl j hj, Int.toNat_zero]
  set α : Fin (k' + 1) → ℂ := fun i => (2 : ℂ) ^ (w i)
  have hα : ∀ i, α i ≠ 0 := fun i => zpow_ne_zero _ two_ne_zero
  have hn' : ((n : ℤ) : ℂ) ≠ 0 := by exact_mod_cast hn
  set e := AddMonoidAlgebra.domCongr ℂ ℂ V
  rw [← MulEquiv.irreducible_iff e]
  have he : e (idF n w M) = ιr (s + 1) (polyF (n : ℂ) α H) := by
    simp only [idF, map_sub, map_sum, e, AddMonoidAlgebra.domCongr_single, map_zero, polyF, ιr_C, ιr_mono]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hVH i]
  rw [he]
  obtain ⟨-, hirr⟩ := poly_main k' s (n : ℂ) α H hn' hα hShape
  refine irreducible_ιr (hirr hk') fun j => not_X_dvd_of_constantCoeff ?_ j
  rw [constantCoeff_polyF _ _ _ hShape.pos]; exact hn'

end E7.Identity
