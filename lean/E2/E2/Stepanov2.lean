import E2.Stepanov1

/-!
# Stepanov's method, part 2: the auxiliary polynomial and its multiplicities

Over a field `K`, for parameters `t, A, M, D` and `γ ∈ K`:
`Ψ_λ = Σ_{i<A, b<M, d<M} λ_{ibd} X^{tb}(1−X)^{td+i}` (`Psi`; the paper's basis `X^a`, `a < A`, is
replaced by `(1−X)^i`, `i < A`, which spans the same space). For `x` with `x^t = (1−x)^t = γ`,
`x^j (1−x)^j (D^{(j)}Ψ_λ)(x) = R_{λ,j}(x)` where `R_{λ,j} = Σ λ_{ibd} γ^{b+d} (1−X)^i g_{ibdj}` has degree
`< A + j` (`eval_hasse_Psi`). The coefficients of `R_{λ,j}`, `j < D`, are linear in `λ`; if
`Σ_{j<D}(A+j) < A M²` some `λ ≠ 0` kills them all (`exists_lambda`). Then every such `x ≠ 0, 1` is a
root of `Ψ_λ` of multiplicity `≥ D` (`D_le_rootMultiplicity`), so `D · #S ≤ deg Ψ_λ ≤ A − 1 + 2t(M−1)`
whenever `Ψ_λ ≠ 0` (`card_mul_le`). Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Stepanov

variable {K : Type*} [Field K]

/-- The index set `i < A`, `b < M`, `d < M`. -/
abbrev Idx (A M : ℕ) := Fin A × Fin M × Fin M

/-- `X^{tb}(1−X)^{td+i}`. -/
noncomputable def fpoly (t : ℕ) (k : Idx A M) : K[X] :=
  X ^ (0 + t * k.2.1) * (1 - X) ^ (t * k.2.2 + k.1)

/-- The auxiliary polynomial. -/
noncomputable def Psi (t : ℕ) (lam : Idx A M → K) : K[X] := ∑ k, C (lam k) * fpoly t k

/-- `(1−X)^i g_{ibdj}` scaled by `γ^{b+d}`. -/
noncomputable def Gk (t : ℕ) (γ : K) (k : Idx A M) (j : ℕ) : K[X] :=
  C (γ ^ ((k.2.1 : ℕ) + k.2.2)) * ((1 - X) ^ (k.1 : ℕ) * gpoly 0 (t * k.2.1) (t * k.2.2 + k.1) j)

/-- `R_{λ,j}`. -/
noncomputable def Rj (t : ℕ) (γ : K) (lam : Idx A M → K) (j : ℕ) : K[X] := ∑ k, C (lam k) * Gk t γ k j

theorem Gk_natDegree (t : ℕ) (γ : K) (k : Idx A M) (j : ℕ) : (Gk t γ k j).natDegree < A + j := by
  unfold Gk
  calc (C (γ ^ ((k.2.1 : ℕ) + k.2.2)) * ((1 - X) ^ (k.1 : ℕ) *
        gpoly 0 (t * k.2.1) (t * k.2.2 + k.1) j) : K[X]).natDegree
      ≤ ((1 - X : K[X]) ^ (k.1 : ℕ) * gpoly 0 (t * k.2.1) (t * k.2.2 + k.1) j).natDegree :=
        natDegree_C_mul_le _ _
    _ ≤ ((1 - X : K[X]) ^ (k.1 : ℕ)).natDegree + (gpoly 0 (t * k.2.1) (t * k.2.2 + k.1) j : K[X]).natDegree :=
        natDegree_mul_le
    _ ≤ (k.1 : ℕ) + (0 + j) := by
        gcongr
        · calc ((1 - X : K[X]) ^ (k.1 : ℕ)).natDegree ≤ (k.1 : ℕ) * (1 - X : K[X]).natDegree :=
                natDegree_pow_le
            _ ≤ (k.1 : ℕ) * 1 := by
                gcongr; exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
            _ = k.1 := mul_one _
        · exact gpoly_natDegree _ _ _ _
    _ < A + j := by have := k.1.isLt; omega

theorem Rj_coeff_eq_zero (t : ℕ) (γ : K) (lam : Idx A M → K) (j m : ℕ) (hm : A + j ≤ m) :
    (Rj t γ lam j).coeff m = 0 := by
  unfold Rj
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro k _
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt (by have := Gk_natDegree t γ k j; omega), mul_zero]

theorem eval_hasse_Psi (t : ℕ) (γ : K) (lam : Idx A M → K) (x : K) (hx : x ^ t = γ)
    (hx1 : (1 - x) ^ t = γ) (j : ℕ) :
    x ^ j * (1 - x) ^ j * (hasseDeriv j (Psi t lam)).eval x = (Rj t γ lam j).eval x := by
  unfold Psi Rj
  rw [map_sum, eval_finsetSum, eval_finsetSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul, eval_mul, eval_C, eval_mul, eval_C]
  have key := congrArg (eval x) (hasse_key (R := K) 0 (t * k.2.1) (t * k.2.2 + k.1) j)
  simp only [eval_mul, eval_pow, eval_X, eval_sub, eval_one] at key
  unfold fpoly Gk
  rw [eval_mul, eval_C, eval_mul, eval_pow, eval_sub, eval_one, eval_X]
  have e1 : x ^ (t * (k.2.1 : ℕ)) = γ ^ (k.2.1 : ℕ) := by rw [pow_mul, hx]
  have e2 : (1 - x) ^ (t * (k.2.2 : ℕ) + k.1) = γ ^ (k.2.2 : ℕ) * (1 - x) ^ (k.1 : ℕ) := by
    rw [pow_add, pow_mul, hx1]
  rw [e1, e2] at key
  rw [pow_add γ]
  linear_combination lam k * key

/-- The linear map `λ ↦ (coefficients of R_{λ,j} below A + j)_{j<D}`. -/
noncomputable def Lmap (t : ℕ) (γ : K) (A M D : ℕ) :
    (Idx A M → K) →ₗ[K] ((Σ j : Fin D, Fin (A + j)) → K) where
  toFun lam jk := ∑ k, lam k * (Gk t γ k jk.1).coeff jk.2
  map_add' x y := by
    funext jk; simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    funext jk; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem Lmap_zero_Rj (t : ℕ) (γ : K) (A M D : ℕ) (lam : Idx A M → K) (h : Lmap t γ A M D lam = 0)
    (j : ℕ) (hj : j < D) : Rj t γ lam j = 0 := by
  ext m
  rw [coeff_zero]
  by_cases hm : m < A + j
  · have := congrFun h ⟨⟨j, hj⟩, ⟨m, hm⟩⟩
    simp only [Lmap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    unfold Rj
    rw [finsetSum_coeff]
    simpa [coeff_C_mul] using this
  · exact Rj_coeff_eq_zero t γ lam j m (by omega)

/-- **A nonzero `λ` killing all the conditions.** -/
theorem exists_lambda (t : ℕ) (γ : K) (A M D : ℕ) (hdim : ∑ j ∈ range D, (A + j) < A * M * M) :
    ∃ lam : Idx A M → K, lam ≠ 0 ∧ ∀ j < D, Rj t γ lam j = 0 := by
  have hlt : Module.finrank K ((Σ j : Fin D, Fin (A + j)) → K) < Module.finrank K (Idx A M → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_sigma]
    simp only [Fintype.card_fin, Fintype.card_prod]
    rw [Fin.sum_univ_eq_sum_range (fun j => A + j)]
    calc ∑ j ∈ range D, (A + j) < A * M * M := hdim
      _ = A * (M * M) := by ring
  obtain ⟨lam, hmem, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  exact ⟨lam, hne, fun j hj => Lmap_zero_Rj t γ A M D lam (LinearMap.mem_ker.mp hmem) j hj⟩

/-- Every `x ≠ 0, 1` with `x^t = (1−x)^t = γ` is a root of multiplicity `≥ D`. -/
theorem D_le_rootMultiplicity (t : ℕ) (γ : K) (A M D : ℕ) (lam : Idx A M → K)
    (hR : ∀ j < D, Rj t γ lam j = 0) (hPsi : Psi t lam ≠ 0) (x : K) (hx0 : x ≠ 0) (hx1 : x ≠ 1)
    (hx : x ^ t = γ) (hx1' : (1 - x) ^ t = γ) : D ≤ rootMultiplicity x (Psi t lam) := by
  rw [rootMultiplicity_eq_natTrailingDegree, ← taylor_apply]
  apply le_natTrailingDegree (fun h => hPsi ((taylor_eq_zero x _).mp h))
  intro m hm
  rw [taylor_coeff]
  have h := eval_hasse_Psi t γ lam x hx hx1' m
  rw [hR m hm, eval_zero] at h
  have hxx : x ^ m * (1 - x) ^ m ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx0) (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hx1)))
  exact (mul_eq_zero.mp h).resolve_left hxx

theorem Psi_natDegree (t : ℕ) (lam : Idx A M → K) :
    (Psi t lam).natDegree ≤ (A - 1) + t * (M - 1) + t * (M - 1) := by
  unfold Psi
  apply natDegree_sum_le_of_forall_le
  intro k _
  unfold fpoly
  have ha := k.1.isLt; have hb := k.2.1.isLt; have hd := k.2.2.isLt
  calc (C (lam k) * (X ^ (0 + t * k.2.1) * (1 - X) ^ (t * k.2.2 + k.1)) : K[X]).natDegree
      ≤ (X ^ (0 + t * k.2.1) * (1 - X : K[X]) ^ (t * k.2.2 + k.1)).natDegree := natDegree_C_mul_le _ _
    _ ≤ (0 + t * k.2.1) + (t * k.2.2 + k.1) := by
        refine natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le _) ?_)
        calc ((1 - X : K[X]) ^ (t * k.2.2 + k.1)).natDegree ≤
              (t * k.2.2 + k.1) * (1 - X : K[X]).natDegree := natDegree_pow_le
          _ ≤ (t * k.2.2 + k.1) * 1 := by
              gcongr; exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_le])
          _ = t * k.2.2 + k.1 := mul_one _
    _ ≤ (A - 1) + t * (M - 1) + t * (M - 1) := by
        have h1 : (k.2.1 : ℕ) ≤ M - 1 := by omega
        have h2 : (k.2.2 : ℕ) ≤ M - 1 := by omega
        have := Nat.mul_le_mul_left t h1
        have := Nat.mul_le_mul_left t h2
        omega

/-- **The Stepanov count**: `D · #S ≤ A − 1 + 2t(M−1)` once `Ψ_λ ≠ 0`. -/
theorem card_mul_le (t : ℕ) (γ : K) (A M D : ℕ) (lam : Idx A M → K)
    (hR : ∀ j < D, Rj t γ lam j = 0) (hPsi : Psi t lam ≠ 0) (S : Finset K)
    (hS : ∀ x ∈ S, x ≠ 0 ∧ x ≠ 1 ∧ x ^ t = γ ∧ (1 - x) ^ t = γ) :
    D * S.card ≤ (A - 1) + t * (M - 1) + t * (M - 1) := by
  have hdvd : ∏ x ∈ S, (X - C x) ^ D ∣ Psi t lam := by
    apply Finset.prod_dvd_of_coprime
    · intro x _ y _ hxy
      exact IsCoprime.pow ((pairwise_coprime_X_sub_C (K := K) (s := fun a : K => a) (fun a b h => h)) hxy)
    · intro x hx
      obtain ⟨h0, h1, h2, h3⟩ := hS x hx
      exact (le_rootMultiplicity_iff hPsi).mp (D_le_rootMultiplicity t γ A M D lam hR hPsi x h0 h1 h2 h3)
  have hdeg := natDegree_le_of_dvd hdvd hPsi
  rw [natDegree_prod_of_monic _ _ (fun x _ => (monic_X_sub_C x).pow D)] at hdeg
  simp only [natDegree_pow, natDegree_X_sub_C, mul_one, Finset.sum_const, smul_eq_mul] at hdeg
  rw [mul_comm]
  exact hdeg.trans (Psi_natDegree t lam)

end Erdos10.E2.Stepanov
