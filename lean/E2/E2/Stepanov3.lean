import E2.Stepanov2

/-!
# Stepanov's method, part 3: the auxiliary polynomial is not zero

* `annihilate_poly`, `falling_annihilate`: if `Σ_i ν_i (e_i)_k = 0` for all `k < n = #ι` with
  distinct nodes `e_i`, then `Σ_i ν_i P(e_i) = 0` for every `P` of degree `< n`, hence (Lagrange
  basis) `ν = 0`. No Vandermonde determinant is needed.
* `coeff_one_sub_pow`: the coefficient of `X^k` in `(1−X)^e` is `C(e,k)(−1)^k`.
* `Psi_ne_zero` (over `ZMod p`): if `A·M ≤ t` and `t·M ≤ p` then `Ψ_λ ≠ 0` for `λ ≠ 0`. In the least
  block `b₀` the coefficients of `X^{t b₀ + k}`, `k < t`, are those of
  `Q = Σ_{i,d} λ_{i b₀ d} (1−X)^{td+i}`; the `A·M ≤ t` exponents `td + i < p` are distinct in
  `ZMod p`, so `Q` has a nonzero coefficient below `A·M`.
Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Stepanov

variable {K : Type*} [Field K]

theorem annihilate_poly {ι : Type*} [Fintype ι] (ν : ι → K) (e : ι → K)
    (h : ∀ k < Fintype.card ι, ∑ i, ν i * (descPochhammer K k).eval (e i) = 0) :
    ∀ N ≤ Fintype.card ι, ∀ P : K[X], P.degree < N → ∑ i, ν i * P.eval (e i) = 0 := by
  intro N
  induction N with
  | zero =>
    intro _ P hP
    have : P = 0 := by
      rw [← degree_eq_bot]
      exact Nat.WithBot.lt_zero_iff.mp (by exact_mod_cast hP)
    simp [this]
  | succ N ih =>
    intro hN P hP
    by_cases hlt : P.degree < N
    · exact ih (by omega) P hlt
    have hdeg : P.degree = N := by
      push Not at hlt
      exact le_antisymm (Order.le_of_lt_succ (by exact_mod_cast hP)) hlt
    have hP0 : P ≠ 0 := by intro h0; rw [h0, degree_zero] at hdeg; exact WithBot.bot_ne_coe hdeg
    set q : K[X] := C P.leadingCoeff * descPochhammer K N
    have hmon := monic_descPochhammer K N
    have hqdeg : q.degree = N := by
      rw [degree_C_mul (leadingCoeff_ne_zero.mpr hP0), degree_eq_natDegree hmon.ne_zero,
        descPochhammer_natDegree]
    have hqlc : q.leadingCoeff = P.leadingCoeff := by
      rw [leadingCoeff_C_mul_of_isUnit (isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr hP0)),
        hmon.leadingCoeff, mul_one]
    have hsub : (P - q).degree < N := by
      have := degree_sub_lt (hdeg.trans hqdeg.symm) hP0 hqlc.symm
      rwa [hdeg] at this
    have h1 := ih (by omega) (P - q) hsub
    have h2 := h N (by omega)
    have hsplit : ∑ i, ν i * P.eval (e i) =
        ∑ i, ν i * (P - q).eval (e i) + P.leadingCoeff * ∑ i, ν i * (descPochhammer K N).eval (e i) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [q, eval_sub, eval_mul, eval_C]
      ring
    rw [hsplit, h1, h2, mul_zero, add_zero]

theorem falling_annihilate {ι : Type*} [Fintype ι] [DecidableEq ι] (ν : ι → K) (e : ι → K)
    (he : Function.Injective e)
    (h : ∀ k < Fintype.card ι, ∑ i, ν i * (descPochhammer K k).eval (e i) = 0) : ν = 0 := by
  classical
  funext i₀
  set s : Finset K := univ.image e
  have hs : s.card = Fintype.card ι := by
    rw [Finset.card_image_of_injective _ he, Finset.card_univ]
  have hi₀ : e i₀ ∈ s := Finset.mem_image_of_mem e (Finset.mem_univ _)
  have hinj : Set.InjOn (id : K → K) s := Set.injOn_id _
  set L := Lagrange.basis s id (e i₀)
  have hLdeg : L.degree < (Fintype.card ι : ℕ) := by
    rw [Lagrange.degree_basis hinj hi₀, ← hs]
    have : 0 < s.card := Finset.card_pos.mpr ⟨_, hi₀⟩
    exact_mod_cast (by omega : s.card - 1 < s.card)
  have := annihilate_poly ν e h _ le_rfl L hLdeg
  rw [Finset.sum_eq_single i₀] at this
  · rw [show e i₀ = id (e i₀) from rfl, Lagrange.eval_basis_self hinj hi₀, mul_one] at this
    exact this
  · intro i _ hi
    rw [show e i = id (e i) from rfl, Lagrange.eval_basis_of_ne (fun h => hi (he h).symm)
      (Finset.mem_image_of_mem e (Finset.mem_univ _)), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem coeff_one_sub_pow (e k : ℕ) :
    ((1 - X : K[X]) ^ e).coeff k = ((e.choose k : ℕ) : K) * (-1) ^ k := by
  have h := hasseDeriv_coeff (f := ((1 - X : K[X]) ^ e)) k 0
  rw [zero_add, Nat.choose_self, Nat.cast_one, one_mul] at h
  rw [← h, coeff_zero_eq_eval_zero, hasse_one_sub_pow, eval_mul, eval_C, eval_pow, eval_sub,
    eval_one, eval_X, sub_zero, one_pow, mul_one]

/-- The block `b₀` of `Ψ_λ` at `X^{t b₀ + k}`, `k < t`. -/
theorem Psi_coeff_block (t : ℕ) (lam : Idx A M → K) (b₀ : Fin M)
    (hlow : ∀ i b d, b < b₀ → lam (i, b, d) = 0) (k : ℕ) (hk : k < t) :
    (Psi t lam).coeff (t * b₀ + k) =
      ∑ id : Fin A × Fin M, lam (id.1, b₀, id.2) * ((1 - X : K[X]) ^ (t * id.2 + id.1)).coeff k := by
  unfold Psi fpoly
  rw [finsetSum_coeff, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_prod_type, Finset.sum_eq_single b₀]
  · apply Finset.sum_congr rfl
    intro d _
    dsimp only
    rw [coeff_C_mul, zero_add, coeff_X_pow_mul', if_pos (by omega), show t * b₀ + k - t * b₀ = k by omega]
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro d _
    dsimp only
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · rw [hlow i b d hlt, C_0, zero_mul, coeff_zero]
    · rw [coeff_C_mul, zero_add, coeff_X_pow_mul', if_neg, mul_zero]
      have : (b₀ : ℕ) + 1 ≤ b := hgt
      have := Nat.mul_le_mul_left t this
      rw [mul_add, mul_one] at this
      omega
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **`Ψ_λ ≠ 0`** for `λ ≠ 0` (over `ZMod p`, `A·M ≤ t`, `t·M ≤ p`). -/
theorem Psi_ne_zero (p : ℕ) [Fact p.Prime] (t A M : ℕ) (hAM : A * M ≤ t) (htp : t * M ≤ p)
    (lam : Idx A M → ZMod p) (hlam : lam ≠ 0) : Psi t lam ≠ 0 := by
  classical
  obtain ⟨k₀, hk₀⟩ : ∃ k₀, lam k₀ ≠ 0 := by
    by_contra h; push Not at h; exact hlam (funext h)
  have hM : 0 < M := Fin.pos k₀.2.1
  have hA : 0 < A := Fin.pos k₀.1
  have hAt : A ≤ t := le_trans (Nat.le_mul_of_pos_right A hM) hAM
  set B := univ.filter (fun b : Fin M => ∃ i d, lam (i, b, d) ≠ 0)
  have hB : B.Nonempty := ⟨k₀.2.1, by simp only [B, mem_filter, mem_univ, true_and]; exact ⟨k₀.1, k₀.2.2, hk₀⟩⟩
  set b₀ := B.min' hB
  have hb₀ : b₀ ∈ B := B.min'_mem hB
  have hlow : ∀ i b d, b < b₀ → lam (i, b, d) = 0 := by
    intro i b d hb
    by_contra h
    have : b ∈ B := by simp only [B, mem_filter, mem_univ, true_and]; exact ⟨i, d, h⟩
    exact absurd (B.min'_le b this) (not_le.mpr hb)
  -- some coefficient of the block below `A·M` is nonzero
  obtain ⟨k, hk, hne⟩ : ∃ k < A * M, ∑ id : Fin A × Fin M,
      lam (id.1, b₀, id.2) * ((1 - X : (ZMod p)[X]) ^ (t * id.2 + id.1)).coeff k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hν := falling_annihilate (fun id : Fin A × Fin M => lam (id.1, b₀, id.2))
      (fun id => (((t * id.2 + id.1 : ℕ)) : ZMod p))
      (by
        intro x y hxy
        simp only at hxy
        have hx : t * (x.2 : ℕ) + x.1 < p := by
          have h1 := x.1.isLt; have h2 := x.2.isLt
          have : t * (x.2 : ℕ) ≤ t * (M - 1) := Nat.mul_le_mul_left t (by omega)
          have : t * (M - 1) + t = t * M := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        have hy : t * (y.2 : ℕ) + y.1 < p := by
          have h1 := y.1.isLt; have h2 := y.2.isLt
          have : t * (y.2 : ℕ) ≤ t * (M - 1) := Nat.mul_le_mul_left t (by omega)
          have : t * (M - 1) + t = t * M := by
            rw [← Nat.mul_succ]; congr 1; omega
          omega
        have e := congrArg ZMod.val hxy
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at e
        have hx1 : (x.1 : ℕ) < t := by have := x.1.isLt; omega
        have hy1 : (y.1 : ℕ) < t := by have := y.1.isLt; omega
        have ed : (x.2 : ℕ) = y.2 := by
          have h1 : (t * (x.2 : ℕ) + x.1) / t = x.2 := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hx1, add_zero]
          have h2 : (t * (y.2 : ℕ) + y.1) / t = y.2 := by
            rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hy1, add_zero]
          rw [← h1, ← h2, e]
        have ei : (x.1 : ℕ) = y.1 := by rw [ed] at e; omega
        exact Prod.ext (Fin.ext ei) (Fin.ext ed))
      (by
        intro k hk
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hk
        have h0 := hall k hk
        simp only [coeff_one_sub_pow] at h0
        have : ∑ id : Fin A × Fin M, lam (id.1, b₀, id.2) *
            (descPochhammer (ZMod p) k).eval (((t * id.2 + id.1 : ℕ)) : ZMod p) =
            (k.factorial : ZMod p) * (-1) ^ k * ∑ id : Fin A × Fin M, lam (id.1, b₀, id.2) *
              ((((t * id.2 + id.1).choose k : ℕ) : ZMod p) * (-1) ^ k) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro id _
          rw [descPochhammer_eval_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
          push_cast
          have : ((-1 : ZMod p) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
          linear_combination (lam (id.1, b₀, id.2) * (k.factorial : ZMod p) *
            (((t * id.2 + id.1).choose k : ℕ) : ZMod p)) * this.symm
        rw [this, h0, mul_zero])
    obtain ⟨i, d, hid⟩ := (by simpa [B] using hb₀ : ∃ i d, lam (i, b₀, d) ≠ 0)
    exact hid (congrFun hν (i, d))
  intro h0
  have := Psi_coeff_block t lam b₀ hlow k (by omega)
  rw [h0, coeff_zero] at this
  exact hne this.symm

end Erdos10.E2.Stepanov
