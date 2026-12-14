import E5.Assemble3

/-!
# Theorem 6.14 (A‴), arithmetic part I: the residue-class variance from Lemma 6.13 (character form)

For `q ≥ 1`, a coefficient function `c`, and `ψ(χ) = Σ_{n∈S} χ(n) c(n)`, the residue sums
`C(u) = Σ_{n∈S, n ≡ u} c(n)` (`u` a unit) satisfy
`Σ_{u unit} |C(u) − ψ(1)/φ(q)|² ≤ φ(q)^{−1} Σ_{χ ≠ 1} |ψ(χ)|² ≤ max_{χ≠1} |ψ(χ)|²`
(orthogonality of Dirichlet characters, both ways).
-/

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

section Var

variable {q : ℕ} [NeZero q]

/-- orthogonality over characters -/
lemma orth_chars (u : (ZMod q)ˣ) (b : ZMod q) :
    ∑ χ : DirichletCharacter ℂ q, star (χ u) * χ b = if b = u then (Nat.totient q : ℂ) else 0 := by
  have e : ∀ χ : DirichletCharacter ℂ q, star (χ u) * χ b = χ ((u⁻¹ : (ZMod q)ˣ) * b) := by
    intro χ
    rw [MulChar.star_apply', MulChar.inv_apply, Ring.inverse_unit, map_mul]
  simp_rw [e]
  rw [DirichletCharacter.sum_characters_eq]
  congr 1
  apply propext
  constructor
  · intro h
    have := congrArg (fun x => (u : ZMod q) * x) h
    simp only [mul_one, ← mul_assoc, Units.mul_inv, one_mul] at this
    exact this
  · intro h; rw [h]; simp

/-- orthogonality over residues -/
lemma orth_res (χ χ' : DirichletCharacter ℂ q) :
    ∑ a : ZMod q, star (χ a) * χ' a = if χ = χ' then (Nat.totient q : ℂ) else 0 := by
  classical
  have e : ∀ a : ZMod q, star (χ a) * χ' a = (χ⁻¹ * χ') a := by
    intro a; rw [MulChar.star_apply', MulChar.coeToFun_mul, Pi.mul_apply]
  simp_rw [e]
  split_ifs with h
  · subst h
    rw [inv_mul_cancel, MulChar.sum_one_eq_card_units, ZMod.card_units_eq_totient]
  · apply MulChar.sum_eq_zero_of_ne_one
    intro h1; apply h
    have := congrArg (fun ξ => χ * ξ) h1
    simpa [← mul_assoc] using this.symm

variable (S : Finset ℕ) (c : ℕ → ℂ)

/-- `ψ(χ) = Σ_{n∈S} χ(n) c(n)` -/
noncomputable def psiC (χ : DirichletCharacter ℂ q) : ℂ := ∑ n ∈ S, χ (n : ZMod q) * c n

/-- residue sums `C(u) = Σ_{n∈S, n ≡ u} c(n)` -/
noncomputable def Cres (u : ZMod q) : ℂ := ∑ n ∈ S.filter (fun n : ℕ => ((n : ℕ) : ZMod q) = u), c n

/-- the nontrivial-character part -/
noncomputable def Gnt (a : ZMod q) : ℂ :=
  ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, star (χ a) * psiC S c χ

lemma Cres_eq (u : (ZMod q)ˣ) :
    (Nat.totient q : ℂ) * Cres S c (u : ZMod q) = psiC S c (1 : DirichletCharacter ℂ q) + Gnt S c (u : ZMod q) := by
  classical
  have h1 : ∑ χ : DirichletCharacter ℂ q, star (χ u) * psiC S c χ = (Nat.totient q : ℂ) * Cres S c (u : ZMod q) := by
    unfold psiC Cres
    simp_rw [mul_sum]
    rw [sum_comm]
    simp_rw [← mul_assoc, ← sum_mul, orth_chars u]
    rw [sum_filter]
    apply sum_congr rfl; intro n _
    split_ifs <;> simp
  rw [← h1, ← add_sum_erase _ _ (mem_univ 1)]
  unfold Gnt
  simp [MulChar.one_apply_coe]
  try ring

lemma sum_Gnt_sq :
    ∑ a : ZMod q, (‖Gnt S c a‖ ^ 2 : ℝ) =
      Nat.totient q * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiC S c χ‖ ^ 2 := by
  classical
  set T := (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1
  have key : ∑ a : ZMod q, ((‖Gnt S c a‖ ^ 2 : ℝ) : ℂ) =
      ((Nat.totient q * ∑ χ ∈ T, ‖psiC S c χ‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ a : ZMod q, ((‖Gnt S c a‖ ^ 2 : ℝ) : ℂ) =
        ∑ χ ∈ T, ∑ χ' ∈ T, psiC S c χ * conj (psiC S c χ') * (star (χ a) * χ' a) := by
      intro a
      rw [Complex.ofReal_pow, ← Complex.mul_conj', Gnt, map_sum, sum_mul_sum]
      apply sum_congr rfl; intro χ _; apply sum_congr rfl; intro χ' _
      rw [map_mul]
      have : conj (star (χ' a)) = χ' a := by rw [← Complex.star_def, star_star]
      rw [this]; ring
    simp_rw [e1]
    have e2 : ∑ a : ZMod q, ∑ χ ∈ T, ∑ χ' ∈ T, psiC S c χ * conj (psiC S c χ') * (star (χ a) * χ' a) =
        ∑ χ ∈ T, ∑ χ' ∈ T, psiC S c χ * conj (psiC S c χ') * ∑ a : ZMod q, star (χ a) * χ' a := by
      rw [sum_comm]; apply sum_congr rfl; intro χ _
      rw [sum_comm]; apply sum_congr rfl; intro χ' _
      rw [mul_sum]
    rw [e2]
    simp_rw [orth_res]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro χ _
    rw [sum_eq_single χ]
    · rw [if_pos rfl, ← Complex.mul_conj']; ring
    · intro χ' _ h; rw [if_neg (Ne.symm h), mul_zero]
    · intro h; exact absurd ‹χ ∈ T› h
  exact_mod_cast key

/-- **Residue-class variance.** If `|ψ(χ)| ≤ M` for every `χ ≠ 1`, then
`Σ_{u unit} |C(u) − ψ(1)/φ(q)|² ≤ M²`. -/
theorem res_variance (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiC S c χ‖ ≤ M) :
    ∑ u : (ZMod q)ˣ, ‖Cres S c (u : ZMod q) - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q‖ ^ 2 ≤ M ^ 2 := by
  classical
  have hφ : (0 : ℝ) < Nat.totient q := by
    exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφc : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have e : ∀ u : (ZMod q)ˣ, ‖Cres S c (u : ZMod q) - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q‖ ^ 2 =
      ‖Gnt S c (u : ZMod q)‖ ^ 2 / (Nat.totient q : ℝ) ^ 2 := by
    intro u
    have : Cres S c (u : ZMod q) - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q = Gnt S c (u : ZMod q) / Nat.totient q := by
      have := Cres_eq S c u
      field_simp; linear_combination this
    rw [this, norm_div, Complex.norm_natCast, div_pow]
  simp_rw [e]
  rw [← sum_div]
  have hsub : ∑ u : (ZMod q)ˣ, ‖Gnt S c (u : ZMod q)‖ ^ 2 ≤ ∑ a : ZMod q, ‖Gnt S c a‖ ^ 2 := by
    have := sum_map (Finset.univ : Finset (ZMod q)ˣ) ⟨((↑) : (ZMod q)ˣ → ZMod q), Units.val_injective⟩
      (fun a => ‖Gnt S c a‖ ^ 2)
    simp only [Function.Embedding.coeFn_mk] at this
    rw [← this]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have hcard : ((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card ≤ Nat.totient q := by
    have h1 := card_erase_le (s := (Finset.univ : Finset (DirichletCharacter ℂ q))) (a := 1)
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ q)).card = Nat.totient q := by
      rw [card_univ, ← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
    omega
  have hchars : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiC S c χ‖ ^ 2 ≤
      Nat.totient q * M ^ 2 := by
    calc ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiC S c χ‖ ^ 2
        ≤ ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, M ^ 2 := by
          apply sum_le_sum; intro χ hχ
          exact pow_le_pow_left₀ (norm_nonneg _) (hM χ (ne_of_mem_erase hχ)) 2
      _ = (((Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1).card : ℝ) * M ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ Nat.totient q * M ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (sq_nonneg _); exact_mod_cast hcard
  rw [div_le_iff₀ (by positivity)]
  calc ∑ u : (ZMod q)ˣ, ‖Gnt S c (u : ZMod q)‖ ^ 2 ≤ ∑ a : ZMod q, ‖Gnt S c a‖ ^ 2 := hsub
    _ = Nat.totient q * ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖psiC S c χ‖ ^ 2 :=
        sum_Gnt_sq S c
    _ ≤ Nat.totient q * (Nat.totient q * M ^ 2) := mul_le_mul_of_nonneg_left hchars hφ.le
    _ = M ^ 2 * (Nat.totient q : ℝ) ^ 2 := by ring

end Var

end E5
