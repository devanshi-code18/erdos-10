import E7.IdentityPoly

/-!
# `r`-variable Laurent polynomials: transfer of irreducibility from `MvPolynomial`

`ιr : ℂ[X_0, …, X_{r−1}] →+* ℂ[ℤ^r]` (exponents `ℕ^r ⊆ ℤ^r`) is injective, every Laurent polynomial times a large
monomial is in its image, and an irreducible polynomial divisible by no variable stays irreducible
(`irreducible_ιr`).
-/

open MvPolynomial AddMonoidAlgebra

namespace E7.LaurentR

open E7.BarrierProps

variable {r : ℕ}

/-- `ℕ^r → ℤ^r` -/
def toZ (r : ℕ) : (Fin r →₀ ℕ) →+ (Fin r → ℤ) where
  toFun m j := (m j : ℤ)
  map_zero' := by funext j; simp
  map_add' a b := by funext j; simp

lemma toZ_injective : Function.Injective (toZ r) := by
  intro a b h
  ext j
  have := congrFun h j
  simp only [toZ, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at this
  exact_mod_cast this

/-- polynomials inside Laurent polynomials -/
noncomputable def ιr (r : ℕ) : MvPolynomial (Fin r) ℂ →+* Laurent r :=
  AddMonoidAlgebra.mapDomainRingHom ℂ (toZ r)

lemma ιr_injective : Function.Injective (ιr r) :=
  AddMonoidAlgebra.mapDomain_injective toZ_injective

lemma ιr_monomial (m : Fin r →₀ ℕ) (a : ℂ) : ιr r (monomial m a) = single (toZ r m) a := by
  rw [← single_eq_monomial]
  exact AddMonoidAlgebra.mapDomain_single

lemma ιr_C (a : ℂ) : ιr r (C a) = single 0 a := by
  rw [← monomial_zero', ιr_monomial, map_zero]

lemma ιr_X (j : Fin r) : ιr r (X j) = single (Pi.single j 1) 1 := by
  rw [X, ιr_monomial]; congr 1; funext t
  simp [toZ, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- the monomial `X^{(N,…,N)}` -/
noncomputable def monoR (r N : ℕ) : Laurent r := single (fun _ => (N : ℤ)) 1

lemma ιr_Z (N : ℕ) : ιr r (∏ j, X j ^ N) = monoR r N := by
  rw [map_prod]
  simp only [map_pow, ιr_X, single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one]
  rw [monoR]; congr 1; funext t
  simp [Finset.sum_apply, Pi.single_apply]

lemma isUnit_monoR (N : ℕ) : IsUnit (monoR r N) := by
  refine isUnit_iff_exists_inv.2 ⟨single (-(fun _ => (N : ℤ))) 1, ?_⟩
  rw [monoR, single_mul_single, add_neg_cancel, mul_one]; rfl

lemma monoR_add (N M : ℕ) : monoR r (N + M) = monoR r N * monoR r M := by
  rw [monoR, monoR, monoR, single_mul_single, mul_one]; congr 1

lemma exists_monoR_mul (s : Laurent r) : ∃ N : ℕ, ∃ f : MvPolynomial (Fin r) ℂ, monoR r N * s = ιr r f := by
  induction s using AddMonoidAlgebra.induction_on with
  | of g =>
    set N : ℕ := ∑ j, (g j).natAbs
    have hN : ∀ j, 0 ≤ (N : ℤ) + g j := by
      intro j
      have h1 : (g j).natAbs ≤ N := Finset.single_le_sum (f := fun j => (g j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
      omega
    refine ⟨N, monomial (Finsupp.equivFunOnFinite.symm fun j => ((N : ℤ) + g j).toNat) 1, ?_⟩
    rw [ιr_monomial, monoR, of_apply, single_mul_single, mul_one]
    congr 1; funext t
    have := hN t
    simp [toZ]
    omega
  | add x y hx hy =>
    obtain ⟨N₁, f₁, h₁⟩ := hx
    obtain ⟨N₂, f₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, (∏ j, X j ^ N₂) * f₁ + (∏ j, X j ^ N₁) * f₂, ?_⟩
    rw [map_add, map_mul, map_mul, ιr_Z, ιr_Z, ← h₁, ← h₂, mul_add, monoR_add]
    ring
  | smul c x hx =>
    obtain ⟨N, f, h⟩ := hx
    refine ⟨N, C c * f, ?_⟩
    rw [map_mul, ← h, ιr_C, mul_smul_comm, Algebra.smul_def]
    rfl

lemma dvd_X_of_irreducible_dvd {f : MvPolynomial (Fin r) ℂ} (hf : Irreducible f) {j : Fin r} (h : f ∣ X j) :
    X j ∣ f := E7.IdentityPoly.X_dvd_of_dvd_X hf.not_isUnit h

/-- **Transfer of irreducibility** to `ℂ[ℤ^r]` -/
theorem irreducible_ιr {f : MvPolynomial (Fin r) ℂ} (hf : Irreducible f) (h0 : ∀ j, ¬ X j ∣ f) :
    Irreducible (ιr r f) := by
  have hp : Prime f := hf.prime
  have hf0 : f ≠ 0 := hf.ne_zero
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.1 hu
    obtain ⟨N, h₀, hN⟩ := exists_monoR_mul u
    have e : ιr r (f * h₀) = ιr r (∏ j, X j ^ N) := by
      rw [map_mul, ← hN, ιr_Z, ← mul_assoc, mul_comm (ιr r f), mul_assoc, hu', mul_one]
    have hdvd : f ∣ ∏ j, X j ^ N := ⟨h₀, (ιr_injective e).symm⟩
    obtain ⟨j, -, hj⟩ := hp.exists_mem_finset_dvd hdvd
    exact h0 j (dvd_X_of_irreducible_dvd hf (hp.dvd_of_dvd_pow hj))
  · obtain ⟨N₁, g₀, hg⟩ := exists_monoR_mul g
    obtain ⟨N₂, h₀, hh⟩ := exists_monoR_mul h
    have e : ιr r ((∏ j, X j ^ (N₁ + N₂)) * f) = ιr r (g₀ * h₀) := by
      rw [map_mul, map_mul, ιr_Z, ← hg, ← hh, hgh, monoR_add]; ring
    have e' := ιr_injective e
    rcases hp.dvd_or_dvd ⟨∏ j, X j ^ (N₁ + N₂), by rw [← e']; ring⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      rw [hk] at e'
      have e'' : ∏ j, X j ^ (N₁ + N₂) = k * h₀ := by
        apply mul_left_cancel₀ hf0; rw [mul_comm, e']; ring
      have hu : IsUnit (ιr r h₀) := by
        have := congrArg (ιr r) e''
        rw [ιr_Z, map_mul] at this
        exact isUnit_of_mul_isUnit_right (this ▸ isUnit_monoR _)
      rw [← hh] at hu
      exact isUnit_of_mul_isUnit_right hu
    · left
      rw [hk] at e'
      have e'' : ∏ j, X j ^ (N₁ + N₂) = g₀ * k := by
        apply mul_left_cancel₀ hf0; rw [mul_comm, e']; ring
      have hu : IsUnit (ιr r g₀) := by
        have := congrArg (ιr r) e''
        rw [ιr_Z, map_mul] at this
        exact isUnit_of_mul_isUnit_left (this ▸ isUnit_monoR _)
      rw [← hg] at hu
      exact isUnit_of_mul_isUnit_right hu

end E7.LaurentR
