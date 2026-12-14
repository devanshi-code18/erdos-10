import E7.Trapezoid

/-!
# Theorem `thm:barriers-identity`, polynomial core

For an upper-triangular exponent matrix `H` (row `i` vanishes before column `i`, has a positive entry at column `i`,
and the last row is a pure power of its variable), `n ≠ 0` and nonzero `α_i`,
`F = n − Σ_i α_i X^{H_i} ∈ ℂ[X_0, …, X_s]` has a prime factor of multiplicity one not dividing any variable, and is
irreducible once there are at least two rows (`poly_main`).

Induction on the number of rows. Peeling `X_0` (`MvPolynomial.finSuccEquiv`), only row `0` involves `X_0`, so
`F = F' − m·X_0^h` with `F'` the same polynomial for the other rows and `m` a monomial; Eisenstein's criterion at the
prime factor of `F'` given by induction gives irreducibility. One row: `n − αX_0^h` has the simple factor `X_0 − r`.
-/

namespace E7.IdentityPoly

section binom
open Polynomial

/-- **Eisenstein for binomials over a domain** -/
theorem binom_irreducible_gen {R : Type*} [CommRing R] [IsDomain R] (A B : R) (a : ℕ) (ha : 0 < a)
    (hrel : IsRelPrime A B) (p : R) (hp : Prime p) (hpB : p ∣ B) (hpB2 : ¬ p ^ 2 ∣ B) (hpA : ¬ p ∣ A) :
    Irreducible (C B - C A * X ^ a : R[X]) := by
  have hA0 : A ≠ 0 := by rintro rfl; exact hpA (dvd_zero _)
  set f : R[X] := C B - C A * X ^ a
  have hf : f = C B + C (-A) * X ^ a := by simp only [f, map_neg]; ring
  have hdeg1 : (C (-A) * X ^ a : R[X]).degree = a := degree_C_mul_X_pow a (neg_ne_zero.2 hA0)
  have hdegB : (C B : R[X]).degree < (C (-A) * X ^ a : R[X]).degree := by
    rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast ha)
  have hdeg : f.degree = a := by rw [hf, degree_add_eq_right_of_degree_lt hdegB, hdeg1]
  have hlead : f.leadingCoeff = -A := by
    rw [hf, leadingCoeff_add_of_degree_lt hdegB, leadingCoeff_C_mul_X_pow]
  have hcoeff : ∀ k : ℕ, f.coeff k = (if k = 0 then B else 0) + (if k = a then -A else 0) := by
    intro k; rw [hf, Polynomial.coeff_add, coeff_C, coeff_C_mul_X_pow]
  have hc0 : f.coeff 0 = B := by rw [hcoeff]; simp [ha.ne]
  have hca : f.coeff a = -A := by rw [hcoeff]; simp [ha.ne']
  set P : Ideal R := Ideal.span {p}
  have hP : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).2 hp
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    rw [C_dvd_iff_dvd_coeff] at hc
    have h1 := hc 0; have h2 := hc a
    rw [hc0] at h1; rw [hca, dvd_neg] at h2
    exact hrel h2 h1
  refine irreducible_of_eisenstein_criterion hP ?_ ?_ (by rw [hdeg]; exact_mod_cast ha) ?_ hprim
  · rw [hlead, Ideal.mem_span_singleton, dvd_neg]; exact hpA
  · intro k hk
    rw [hdeg] at hk
    have hk' : k < a := by exact_mod_cast hk
    rw [hcoeff, if_neg hk'.ne, add_zero]
    split_ifs
    · exact Ideal.mem_span_singleton.2 hpB
    · exact P.zero_mem
  · rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hpB2

end binom

open MvPolynomial

/-- `F = n − Σ_i α_i X^{H_i}` -/
noncomputable def polyF {m s : ℕ} (n : ℂ) (α : Fin m → ℂ) (H : Fin m → Fin s → ℕ) : MvPolynomial (Fin s) ℂ :=
  C n - ∑ i, C (α i) * ∏ j, X j ^ (H i j)

lemma constantCoeff_polyF {m s : ℕ} (n : ℂ) (α : Fin m → ℂ) (H : Fin m → Fin s → ℕ)
    (hH : ∀ i, ∃ j, 0 < H i j) : constantCoeff (polyF n α H) = n := by
  simp only [polyF, map_sub, map_sum, map_mul, map_prod, map_pow, constantCoeff_C, constantCoeff_X]
  rw [Finset.sum_eq_zero, sub_zero]
  intro i _
  obtain ⟨j, hj⟩ := hH i
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (zero_pow hj.ne'), mul_zero]

lemma not_X_dvd_of_constantCoeff {s : ℕ} {F : MvPolynomial (Fin s) ℂ} (hF : constantCoeff F ≠ 0) (j : Fin s) :
    ¬ X j ∣ F := by
  rintro ⟨c, rfl⟩; apply hF; simp

lemma prime_dvd_monomial {s : ℕ} {q : MvPolynomial (Fin s) ℂ} (hq : Prime q) (a : ℂ) (ha : a ≠ 0)
    (e : Fin s → ℕ) (h : q ∣ C a * ∏ j, X j ^ e j) : ∃ j, q ∣ X j := by
  rcases hq.dvd_or_dvd h with h1 | h1
  · exact absurd (isUnit_of_dvd_unit h1 ((Ne.isUnit ha).map C)) hq.not_isUnit
  · obtain ⟨j, -, hj⟩ := hq.exists_mem_finset_dvd h1
    exact ⟨j, hq.dvd_of_dvd_pow hj⟩

lemma X_dvd_of_dvd_X {s : ℕ} {q : MvPolynomial (Fin s) ℂ} (hq : ¬ IsUnit q) {j : Fin s} (h : q ∣ X j) :
    X j ∣ q := by
  obtain ⟨c, hc⟩ := h
  rcases (prime_X (R := ℂ) (i := j)).irreducible.isUnit_or_isUnit hc with hu | hu
  · exact absurd hu hq
  · exact ⟨↑hu.unit⁻¹, by rw [hc, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

lemma finSuccEquiv_mono {s : ℕ} (a : ℂ) (e : Fin (s + 1) → ℕ) :
    MvPolynomial.finSuccEquiv ℂ s (C a * ∏ j, X j ^ e j) =
      Polynomial.C (C a * ∏ j : Fin s, X j ^ e j.succ) * Polynomial.X ^ e 0 := by
  rw [Fin.prod_univ_succ, map_mul, map_mul, map_pow, finSuccEquiv_X_zero, map_prod]
  simp only [map_pow, finSuccEquiv_X_succ]
  have hP : ∏ j : Fin s, (Polynomial.C (X j : MvPolynomial (Fin s) ℂ)) ^ e j.succ =
      Polynomial.C (∏ j : Fin s, X j ^ e j.succ) := by
    rw [map_prod]; simp [Polynomial.C_pow]
  rw [hP, Polynomial.C_mul]
  rw [show MvPolynomial.finSuccEquiv ℂ s (C a) = Polynomial.C (C a) from by
    simpa using (MvPolynomial.finSuccEquiv ℂ s).commutes a]
  ring

/-- `(X − a)² ∣ f` forces `f'(a) = 0` -/
lemma derivative_eval_eq_zero_of_sq_dvd' {R : Type*} [CommRing R] {f : Polynomial R} {a : R}
    (h : (Polynomial.X - Polynomial.C a) ^ 2 ∣ f) : (Polynomial.derivative f).eval a = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [Polynomial.derivative_mul, Polynomial.derivative_pow]

/-- the shape of the exponent matrix -/
structure Shape {k s : ℕ} (H : Fin (k + 1) → Fin (s + 1) → ℕ) : Prop where
  tri : ∀ i j, j.val < i.val → H i j = 0
  diag : ∀ i, ∃ j, j.val = i.val ∧ 0 < H i j
  last : ∀ j, k < j.val → H (Fin.last k) j = 0

lemma Shape.pos {k s : ℕ} {H : Fin (k + 1) → Fin (s + 1) → ℕ} (hH : Shape H) (i : Fin (k + 1)) :
    ∃ j, 0 < H i j := let ⟨j, _, hj⟩ := hH.diag i; ⟨j, hj⟩

lemma finSuccEquiv_C' {s : ℕ} (a : ℂ) :
    MvPolynomial.finSuccEquiv ℂ s (C a) = Polynomial.C (C a) := by
  simpa using (MvPolynomial.finSuccEquiv ℂ s).commutes a

/-- **the polynomial core of `thm:barriers-identity`** -/
theorem poly_main (k : ℕ) : ∀ (s : ℕ) (n : ℂ) (α : Fin (k + 1) → ℂ) (H : Fin (k + 1) → Fin (s + 1) → ℕ),
    n ≠ 0 → (∀ i, α i ≠ 0) → Shape H →
    (∃ p, Prime p ∧ p ∣ polyF n α H ∧ ¬ p ^ 2 ∣ polyF n α H ∧ ∀ j, ¬ p ∣ X j) ∧
      (1 ≤ k → Irreducible (polyF n α H)) := by
  induction k with
  | zero =>
    intro s n α H hn hα hH
    refine ⟨?_, fun h => absurd h (by omega)⟩
    obtain ⟨j₀, hj₀, hpos⟩ := hH.diag 0
    have hj₀' : j₀ = 0 := Fin.ext (by simpa using hj₀)
    subst hj₀'
    have hz : ∀ j : Fin s, H 0 j.succ = 0 := fun j => hH.last j.succ (by simp)
    set e := MvPolynomial.finSuccEquiv ℂ s
    have he : e (polyF n α H) = Polynomial.C (C n) - Polynomial.C (C (α 0)) * Polynomial.X ^ (H 0 0) := by
      simp only [e, polyF, map_sub, map_sum, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero,
        finSuccEquiv_mono, finSuccEquiv_C']
      simp [hz]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (n / α 0) hpos
    have hr0 : r ≠ 0 := by
      rintro rfl; rw [zero_pow hpos.ne'] at hr; exact div_ne_zero hn (hα 0) hr.symm
    have hαr : α 0 * r ^ (H 0 0) = n := by rw [hr, mul_div_cancel₀ _ (hα 0)]
    set p' : Polynomial (MvPolynomial (Fin s) ℂ) := Polynomial.X - Polynomial.C (C r)
    have hp' : Prime p' := Polynomial.prime_X_sub_C _
    refine ⟨e.symm p', (MulEquiv.prime_iff e.symm).2 hp', ?_, ?_, ?_⟩
    · rw [← map_dvd_iff e, AlgEquiv.apply_symm_apply, he, Polynomial.dvd_iff_isRoot]
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← C_pow, ← C_mul, ← C_sub, hαr, sub_self, C_0]
    · rw [← map_dvd_iff e, map_pow, AlgEquiv.apply_symm_apply, he]
      intro h2
      have hd := derivative_eval_eq_zero_of_sq_dvd' h2
      rw [Polynomial.derivative_sub, Polynomial.derivative_C, zero_sub, Polynomial.derivative_C_mul_X_pow,
        Polynomial.eval_neg, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        neg_eq_zero] at hd
      have : (C (α 0 * (H 0 0 : ℂ) * r ^ (H 0 0 - 1)) : MvPolynomial (Fin s) ℂ) = 0 := by
        rw [C_mul, C_mul, C_pow]; simpa using hd
      rw [MvPolynomial.C_eq_zero] at this
      have hH0 : ((H 0 0 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      exact mul_ne_zero (mul_ne_zero (hα 0) hH0) (pow_ne_zero _ hr0) this
    · intro j
      rw [← map_dvd_iff e, AlgEquiv.apply_symm_apply, Polynomial.dvd_iff_isRoot]
      refine Fin.cases ?_ (fun j' => ?_) j
      · rw [finSuccEquiv_X_zero]; simp only [Polynomial.IsRoot, Polynomial.eval_X, MvPolynomial.C_eq_zero]
        exact hr0
      · rw [finSuccEquiv_X_succ]; simp only [Polynomial.IsRoot, Polynomial.eval_C]; exact X_ne_zero _
  | succ k ih =>
    intro s n α H hn hα hH
    obtain ⟨j₁, hj₁, -⟩ := hH.diag 1
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by have := j₁.isLt; simp at hj₁; omega⟩
    set H' : Fin (k + 1) → Fin (s' + 1) → ℕ := fun i j => H i.succ j.succ
    have hH' : Shape H' := by
      refine ⟨fun i j hij => hH.tri _ _ (by simp; omega), fun i => ?_, fun j hj => ?_⟩
      · obtain ⟨j, hj, hpos⟩ := hH.diag i.succ
        obtain ⟨j', rfl⟩ : ∃ j', j = j'.succ := ⟨j.pred (by intro h; subst h; simp at hj), by simp⟩
        exact ⟨j', by simpa using hj, hpos⟩
      · have := hH.last j.succ (by simp; omega)
        simpa [H', Fin.succ_last] using this
    obtain ⟨⟨p, hp, hpF, hpF2, hpX⟩, -⟩ := ih s' n (fun i => α i.succ) H' hn (fun i => hα _) hH'
    set F' := polyF n (fun i => α i.succ) H'
    obtain ⟨j₀, hj₀, hh⟩ := hH.diag 0
    have hj₀' : j₀ = 0 := Fin.ext (by simpa using hj₀)
    subst hj₀'
    set m : MvPolynomial (Fin (s' + 1)) ℂ := C (α 0) * ∏ j : Fin (s' + 1), X j ^ H 0 j.succ
    set e := MvPolynomial.finSuccEquiv ℂ (s' + 1)
    have h0 : ∀ i : Fin (k + 1), H i.succ 0 = 0 := fun i => hH.tri _ _ (by simp)
    have he : e (polyF n α H) = Polynomial.C F' - Polynomial.C m * Polynomial.X ^ (H 0 0) := by
      rw [polyF, map_sub, finSuccEquiv_C', Fin.sum_univ_succ, map_add, finSuccEquiv_mono, map_sum]
      simp only [e, finSuccEquiv_mono, h0, pow_zero, mul_one]
      simp only [F', polyF, m, H', map_sub, map_sum]
      ring
    have hcF' : constantCoeff F' = n := constantCoeff_polyF _ _ _ hH'.pos
    have hcF : constantCoeff (polyF n α H) = n := constantCoeff_polyF _ _ _ hH.pos
    have hm0 : m ≠ 0 := by
      refine mul_ne_zero (by rw [Ne, C_eq_zero]; exact hα 0) ?_
      exact Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ (X_ne_zero _)
    have hirr_e : Irreducible (e (polyF n α H)) := by
      rw [he]
      refine binom_irreducible_gen m F' (H 0 0) hh ?_ p hp hpF hpF2 ?_
      · refine WfDvdMonoid.isRelPrime_of_no_irreducible_factors (fun h => hm0 h.1) ?_
        intro z hz hzm hzF
        obtain ⟨j, hj⟩ := prime_dvd_monomial hz.prime (α 0) (hα 0) _ hzm
        exact not_X_dvd_of_constantCoeff (hcF'.symm ▸ hn) j ((X_dvd_of_dvd_X hz.not_isUnit hj).trans hzF)
      · intro hpm
        obtain ⟨j, hj⟩ := prime_dvd_monomial hp (α 0) (hα 0) _ hpm
        exact hpX j hj
    have hirr : Irreducible (polyF n α H) := (MulEquiv.irreducible_iff e).1 hirr_e
    refine ⟨⟨polyF n α H, hirr.prime, dvd_rfl, ?_, ?_⟩, fun _ => hirr⟩
    · rintro ⟨c, hc⟩
      have : polyF n α H * (polyF n α H * c) = polyF n α H * 1 := by
        rw [← mul_assoc, ← sq, ← hc, mul_one]
      exact hirr.not_isUnit (isUnit_iff_exists_inv.2 ⟨c, mul_left_cancel₀ hirr.ne_zero this⟩)
    · intro j hj
      exact not_X_dvd_of_constantCoeff (hcF.symm ▸ hn) j (X_dvd_of_dvd_X hirr.not_isUnit hj)

end E7.IdentityPoly
