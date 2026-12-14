import E7.Laurent2

/-!
# Proposition `prop:barriers-parallelogram` (parallelogram families)

`P = n − c₁X^{m₁} − c₂X^{m₂} − c₃X^{m₁+m₂}` with `m₁, m₂` independent, `c_i = 2^{a_i}`, `n ≥ 1`, is irreducible
in `ℂ[X₁^{±1}, X₂^{±1}]`.

Route (replacing the paper's Kummer-cover argument by Eisenstein's criterion). In coordinates adapted to `m₂`
(`exists_adapted`: `m₂ ↦ (0, ℓ)`, `m₁ ↦ (a, b)`, `a > 0`) and after a monomial unit,
`P = Z₂^s(n − c₂Z₂^ℓ) − Z₂^t(c₁ + c₃Z₂^ℓ)·Z₁^a` with `s = 0` or `t = 0`. As a polynomial in `Z₁` over `ℂ[Z₂]` this
is a binomial with coprime coefficients (`n/c₂ > 0 > −c₁/c₃`), and it is Eisenstein at `Z₂ − r` for a root `r`
of `n − c₂Z₂^ℓ` (a simple root, and `c₁ + c₃r^ℓ ≠ 0`). Irreducibility passes to the Laurent ring
(`Laurent2.irreducible_ι`).
-/

open Polynomial AddMonoidAlgebra

namespace E7.Parallelogram

open E7.BarrierProps E7.Laurent2

/-- `(X − r)² ∣ p` forces `p'(r) = 0` -/
lemma derivative_eval_eq_zero_of_sq_dvd {p : ℂ[X]} {r : ℂ} (h : (X - C r) ^ 2 ∣ p) :
    p.derivative.eval r = 0 := by
  obtain ⟨q, rfl⟩ := h
  simp [derivative_mul, derivative_pow]

/-- **Eisenstein for binomials** `B − A·Y^a` over `ℂ[X]` -/
theorem binom_irreducible (A B : ℂ[X]) (a : ℕ) (ha : 0 < a) (hcop : IsCoprime A B) (r : ℂ)
    (hBr : B.eval r = 0) (hB2 : ¬ (X - C r) ^ 2 ∣ B) (hAr : A.eval r ≠ 0) :
    Irreducible (C B - C A * X ^ a : ℂ[X][X]) ∧ ¬ (X ∣ (C B - C A * X ^ a : ℂ[X][X])) ∧
      ¬ (C X ∣ (C B - C A * X ^ a : ℂ[X][X])) := by
  have hA0 : A ≠ 0 := by rintro rfl; simp at hAr
  have hB0 : B ≠ 0 := by rintro rfl; exact hB2 (dvd_zero _)
  set f : ℂ[X][X] := C B - C A * X ^ a
  have hf : f = C B + C (-A) * X ^ a := by simp only [f, map_neg]; ring
  have hdeg1 : (C (-A) * X ^ a : ℂ[X][X]).degree = a := degree_C_mul_X_pow a (neg_ne_zero.2 hA0)
  have hdegB : (C B : ℂ[X][X]).degree < (C (-A) * X ^ a : ℂ[X][X]).degree := by
    rw [hdeg1]; exact lt_of_le_of_lt degree_C_le (by exact_mod_cast ha)
  have hdeg : f.degree = a := by rw [hf, degree_add_eq_right_of_degree_lt hdegB, hdeg1]
  have hlead : f.leadingCoeff = -A := by
    rw [hf, leadingCoeff_add_of_degree_lt hdegB, leadingCoeff_C_mul_X_pow]
  have hcoeff : ∀ k : ℕ, f.coeff k = (if k = 0 then B else 0) + (if k = a then -A else 0) := by
    intro k; rw [hf, Polynomial.coeff_add, coeff_C, coeff_C_mul_X_pow]
  have hc0 : f.coeff 0 = B := by rw [hcoeff]; simp [ha.ne]
  have hca : f.coeff a = -A := by rw [hcoeff]; simp [ha.ne']
  set P : Ideal ℂ[X] := Ideal.span {X - C r}
  have hP : P.IsPrime := (Ideal.span_singleton_prime (X_sub_C_ne_zero r)).2 (prime_X_sub_C r)
  have hprim : f.IsPrimitive := by
    rw [isPrimitive_iff_isUnit_of_C_dvd]
    intro c hc
    rw [C_dvd_iff_dvd_coeff] at hc
    have h1 := hc 0; have h2 := hc a
    rw [hc0] at h1; rw [hca, dvd_neg] at h2
    exact hcop.isUnit_of_dvd' h2 h1
  refine ⟨irreducible_of_eisenstein_criterion hP ?_ ?_ (by rw [hdeg]; exact_mod_cast ha) ?_ hprim, ?_, ?_⟩
  · rw [hlead, Ideal.mem_span_singleton, dvd_iff_isRoot, IsRoot, eval_neg, neg_eq_zero]; exact hAr
  · intro k hk
    rw [hdeg] at hk
    have hk' : k < a := by exact_mod_cast hk
    rw [hcoeff, if_neg hk'.ne, add_zero]
    split_ifs
    · rw [Ideal.mem_span_singleton, dvd_iff_isRoot]; exact hBr
    · exact P.zero_mem
  · rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hB2
  · rw [X_dvd_iff, hc0]; exact hB0
  · intro h
    rw [C_dvd_iff_dvd_coeff] at h
    have h1 := h 0; have h2 := h a
    rw [hc0] at h1; rw [hca, dvd_neg] at h2
    exact not_isUnit_X (hcop.isUnit_of_dvd' h2 h1)

/-- the two coefficient polynomials of the parallelogram binomial -/
noncomputable def polyA (c₁ c₃ : ℂ) (t ℓ : ℕ) : ℂ[X] := X ^ t * (C c₁ + C c₃ * X ^ ℓ)
noncomputable def polyB (n c₂ : ℂ) (s ℓ : ℕ) : ℂ[X] := X ^ s * (C n - C c₂ * X ^ ℓ)

/-- **the parallelogram binomial is irreducible** (in `ℂ[X][X]`, and not divisible by either variable) -/
theorem parallelogram_poly (n c₁ c₂ c₃ : ℕ) (hn : 1 ≤ n) (h1 : 0 < c₁) (h2 : 0 < c₂) (h3 : 0 < c₃)
    (s t ℓ a : ℕ) (hst : s = 0 ∨ t = 0) (hℓ : 0 < ℓ) (ha : 0 < a) :
    let f : ℂ[X][X] := C (polyB n c₂ s ℓ) - C (polyA c₁ c₃ t ℓ) * X ^ a
    Irreducible f ∧ ¬ (X ∣ f) ∧ ¬ (C X ∣ f) := by
  intro f
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h1' : (c₁ : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (c₂ : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hsum : ((c₁ * c₂ + c₃ * n : ℕ) : ℂ) ≠ 0 := by
    exact_mod_cast (show c₁ * c₂ + c₃ * n ≠ 0 by positivity)
  have evA : ∀ z : ℂ, (polyA c₁ c₃ t ℓ).eval z = z ^ t * (c₁ + c₃ * z ^ ℓ) := by
    intro z; simp [polyA]
  have evB : ∀ z : ℂ, (polyB n c₂ s ℓ).eval z = z ^ s * (n - c₂ * z ^ ℓ) := by
    intro z; simp [polyB]
  -- coprime
  have hcop : IsCoprime (polyA c₁ c₃ t ℓ) (polyB n c₂ s ℓ) := by
    rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
    intro z
    simp only [coe_aeval_eq_eval, evA, evB]
    by_contra hc
    push Not at hc
    obtain ⟨hA, hB⟩ := hc
    by_cases hz : z = 0
    · subst hz
      rcases hst with rfl | rfl
      · simp [zero_pow hℓ.ne'] at hB; omega
      · simp [zero_pow hℓ.ne'] at hA; omega
    · have hA' : (c₁ : ℂ) + c₃ * z ^ ℓ = 0 := by
        rcases mul_eq_zero.1 hA with h | h
        · exact absurd (pow_eq_zero_iff'.1 h).1 hz
        · exact h
      have hB' : (n : ℂ) - c₂ * z ^ ℓ = 0 := by
        rcases mul_eq_zero.1 hB with h | h
        · exact absurd (pow_eq_zero_iff'.1 h).1 hz
        · exact h
      apply hsum
      push_cast
      linear_combination (c₂ : ℂ) * hA' + (c₃ : ℂ) * hB'
  -- the root
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((n : ℂ) / c₂) hℓ
  have hr0 : r ≠ 0 := by
    rintro rfl; rw [zero_pow hℓ.ne'] at hr; exact (div_ne_zero hn' h2') hr.symm
  have hc2r : (c₂ : ℂ) * r ^ ℓ = n := by rw [hr]; field_simp
  have hBr : (polyB n c₂ s ℓ).eval r = 0 := by rw [evB, hc2r, sub_self, mul_zero]
  have hAr : (polyA c₁ c₃ t ℓ).eval r ≠ 0 := by
    rw [evA]
    refine mul_ne_zero (pow_ne_zero _ hr0) ?_
    intro h
    apply hsum
    push_cast
    linear_combination (c₂ : ℂ) * h - (c₃ : ℂ) * hc2r
  have hB2 : ¬ (X - C r) ^ 2 ∣ polyB n c₂ s ℓ := by
    intro h
    have hd := derivative_eval_eq_zero_of_sq_dvd h
    have hB1 : (C (n : ℂ) - C (c₂ : ℂ) * X ^ ℓ).eval r = 0 := by simp [hc2r]
    rw [polyB, derivative_mul, eval_add, eval_mul, eval_mul, hB1, mul_zero, zero_add, eval_pow, eval_X,
      derivative_sub, derivative_C, zero_sub, derivative_C_mul_X_pow, eval_neg, eval_mul, eval_C,
      eval_pow, eval_X] at hd
    have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have : r ^ s * -((c₂ : ℂ) * ℓ * r ^ (ℓ - 1)) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hr0) (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero h2' hℓ') (pow_ne_zero _ hr0)))
    exact this hd
  exact binom_irreducible _ _ a ha hcop r hBr hB2 hAr

lemma single_mul_vec (i j k l : ℤ) (c d : ℂ) :
    (single (vec i j) c * single (vec k l) d : Laurent 2) = single (vec (i + k) (j + l)) (c * d) := by
  rw [single_mul_single, vec_add]

/-- the parallelogram binomial in the Laurent ring -/
lemma ι_parallelogram (n c₁ c₂ c₃ : ℂ) (s t ℓ a : ℕ) :
    ι (C (polyB n c₂ s ℓ) - C (polyA c₁ c₃ t ℓ) * X ^ a) =
      single (vec 0 s) n - single (vec a t) c₁ - single (vec 0 (s + ℓ)) c₂ -
        single (vec a (t + ℓ)) c₃ := by
  have e1 : (C (polyB n c₂ s ℓ) - C (polyA c₁ c₃ t ℓ) * X ^ a : ℂ[X][X]) =
      C (C n * X ^ s) * X ^ 0 - C (C c₁ * X ^ t) * X ^ a - C (C c₂ * X ^ (s + ℓ)) * X ^ 0 -
        C (C c₃ * X ^ (t + ℓ)) * X ^ a := by
    simp only [polyA, polyB, pow_zero, mul_one, pow_add, map_mul, map_add, map_sub]; ring
  rw [e1, map_sub, map_sub, map_sub, ι_monomial, ι_monomial, ι_monomial, ι_monomial]
  push_cast; rfl

/-- **Proposition `prop:barriers-parallelogram`.** -/
theorem parallelogramProp : ParallelogramProp := by
  intro m₁ m₂ hdet a₁ a₂ a₃ n hn
  obtain ⟨L, a, ℓ, b, ha, hℓ, hL2, hL1, -⟩ := exists_adapted m₁ m₂ hdet
  set e := AddMonoidAlgebra.domCongr ℂ ℂ L
  rw [← MulEquiv.irreducible_iff e]
  have hL12 : L (m₁ + m₂) = vec a (b + ℓ) := by rw [map_add, hL1, hL2, vec_add]; simp
  have he : e (single 0 (n : ℂ) - single m₁ ((2 : ℂ) ^ a₁) - single m₂ ((2 : ℂ) ^ a₂) -
      single (m₁ + m₂) ((2 : ℂ) ^ a₃)) = single 0 (n : ℂ) - single (vec a b) ((2 : ℂ) ^ a₁) -
        single (vec 0 ℓ) ((2 : ℂ) ^ a₂) - single (vec a (b + ℓ)) ((2 : ℂ) ^ a₃) := by
    simp only [e, map_sub, AddMonoidAlgebra.domCongr_single, hL1, hL2, hL12, map_zero]
  rw [he]
  set s : ℕ := (-b).toNat
  set t : ℕ := (b + s).toNat
  have hs : (s : ℤ) = max (-b) 0 := by simp only [s]; omega
  have ht : (t : ℤ) = b + s := by simp only [t]; omega
  have hst : s = 0 ∨ t = 0 := by omega
  have hu : IsUnit (single (vec 0 s) (1 : ℂ) : Laurent 2) := isUnit_single _ _ one_ne_zero
  rw [← irreducible_isUnit_mul hu]
  have key : (single (vec 0 s) (1 : ℂ) : Laurent 2) * (single 0 (n : ℂ) - single (vec a b) ((2 : ℂ) ^ a₁) -
        single (vec 0 ℓ) ((2 : ℂ) ^ a₂) - single (vec a (b + ℓ)) ((2 : ℂ) ^ a₃)) =
      ι (C (polyB ((n : ℕ) : ℂ) (((2 ^ a₂ : ℕ)) : ℂ) s ℓ) -
        C (polyA (((2 ^ a₁ : ℕ)) : ℂ) (((2 ^ a₃ : ℕ)) : ℂ) t ℓ) * X ^ a) := by
    rw [ι_parallelogram, mul_sub, mul_sub, mul_sub, ← vec_zero, single_mul_vec, single_mul_vec,
      single_mul_vec, single_mul_vec]
    have v1 : vec (0 + 0) ((s : ℤ) + 0) = vec 0 (s : ℕ) := by rw [vec_inj]; constructor <;> simp
    have v2 : vec (0 + (a : ℤ)) ((s : ℤ) + b) = vec (a : ℕ) (t : ℕ) := by rw [vec_inj]; constructor <;> omega
    have v3 : vec (0 + 0) ((s : ℤ) + ℓ) = vec 0 ((s + ℓ : ℕ) : ℤ) := by rw [vec_inj]; constructor <;> push_cast <;> ring
    have v4 : vec (0 + (a : ℤ)) ((s : ℤ) + (b + ℓ)) = vec (a : ℕ) ((t + ℓ : ℕ) : ℤ) := by
      rw [vec_inj]; constructor <;> push_cast <;> omega
    rw [v1, v2, v3, v4]
    push_cast
    simp only [one_mul]
  rw [key]
  obtain ⟨h1, h2, h3⟩ := parallelogram_poly n (2 ^ a₁) (2 ^ a₂) (2 ^ a₃) hn (by positivity) (by positivity)
    (by positivity) s t ℓ a hst hℓ ha
  exact irreducible_ι h1 h2 h3

end E7.Parallelogram
