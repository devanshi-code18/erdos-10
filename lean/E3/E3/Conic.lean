import Mathlib

/-!
# Proposition `prop:barriers-conic` (conic families), both directions

For the rank-two family `a = (2u+α, u+v+β, 2v+γ)` of exponent triples,
`P = n − 2^α X² − 2^β XY − 2^γ Y²` (`X = 2^u`, `Y = 2^v`), as a polynomial in `X, Y`:
* over `ℂ` (`n ≠ 0`): `P` is reducible iff `α + γ = 2β − 2` (`conic_reducible_iff_C`), and then
  `P = n − 2^α (X + 2^{β−1−α} Y)²` (`conicPoly_eq_sq`);
* over `ℚ`, for odd `n`: `P` is reducible iff moreover `α` is even and `n` is a perfect square
  (`conic_reducible_iff_Q`).

"Reducible" is `¬ Irreducible` in `K[X, Y] = MvPolynomial (Fin 2) K`. The "only if" direction: a
factorization into nonunits has two factors of total degree one, `A = a₀ + a₁X + a₂Y`,
`B = b₀ + b₁X + b₂Y`; evaluating at six points gives `a₀b₀ = n`, `a₀b₁ + a₁b₀ = 0`,
`a₀b₂ + a₂b₀ = 0`, `a₁b₁ = −2^α`, `a₂b₂ = −2^γ`, `a₁b₂ + a₂b₁ = −2^β`, so `a₁b₂ = a₂b₁` and
`2^{2β} = 4·2^{α+γ}` (the singular-matrix criterion), and `n = 2^α (a₀/a₁)²`.
-/

namespace E3.Conic

open MvPolynomial

variable {K : Type*} [Field K]

/-- `P = n − 2^α X² − 2^β XY − 2^γ Y²` in `K[X, Y]` (`X = X 0`, `Y = X 1`). -/
noncomputable def conicPoly (n : K) (α β γ : ℤ) : MvPolynomial (Fin 2) K :=
  C n - C ((2 : K) ^ α) * X 0 ^ 2 - C ((2 : K) ^ β) * X 0 * X 1 - C ((2 : K) ^ γ) * X 1 ^ 2

lemma eval_conicPoly (n : K) (α β γ : ℤ) (v : Fin 2 → K) :
    eval v (conicPoly n α β γ) = n - 2 ^ α * v 0 ^ 2 - 2 ^ β * v 0 * v 1 - 2 ^ γ * v 1 ^ 2 := by
  simp [conicPoly]

/-- `a₀ + a₁ X + a₂ Y`. -/
noncomputable def lin (a0 a1 a2 : K) : MvPolynomial (Fin 2) K := C a0 + C a1 * X 0 + C a2 * X 1

lemma eval_lin (a0 a1 a2 : K) (v : Fin 2 → K) : eval v (lin a0 a1 a2) = a0 + a1 * v 0 + a2 * v 1 := by
  simp [lin]

/-- A polynomial taking two different values is not a unit. -/
lemma not_isUnit_of_eval {p : MvPolynomial (Fin 2) K} (v w : Fin 2 → K) (h : eval v p ≠ eval w p) :
    ¬ IsUnit p := by
  rw [isUnit_iff_eq_C_of_isReduced]
  rintro ⟨r, -, rfl⟩
  simp at h

lemma sum_support_fin2 (m : Fin 2 →₀ ℕ) : ∑ i ∈ m.support, m i = m 0 + m 1 := by
  rw [show (∑ i ∈ m.support, m i) = m.sum (fun _ e => e) from rfl,
    Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]

lemma two_le_of_ne (m : Fin 2 →₀ ℕ) (h0 : m ≠ 0) (h1 : m ≠ Finsupp.single 0 1)
    (h2 : m ≠ Finsupp.single 1 1) : 2 ≤ m 0 + m 1 := by
  by_contra hlt
  push_neg at hlt
  have : (m 0 = 0 ∧ m 1 = 0) ∨ (m 0 = 1 ∧ m 1 = 0) ∨ (m 0 = 0 ∧ m 1 = 1) := by omega
  rcases this with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact h0 (Finsupp.ext fun i => by fin_cases i <;> simp [a, b])
  · exact h1 (Finsupp.ext fun i => by fin_cases i <;> simp [a, b, Finsupp.single_apply])
  · exact h2 (Finsupp.ext fun i => by fin_cases i <;> simp [a, b, Finsupp.single_apply])

/-- A polynomial of total degree at most one in two variables is linear. -/
lemma eq_lin_of_totalDegree_le_one (p : MvPolynomial (Fin 2) K) (hp : p.totalDegree ≤ 1) :
    p = lin (p.coeff 0) (p.coeff (Finsupp.single 0 1)) (p.coeff (Finsupp.single 1 1)) := by
  ext m
  simp only [lin, MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C,
    MvPolynomial.coeff_X']
  by_cases h0 : m = 0
  · subst h0
    simp [Finsupp.single_ne_zero]
  by_cases h1 : m = Finsupp.single 0 1
  · subst h1
    simp [Finsupp.single_left_inj]
    exact fun h => absurd h.symm h0
  by_cases h2 : m = Finsupp.single 1 1
  · subst h2
    simp [Finsupp.single_left_inj]
    exact fun h => absurd h.symm h0
  rw [if_neg (Ne.symm h0), if_neg (Ne.symm h1), if_neg (Ne.symm h2)]
  simp only [mul_zero, add_zero]
  apply coeff_eq_zero_of_totalDegree_lt
  rw [sum_support_fin2]
  have := two_le_of_ne m h0 h1 h2
  omega

/-- The coefficient relations forced by a factorization into two linear polynomials. -/
lemma lin_relations [CharZero K] (n : K) (α β γ : ℤ) (a0 a1 a2 b0 b1 b2 : K)
    (h : ∀ v : Fin 2 → K, eval v (conicPoly n α β γ) = eval v (lin a0 a1 a2) * eval v (lin b0 b1 b2)) :
    a0 * b0 = n ∧ a0 * b1 + a1 * b0 = 0 ∧ a0 * b2 + a2 * b0 = 0 ∧ a1 * b1 = -2 ^ α ∧
      a2 * b2 = -2 ^ γ ∧ a1 * b2 + a2 * b1 = -2 ^ β := by
  have e0 : n = a0 * b0 := by
    have := h ![0, 0]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have e1 : n - 2 ^ α = (a0 + a1) * (b0 + b1) := by
    have := h ![1, 0]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have e2 : n - 2 ^ α = (a0 - a1) * (b0 - b1) := by
    have := h ![-1, 0]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have e3 : n - 2 ^ γ = (a0 + a2) * (b0 + b2) := by
    have := h ![0, 1]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have e4 : n - 2 ^ γ = (a0 - a2) * (b0 - b2) := by
    have := h ![0, -1]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have e5 : n - 2 ^ α - 2 ^ β - 2 ^ γ = (a0 + a1 + a2) * (b0 + b1 + b2) := by
    have := h ![1, 1]; simp only [eval_conicPoly, eval_lin] at this; simp at this; linear_combination this
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  refine ⟨by linear_combination -e0, ?_, ?_, ?_, ?_, ?_⟩
  · have : (2 : K) * (a0 * b1 + a1 * b0) = 0 := by linear_combination e2 - e1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  · have : (2 : K) * (a0 * b2 + a2 * b0) = 0 := by linear_combination e4 - e3
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · exact h
  · have : (2 : K) * (a1 * b1 + 2 ^ α) = 0 := by linear_combination -e1 - e2 + 2 * e0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · linear_combination h
  · have : (2 : K) * (a2 * b2 + 2 ^ γ) = 0 := by linear_combination -e3 - e4 + 2 * e0
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2
    · linear_combination h
  · linear_combination -e5 + e1 + e3 - e0

/-- **"Only if" core.** A factorization of `P` into nonunits forces `2^{2β} = 4·2^{α+γ}` and
`n = 2^α q²` for some `q`. -/
theorem relations_of_reducible [CharZero K] (n : K) (hn : n ≠ 0) (α β γ : ℤ)
    (hred : ¬ Irreducible (conicPoly n α β γ)) :
    (2 : K) ^ β * 2 ^ β = 4 * (2 ^ α * 2 ^ γ) ∧ ∃ q : K, n = 2 ^ α * q ^ 2 := by
  set P := conicPoly n α β γ with hP
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have hnu : ¬ IsUnit P := by
    apply not_isUnit_of_eval ![0, 0] ![1, 0]
    rw [hP, eval_conicPoly, eval_conicPoly]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : (2 : K) ^ α ≠ 0 := zpow_ne_zero _ h2
    intro h; apply this; linear_combination h
  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (eval ![0, 0]) h
    rw [hP, eval_conicPoly] at this
    simp at this
    exact hn this
  obtain ⟨A, B, hAB, hA, hB⟩ : ∃ A B, P = A * B ∧ ¬ IsUnit A ∧ ¬ IsUnit B := by
    by_contra hcon
    push_neg at hcon
    exact hred (irreducible_iff.2 ⟨hnu, fun a b hab => by
      by_contra h; push_neg at h; exact h.2 (hcon a b hab h.1)⟩)
  have hA0 : A ≠ 0 := fun h => hP0 (by rw [hAB, h, zero_mul])
  have hB0 : B ≠ 0 := fun h => hP0 (by rw [hAB, h, mul_zero])
  have hdeg : P.totalDegree ≤ 2 := by
    rw [hP, conicPoly]
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le
      ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)) ?_)
    · rw [totalDegree_C]; omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X_pow]
    · refine (totalDegree_mul _ _).trans ?_
      have h' := totalDegree_mul (C ((2 : K) ^ β) : MvPolynomial (Fin 2) K) (X 0)
      rw [totalDegree_C, totalDegree_X] at h'
      rw [totalDegree_X]
      omega
    · refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_C, totalDegree_X_pow]
  have hsum := totalDegree_mul_of_isDomain hA0 hB0
  rw [← hAB] at hsum
  have hpos : ∀ Q : MvPolynomial (Fin 2) K, Q ≠ 0 → ¬ IsUnit Q → 1 ≤ Q.totalDegree := by
    intro Q hQ hQu
    by_contra h0
    push_neg at h0
    have h00 : Q.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at h00
    apply hQu
    rw [isUnit_iff_eq_C_of_isReduced]
    refine ⟨Q.coeff 0, isUnit_iff_ne_zero.2 (fun hc => hQ (by rw [h00, hc, C_0])), h00⟩
  have hA1 := hpos A hA0 hA
  have hB1 := hpos B hB0 hB
  have hAl := eq_lin_of_totalDegree_le_one A (by omega)
  have hBl := eq_lin_of_totalDegree_le_one B (by omega)
  set a0 := A.coeff 0
  set a1 := A.coeff (Finsupp.single 0 1)
  set a2 := A.coeff (Finsupp.single 1 1)
  set b0 := B.coeff 0
  set b1 := B.coeff (Finsupp.single 0 1)
  set b2 := B.coeff (Finsupp.single 1 1)
  have hev : ∀ v : Fin 2 → K, eval v (conicPoly n α β γ) = eval v (lin a0 a1 a2) * eval v (lin b0 b1 b2) := by
    intro v
    rw [← hP, hAB, eval_mul, ← hAl, ← hBl]
  obtain ⟨r0, r1, r2, rα, rγ, rβ⟩ := lin_relations n α β γ a0 a1 a2 b0 b1 b2 hev
  have ha0 : a0 ≠ 0 := by
    intro h; rw [h, zero_mul] at r0; exact hn r0.symm
  have ha1 : a1 ≠ 0 := by
    intro h; rw [h, zero_mul] at rα
    exact zpow_ne_zero α h2 (by linear_combination rα)
  have hs : a1 * b2 - a2 * b1 = 0 := by
    have : a0 * (a1 * b2 - a2 * b1) = 0 := by linear_combination a1 * r2 - a2 * r1
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h ha0
    · exact h
  refine ⟨?_, ⟨a0 / a1, ?_⟩⟩
  · have e1 : (2 : K) ^ β * 2 ^ β = (a1 * b2 + a2 * b1) ^ 2 := by rw [rβ]; ring
    have e2 : (a1 * b2 + a2 * b1) ^ 2 = (a1 * b2 - a2 * b1) ^ 2 + 4 * ((a1 * b1) * (a2 * b2)) := by ring
    rw [e1, e2, hs, rα, rγ]
    ring
  · field_simp
    linear_combination (-a1 ^ 2) * r0 + (a0 * a1) * r1 - a0 ^ 2 * rα

/-- `(2 : K)^a = (2 : K)^b → a = b` in a field of characteristic zero. -/
lemma two_zpow_inj [CharZero K] {a b : ℤ} (h : (2 : K) ^ a = (2 : K) ^ b) : a = b := by
  have h' : (((2 : ℚ) ^ a : ℚ) : K) = (((2 : ℚ) ^ b : ℚ) : K) := by
    push_cast; exact h
  exact zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num) (Rat.cast_injective h')

lemma exp_eq_of_relations [CharZero K] (α β γ : ℤ) (h : (2 : K) ^ β * 2 ^ β = 4 * (2 ^ α * 2 ^ γ)) :
    α + γ = 2 * β - 2 := by
  have h2 : (2 : K) ≠ 0 := two_ne_zero
  have e : (2 : K) ^ (2 * β) = (2 : K) ^ (α + γ + 2) := by
    rw [zpow_add₀ h2, zpow_add₀ h2, two_mul, zpow_add₀ h2, h]
    norm_num
    ring
  have := two_zpow_inj e
  omega

/-- The identity `P = n − 2^α (X + 2^{β−1−α} Y)²` when `α + γ = 2β − 2`. -/
lemma coeff_identities (α β γ : ℤ) (h : α + γ = 2 * β - 2) (h2 : (2 : K) ≠ 0) :
    (2 : K) ^ α * (2 * (2 : K) ^ (β - 1 - α)) = (2 : K) ^ β ∧
      (2 : K) ^ α * ((2 : K) ^ (β - 1 - α)) ^ 2 = (2 : K) ^ γ := by
  constructor
  · rw [show (2 : K) * (2 : K) ^ (β - 1 - α) = (2 : K) ^ (1 + (β - 1 - α)) by
      rw [zpow_add₀ h2, zpow_one], ← zpow_add₀ h2]; congr 1; ring
  · rw [← zpow_natCast, ← zpow_mul, ← zpow_add₀ h2]; congr 1; push_cast; omega

theorem conicPoly_eq_sq [Infinite K] (n : K) (α β γ : ℤ) (h : α + γ = 2 * β - 2) (h2 : (2 : K) ≠ 0) :
    conicPoly n α β γ = C n - C ((2 : K) ^ α) * (X 0 + C ((2 : K) ^ (β - 1 - α)) * X 1) ^ 2 := by
  obtain ⟨e1, e2⟩ := coeff_identities α β γ h h2
  apply MvPolynomial.funext
  intro v
  rw [eval_conicPoly]
  simp only [map_sub, map_mul, map_pow, map_add, eval_C, eval_X]
  linear_combination (v 0 * v 1) * e1 + v 1 ^ 2 * e2

/-- The factorization `P = (c − dL)(c + dL)` with nonunit factors, when `c² = n`, `d² = 2^α`. -/
theorem reducible_of [Infinite K] (n : K) (α β γ : ℤ) (h : α + γ = 2 * β - 2) (h2 : (2 : K) ≠ 0)
    (c d : K) (hc : c ^ 2 = n) (hd : d ^ 2 = 2 ^ α) : ¬ Irreducible (conicPoly n α β γ) := by
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0] at hd; exact zpow_ne_zero α h2 (by rw [← hd]; ring)
  set L : MvPolynomial (Fin 2) K := X 0 + C ((2 : K) ^ (β - 1 - α)) * X 1 with hL
  have hfac : conicPoly n α β γ = (C c - C d * L) * (C c + C d * L) := by
    rw [conicPoly_eq_sq n α β γ h h2, ← hc, ← hd]
    simp only [map_pow]
    ring
  rw [irreducible_iff]
  push_neg
  intro _
  refine ⟨C c - C d * L, C c + C d * L, hfac, ?_, ?_⟩
  · apply not_isUnit_of_eval ![0, 0] ![1, 0]
    simp only [hL, map_sub, map_add, map_mul, eval_C, eval_X]
    simp
    exact fun h => hd0 (by linear_combination h)
  · apply not_isUnit_of_eval ![0, 0] ![1, 0]
    simp only [hL, map_sub, map_add, map_mul, eval_C, eval_X]
    simp
    exact fun h => hd0 (by linear_combination h)

/-- **Prop `prop:barriers-conic`, over `ℂ`.** For `n ≠ 0`, `P` is reducible iff `α + γ = 2β − 2`. -/
theorem conic_reducible_iff_C (n : ℂ) (hn : n ≠ 0) (α β γ : ℤ) :
    ¬ Irreducible (conicPoly n α β γ) ↔ α + γ = 2 * β - 2 := by
  constructor
  · intro hred
    exact exp_eq_of_relations α β γ (relations_of_reducible n hn α β γ hred).1
  · intro h
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq n (by norm_num : 0 < 2)
    obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((2 : ℂ) ^ α) (by norm_num : 0 < 2)
    exact reducible_of n α β γ h two_ne_zero c d hc hd

/-- **Prop `prop:barriers-conic`, over `ℚ`.** For odd `n`, `P` is reducible iff `α + γ = 2β − 2`,
`α` is even and `n` is a perfect square. -/
theorem conic_reducible_iff_Q (n : ℕ) (hn : Odd n) (α β γ : ℤ) :
    ¬ Irreducible (conicPoly (n : ℚ) α β γ) ↔ α + γ = 2 * β - 2 ∧ Even α ∧ IsSquare n := by
  have hn0 : (n : ℚ) ≠ 0 := by
    have := hn.pos; positivity
  constructor
  · intro hred
    obtain ⟨hrel, q, hq⟩ := relations_of_reducible (n : ℚ) hn0 α β γ hred
    have hexp := exp_eq_of_relations α β γ hrel
    have hq0 : q ≠ 0 := by
      intro h0; rw [h0] at hq; simp at hq; exact hn0 (by exact_mod_cast hq)
    have hv : padicValRat 2 (n : ℚ) = α + 2 * padicValRat 2 q := by
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have h22 : padicValRat 2 (2 : ℚ) = 1 := by
        simpa using padicValRat.self (p := 2) (by norm_num)
      rw [hq, padicValRat.mul (zpow_ne_zero _ two_ne_zero) (pow_ne_zero _ hq0),
        padicValRat.zpow, h22, padicValRat.pow]
      push_cast; ring
    have hv0 : padicValRat 2 (n : ℚ) = 0 := by
      rw [padicValRat.of_nat]
      have : ¬ 2 ∣ n := by
        rintro ⟨k, hk⟩; obtain ⟨j, hj⟩ := hn; omega
      simp [padicValNat.eq_zero_of_not_dvd this]
    have hαe : Even α := ⟨-padicValRat 2 q, by linarith⟩
    refine ⟨hexp, hαe, ?_⟩
    obtain ⟨k, hk⟩ := hαe
    rw [← Rat.isSquare_natCast_iff]
    refine ⟨(2 : ℚ) ^ k * q, ?_⟩
    rw [hq, hk, zpow_add₀ two_ne_zero]
    ring
  · rintro ⟨h, ⟨k, hk⟩, ⟨m, hm⟩⟩
    refine reducible_of (n : ℚ) α β γ h two_ne_zero (m : ℚ) ((2 : ℚ) ^ k) ?_ ?_
    · rw [hm]; push_cast; ring
    · rw [hk, zpow_add₀ two_ne_zero]; ring

end E3.Conic
