import E7.Parallelogram

/-!
# Proposition `prop:barriers-trapezoid` (trapezoid families)

For a convex lattice quadrilateral `q₀q₁q₂q₃` with `q₀q₁ ∥ q₃q₂` and nonzero coefficients `c_i`, the Laurent
polynomial `Σ c_i X^{q_i}` is irreducible iff the edge binomials `A(T) = c₀ + c₁T^{ℓ(q₁−q₀)}` and
`B(T) = c₃ + c₂T^{ℓ(q₂−q₃)}` have no common root (`trap_core`). For the family `n − Σ 2^{a_i}Y^{m_i}` a common root
forces `n` to be a power of `2` (`trapezoidProp`).

Route. In coordinates adapted to the parallel direction (`trap_geom`) and after a monomial unit,
`P = Z₂^s A(Z₂) + Z₂^t B(Z₂)·Z₁^h` with `h > 0`. If `A`, `B` have no common root this binomial in `Z₁` is Eisenstein at a
(simple) root of `A`; if they share a root `ζ`, then `Z₂ − ζ` is a proper factor, and both factors are non-units because
each vanishes at a point of the torus (`Laurent2.not_isUnit_of_ev`).
-/

open Polynomial AddMonoidAlgebra

namespace E7.Trapezoid

open E7.BarrierProps E7.Laurent2 E7.Parallelogram

lemma cross_neg_left (u v : Fin 2 → ℤ) : cross (-u) v = -cross u v := by simp [cross]; ring
lemma cross_vec (a b c d : ℤ) : cross (vec a b) (vec c d) = a * d - b * c := rfl

/-- **Adapted coordinates for a trapezoid.** -/
theorem trap_geom (q : Fin 4 → (Fin 2 → ℤ)) (hq : IsTrapezoid q) :
    ∃ (L : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (h : ℕ) (k : ℤ), 0 < h ∧ 0 < latLen (q 1 - q 0) ∧
      0 < latLen (q 2 - q 3) ∧ L (q 1 - q 0) = vec 0 (latLen (q 1 - q 0)) ∧
      L (q 2 - q 3) = vec 0 (latLen (q 2 - q 3)) ∧ L (q 3 - q 0) = vec h k := by
  obtain ⟨hconv, hpar, -⟩ := hq
  simp only at hconv
  set s01 := cross (q 1 - q 0) (q 2 - q 1)
  set s12 := cross (q 2 - q 1) (q 3 - q 2)
  set s30 := cross (q 0 - q 3) (q 1 - q 0)
  have hsign : 0 < s01 * s12 ∧ s30 ≠ 0 := by
    rcases hconv with h | h
    · have h0 := h 0; have h1 := h 1; have h3 := h 3
      simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at h0 h1 h3
      exact ⟨mul_pos h0 h1, h3.ne'⟩
    · have h0 := h 0; have h1 := h 1; have h3 := h 3
      simp only [show (0 : Fin 4) + 1 = 1 from rfl, show (1 : Fin 4) + 1 = 2 from rfl,
        show (2 : Fin 4) + 1 = 3 from rfl, show (3 : Fin 4) + 1 = 0 from rfl] at h0 h1 h3
      exact ⟨mul_pos_of_neg_of_neg h0 h1, h3.ne⟩
  have hdet : cross (q 3 - q 0) (q 1 - q 0) ≠ 0 := by
    have : q 3 - q 0 = -(q 0 - q 3) := by abel
    rw [this, cross_neg_left]; exact neg_ne_zero.2 hsign.2
  obtain ⟨L, h, ℓ, k, hh, hℓ, hL1, hL3, ε, hε, hcr⟩ := exists_adapted (q 3 - q 0) (q 1 - q 0) hdet
  have hlat1 : latLen (q 1 - q 0) = ℓ := by rw [← latLen_map L, hL1, latLen_vec0]
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℤ, L (q 2 - q 3) = vec x y := ⟨_, _, vec_ext _⟩
  have hx : x = 0 := by
    have := hcr (q 1 - q 0) (q 2 - q 3)
    rw [hL1, hxy, hpar, mul_zero, cross_vec] at this
    have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ.ne'
    have : (ℓ : ℤ) * x = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hℓ'
  subst hx
  have h21 : L (q 2 - q 1) = vec h (y + k - ℓ) := by
    have : q 2 - q 1 = (q 2 - q 3) + (q 3 - q 0) - (q 1 - q 0) := by abel
    rw [this, map_sub, map_add, hxy, hL3, hL1, vec_add]
    funext t; fin_cases t <;> simp [vec]
  have h32 : L (q 3 - q 2) = vec 0 (-y) := by
    have : q 3 - q 2 = -(q 2 - q 3) := by abel
    rw [this, map_neg, hxy]; funext t; fin_cases t <;> simp [vec]
  have e01 : ε * s01 = -(ℓ * h) := by
    rw [← hcr, hL1, h21, cross_vec]; ring
  have e12 : ε * s12 = -(h * y) := by
    rw [← hcr, h21, h32, cross_vec]; ring
  have hy : 0 < y := by
    have hε2 : ε * ε = 1 := by rw [← sq]; exact hε
    have : (ε * s01) * (ε * s12) = s01 * s12 := by
      calc (ε * s01) * (ε * s12) = (ε * ε) * (s01 * s12) := by ring
        _ = s01 * s12 := by rw [hε2, one_mul]
    rw [e01, e12] at this
    have hpos : 0 < (ℓ : ℤ) * h * h * y := by nlinarith [hsign.1]
    have hℓh : 0 < (ℓ : ℤ) * h * h := by positivity
    exact pos_of_mul_pos_right hpos hℓh.le
  have hlat2 : latLen (q 2 - q 3) = y.toNat := by
    rw [← latLen_map L, hxy]
    have : vec 0 y = vec 0 (y.toNat : ℕ) := by rw [Int.toNat_of_nonneg hy.le]
    rw [this, latLen_vec0]
  refine ⟨L, h, k, hh, by omega, by omega, ?_, ?_, hL3⟩
  · rw [hL1, hlat1]
  · rw [hxy, hlat2, Int.toNat_of_nonneg hy.le]

/-- the shifted edge binomial `X^s (c + c'X^ℓ)` -/
noncomputable def edge (c c' : ℂ) (ℓ s : ℕ) : ℂ[X] := X ^ s * (C c + C c' * X ^ ℓ)

lemma eval_edge (c c' : ℂ) (ℓ s : ℕ) (z : ℂ) : (edge c c' ℓ s).eval z = z ^ s * (c + c' * z ^ ℓ) := by
  simp [edge]

lemma edge_ne_zero (c c' : ℂ) (ℓ s : ℕ) (hℓ : 0 < ℓ) (hc : c ≠ 0) : edge c c' ℓ s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ X_ne_zero) fun h => hc ?_
  have := congrArg (fun p => p.coeff 0) h
  simpa [coeff_C, coeff_C_mul_X_pow, hℓ.ne] using this

/-- an edge binomial has simple roots -/
lemma edge_sq_not_dvd (c c' : ℂ) (ℓ s : ℕ) (hℓ : 0 < ℓ) (hc' : c' ≠ 0) (r : ℂ) (hr0 : r ≠ 0)
    (hr : c + c' * r ^ ℓ = 0) : ¬ (X - C r) ^ 2 ∣ edge c c' ℓ s := by
  intro h
  have hd := derivative_eval_eq_zero_of_sq_dvd h
  have hB1 : (C c + C c' * X ^ ℓ).eval r = 0 := by simp [hr]
  rw [edge, derivative_mul, eval_add, eval_mul, eval_mul, hB1, mul_zero, zero_add, eval_pow, eval_X,
    derivative_add, derivative_C, zero_add, derivative_C_mul_X_pow, eval_mul, eval_C,
    eval_pow, eval_X] at hd
  have hℓ' : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  exact mul_ne_zero (pow_ne_zero _ hr0) (mul_ne_zero (mul_ne_zero hc' hℓ') (pow_ne_zero _ hr0)) hd

/-- **the trapezoid criterion, polynomial form** -/
theorem trap_poly (c₀ c₁ c₂ c₃ : ℂ) (h0 : c₀ ≠ 0) (h1 : c₁ ≠ 0) (h2 : c₂ ≠ 0) (h3 : c₃ ≠ 0)
    (ℓ₁ ℓ₂ s t h : ℕ) (hℓ₁ : 0 < ℓ₁) (hℓ₂ : 0 < ℓ₂) (hh : 0 < h) (hst : s = 0 ∨ t = 0) :
    Irreducible (ι (C (edge c₀ c₁ ℓ₁ s) + C (edge c₃ c₂ ℓ₂ t) * X ^ h)) ↔
      ¬ ∃ ζ : ℂ, c₀ + c₁ * ζ ^ ℓ₁ = 0 ∧ c₃ + c₂ * ζ ^ ℓ₂ = 0 := by
  set PA := edge c₀ c₁ ℓ₁ s
  set PB := edge c₃ c₂ ℓ₂ t
  constructor
  · rintro hirr ⟨ζ, hA, hB⟩
    have hζ : ζ ≠ 0 := by rintro rfl; rw [zero_pow hℓ₁.ne', mul_zero, add_zero] at hA; exact h0 hA
    have rA : IsRoot PA ζ := by simp [PA, IsRoot, eval_edge, hA]
    have rB : IsRoot PB ζ := by simp [PB, IsRoot, eval_edge, hB]
    set A₁ := PA /ₘ (X - C ζ)
    set B₁ := PB /ₘ (X - C ζ)
    have eA : (X - C ζ) * A₁ = PA := mul_divByMonic_eq_iff_isRoot.2 rA
    have eB : (X - C ζ) * B₁ = PB := mul_divByMonic_eq_iff_isRoot.2 rB
    have hfac : (C PA + C PB * X ^ h : ℂ[X][X]) = C (X - C ζ) * (C A₁ + C B₁ * X ^ h) := by
      rw [← eA, ← eB, map_mul, map_mul]; ring
    rw [hfac, map_mul] at hirr
    rcases hirr.isUnit_or_isUnit rfl with hu | hu
    · refine not_isUnit_of_ev 1 (Units.mk0 ζ hζ) ?_ hu
      rw [ev_ι]; simp
    · have hA₁ : A₁ ≠ 0 := by
        rintro h'; rw [h', mul_zero] at eA; exact edge_ne_zero c₀ c₁ ℓ₁ s hℓ₁ h0 eA.symm
      have hB₁ : B₁ ≠ 0 := by
        rintro h'; rw [h', mul_zero] at eB; exact edge_ne_zero c₃ c₂ ℓ₂ t hℓ₂ h3 eB.symm
      obtain ⟨w, hw⟩ : ∃ w : ℂ, (X * A₁ * B₁).eval w ≠ 0 := by
        by_contra hc; push Not at hc
        exact mul_ne_zero (mul_ne_zero X_ne_zero hA₁) hB₁ (Polynomial.funext (by simpa using hc))
      simp only [eval_mul, eval_X] at hw
      have hw0 : w ≠ 0 := fun h' => hw (by rw [h']; ring)
      have hAw : A₁.eval w ≠ 0 := fun h' => hw (by rw [h']; ring)
      have hBw : B₁.eval w ≠ 0 := fun h' => hw (by rw [h']; ring)
      obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(A₁.eval w) / B₁.eval w) hh
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [zero_pow hh.ne'] at hz
        exact div_ne_zero (neg_ne_zero.2 hAw) hBw hz.symm
      refine not_isUnit_of_ev (Units.mk0 z hz0) (Units.mk0 w hw0) ?_ hu
      rw [ev_ι]
      simp only [Units.val_mk0, eval₂_add, eval₂_C, eval₂_mul, eval₂_X_pow, coe_evalRingHom, hz]
      field_simp; ring
  · intro hno
    have hno' : ∀ z : ℂ, ¬ (c₀ + c₁ * z ^ ℓ₁ = 0 ∧ c₃ + c₂ * z ^ ℓ₂ = 0) := fun z hz => hno ⟨z, hz⟩
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-c₀ / c₁) hℓ₁
    have hrA : c₀ + c₁ * r ^ ℓ₁ = 0 := by rw [hr]; field_simp; ring
    have hr0 : r ≠ 0 := by rintro rfl; rw [zero_pow hℓ₁.ne', mul_zero, add_zero] at hrA; exact h0 hrA
    have hcop : IsCoprime (-PB) PA := by
      refine IsCoprime.neg_left ?_
      rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed (k := ℂ) (K := ℂ)]
      intro z
      simp only [coe_aeval_eq_eval, PB, PA, eval_edge]
      by_contra hc; push Not at hc
      obtain ⟨hB, hA⟩ := hc
      by_cases hz : z = 0
      · subst hz
        rcases hst with rfl | rfl
        · simp [zero_pow hℓ₁.ne'] at hA; exact h0 hA
        · simp [zero_pow hℓ₂.ne'] at hB; exact h3 hB
      · exact hno' z ⟨(mul_eq_zero.1 hA).resolve_left (pow_ne_zero _ hz),
          (mul_eq_zero.1 hB).resolve_left (pow_ne_zero _ hz)⟩
    have hBr : (-PB).eval r ≠ 0 := by
      rw [eval_neg, neg_ne_zero, eval_edge]
      exact mul_ne_zero (pow_ne_zero _ hr0) fun hb => hno' r ⟨hrA, hb⟩
    obtain ⟨hirr, hX, hCX⟩ := binom_irreducible (-PB) PA h hh hcop r
      (by rw [eval_edge, hrA, mul_zero]) (edge_sq_not_dvd c₀ c₁ ℓ₁ s hℓ₁ h1 r hr0 hrA) hBr
    have e : (C PA - C (-PB) * X ^ h : ℂ[X][X]) = C PA + C PB * X ^ h := by rw [map_neg]; ring
    rw [e] at hirr hX hCX
    exact irreducible_ι hirr hX hCX

lemma ι_trap (c₀ c₁ c₂ c₃ : ℂ) (ℓ₁ ℓ₂ s t h : ℕ) :
    ι (C (edge c₀ c₁ ℓ₁ s) + C (edge c₃ c₂ ℓ₂ t) * X ^ h) =
      single (vec 0 s) c₀ + single (vec 0 (s + ℓ₁)) c₁ + single (vec h t) c₃ +
        single (vec h (t + ℓ₂)) c₂ := by
  have e1 : (C (edge c₀ c₁ ℓ₁ s) + C (edge c₃ c₂ ℓ₂ t) * X ^ h : ℂ[X][X]) =
      C (C c₀ * X ^ s) * X ^ 0 + C (C c₁ * X ^ (s + ℓ₁)) * X ^ 0 + C (C c₃ * X ^ t) * X ^ h +
        C (C c₂ * X ^ (t + ℓ₂)) * X ^ h := by
    simp only [edge, pow_zero, mul_one, pow_add, map_mul, map_add]; ring
  rw [e1, map_add, map_add, map_add, ι_monomial, ι_monomial, ι_monomial, ι_monomial]
  push_cast; rfl

/-- **the trapezoid criterion** for arbitrary nonzero coefficients -/
theorem trap_core (q : Fin 4 → (Fin 2 → ℤ)) (c : Fin 4 → ℂ) (hc : ∀ i, c i ≠ 0) (hq : IsTrapezoid q) :
    Irreducible (∑ i, single (q i) (c i) : Laurent 2) ↔
      ¬ ∃ ζ : ℂ, c 0 + c 1 * ζ ^ latLen (q 1 - q 0) = 0 ∧ c 3 + c 2 * ζ ^ latLen (q 2 - q 3) = 0 := by
  obtain ⟨L, h, k, hh, hℓ₁, hℓ₂, hL1, hL2, hL3⟩ := trap_geom q hq
  set ℓ₁ := latLen (q 1 - q 0)
  set ℓ₂ := latLen (q 2 - q 3)
  have hu0 : IsUnit (single (-q 0) (1 : ℂ) : Laurent 2) := isUnit_single _ _ one_ne_zero
  rw [← irreducible_isUnit_mul hu0]
  set e := AddMonoidAlgebra.domCongr ℂ ℂ L
  rw [← MulEquiv.irreducible_iff e]
  have hL2' : L (q 2 - q 0) = vec h (k + ℓ₂) := by
    have : q 2 - q 0 = (q 2 - q 3) + (q 3 - q 0) := by abel
    rw [this, map_add, hL2, hL3, vec_add, vec_inj]; constructor <;> ring
  have he : e (single (-q 0) (1 : ℂ) * ∑ i, single (q i) (c i)) =
      single 0 (c 0) + single (vec 0 ℓ₁) (c 1) + single (vec h (k + ℓ₂)) (c 2) +
        single (vec h k) (c 3) := by
    rw [Finset.mul_sum, Fin.sum_univ_four]
    simp only [single_mul_single, one_mul]
    rw [show -q 0 + q 0 = 0 by abel, show -q 0 + q 1 = q 1 - q 0 by abel, show -q 0 + q 2 = q 2 - q 0 by abel,
      show -q 0 + q 3 = q 3 - q 0 by abel]
    simp only [e, map_add, AddMonoidAlgebra.domCongr_single]
    rw [map_zero, hL1, hL2', hL3]
  rw [he]
  set s : ℕ := (-k).toNat
  set t : ℕ := (k + s).toNat
  have hs : (s : ℤ) = max (-k) 0 := by simp only [s]; omega
  have ht : (t : ℤ) = k + s := by simp only [t]; omega
  have hst : s = 0 ∨ t = 0 := by omega
  have hu : IsUnit (single (vec 0 s) (1 : ℂ) : Laurent 2) := isUnit_single _ _ one_ne_zero
  rw [← irreducible_isUnit_mul hu]
  have key : (single (vec 0 s) (1 : ℂ) : Laurent 2) * (single 0 (c 0) + single (vec 0 ℓ₁) (c 1) +
      single (vec h (k + ℓ₂)) (c 2) + single (vec h k) (c 3)) =
      ι (C (edge (c 0) (c 1) ℓ₁ s) + C (edge (c 3) (c 2) ℓ₂ t) * X ^ h) := by
    rw [ι_trap, mul_add, mul_add, mul_add, ← vec_zero, single_mul_vec, single_mul_vec, single_mul_vec,
      single_mul_vec]
    have v1 : vec (0 + 0) ((s : ℤ) + 0) = vec 0 (s : ℕ) := by rw [vec_inj]; constructor <;> simp
    have v2 : vec (0 + 0) ((s : ℤ) + ℓ₁) = vec 0 ((s + ℓ₁ : ℕ) : ℤ) := by
      rw [vec_inj]; constructor <;> push_cast <;> ring
    have v3 : vec (0 + (h : ℤ)) ((s : ℤ) + (k + ℓ₂)) = vec (h : ℕ) ((t + ℓ₂ : ℕ) : ℤ) := by
      rw [vec_inj]; constructor <;> push_cast <;> omega
    have v4 : vec (0 + (h : ℤ)) ((s : ℤ) + k) = vec (h : ℕ) (t : ℕ) := by rw [vec_inj]; constructor <;> omega
    rw [v1, v2, v3, v4]
    simp only [one_mul]
    push_cast
    abel
  rw [key]
  exact trap_poly (c 0) (c 1) (c 2) (c 3) (hc 0) (hc 1) (hc 2) (hc 3) ℓ₁ ℓ₂ s t h hℓ₁ hℓ₂ hh hst

lemma pow2_of_dvd {n E : ℕ} (h : n ∣ 2 ^ E) : ∃ e, n = 2 ^ e := by
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 h; exact ⟨i, hi⟩

lemma norm_eq_of_edge {x y ζ : ℂ} {ℓ : ℕ} (h : x + y * ζ ^ ℓ = 0) : ‖x‖ = ‖y‖ * ‖ζ‖ ^ ℓ := by
  have : x = -(y * ζ ^ ℓ) := by linear_combination h
  rw [this, norm_neg, norm_mul, norm_pow]

/-- **Proposition `prop:barriers-trapezoid`.** -/
theorem trapezoidProp : TrapezoidProp := by
  intro m a n hn σ pts coef q c hq P
  set mag : Fin 4 → ℕ := ![n, 2 ^ a 0, 2 ^ a 1, 2 ^ a 2]
  have hcoef : ∀ j, coef j ≠ 0 := by
    intro j; fin_cases j <;> simp [coef] <;> omega
  have hnorm : ∀ j, ‖coef j‖ = (mag j : ℝ) := by
    intro j; fin_cases j <;> simp [coef, mag]
  have hpow : ∀ j, j ≠ 0 → ∃ e, mag j = 2 ^ e := by
    intro j hj; fin_cases j
    · exact absurd rfl hj
    · exact ⟨a 0, rfl⟩
    · exact ⟨a 1, rfl⟩
    · exact ⟨a 2, rfl⟩
  have hc : ∀ i, c i ≠ 0 := fun i => hcoef (σ i)
  have hP : P = ∑ i, single (q i) (c i) := by
    have h1 : P = ∑ j, single (pts j) (coef j) := by
      simp only [P, Fin.sum_univ_four, pts, coef, single_neg, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      abel
    rw [h1]
    exact (Equiv.sum_comp σ (fun j => single (pts j) (coef j))).symm
  refine ⟨by rw [hP, trap_core q c hc hq, not_not], ?_⟩
  rintro ⟨ζ, hA, hB⟩
  obtain ⟨L, h, k, hh, hℓ₁, hℓ₂, -⟩ := trap_geom q hq
  set ℓ₁ := latLen (q 1 - q 0)
  set ℓ₂ := latLen (q 2 - q 3)
  have n1 := norm_eq_of_edge hA
  have n2 := norm_eq_of_edge hB
  have key : (mag (σ 0) : ℝ) ^ ℓ₂ * (mag (σ 2) : ℝ) ^ ℓ₁ = (mag (σ 1) : ℝ) ^ ℓ₂ * (mag (σ 3) : ℝ) ^ ℓ₁ := by
    have e0 : ‖c 0‖ = (mag (σ 0) : ℝ) := hnorm _
    have e1 : ‖c 1‖ = (mag (σ 1) : ℝ) := hnorm _
    have e2 : ‖c 2‖ = (mag (σ 2) : ℝ) := hnorm _
    have e3 : ‖c 3‖ = (mag (σ 3) : ℝ) := hnorm _
    rw [← e0, ← e1, ← e2, ← e3, n1, n2]; ring
  have keyN : mag (σ 0) ^ ℓ₂ * mag (σ 2) ^ ℓ₁ = mag (σ 1) ^ ℓ₂ * mag (σ 3) ^ ℓ₁ := by exact_mod_cast key
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, σ i₀ = 0 := ⟨σ.symm 0, by simp⟩
  have hp : ∀ i, i ≠ i₀ → ∃ e, mag (σ i) = 2 ^ e := fun i hi =>
    hpow _ fun h0 => hi (σ.injective (h0.trans hi₀.symm))
  have hmag0 : mag 0 = n := rfl
  have hcases : i₀ = 0 ∨ i₀ = 1 ∨ i₀ = 2 ∨ i₀ = 3 := by fin_cases i₀ <;> simp
  rcases hcases with rfl | rfl | rfl | rfl
  · obtain ⟨x, hx⟩ := hp 1 (by decide); obtain ⟨z, hz⟩ := hp 3 (by decide)
    rw [hx, hz, ← pow_mul, ← pow_mul, ← pow_add] at keyN
    exact pow2_of_dvd (keyN ▸ dvd_mul_of_dvd_left (dvd_pow (by rw [hi₀, hmag0]) hℓ₂.ne') _)
  · obtain ⟨x, hx⟩ := hp 0 (by decide); obtain ⟨z, hz⟩ := hp 2 (by decide)
    rw [hx, hz, ← pow_mul, ← pow_mul, ← pow_add] at keyN
    exact pow2_of_dvd (keyN.symm ▸ dvd_mul_of_dvd_left (dvd_pow (by rw [hi₀, hmag0]) hℓ₂.ne') _)
  · obtain ⟨x, hx⟩ := hp 1 (by decide); obtain ⟨z, hz⟩ := hp 3 (by decide)
    rw [hx, hz, ← pow_mul, ← pow_mul, ← pow_add] at keyN
    exact pow2_of_dvd (keyN ▸ dvd_mul_of_dvd_right (dvd_pow (by rw [hi₀, hmag0]) hℓ₁.ne') _)
  · obtain ⟨x, hx⟩ := hp 0 (by decide); obtain ⟨z, hz⟩ := hp 2 (by decide)
    rw [hx, hz, ← pow_mul, ← pow_mul, ← pow_add] at keyN
    exact pow2_of_dvd (keyN.symm ▸ dvd_mul_of_dvd_right (dvd_pow (by rw [hi₀, hmag0]) hℓ₁.ne') _)

end E7.Trapezoid
