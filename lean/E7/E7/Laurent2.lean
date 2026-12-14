import E7.BarrierProps

/-!
# Two-variable Laurent polynomials: a polynomial model and the transfer of irreducibility

`ι : ℂ[X][X] →+* ℂ[ℤ²]` sends the outer variable to `X^{e₀}` and the inner one to `X^{e₁}`; it is injective,
every Laurent polynomial times a large monomial is in its image, and an irreducible `f ∈ ℂ[X][X]` that is not
divisible by either variable maps to an irreducible element of the Laurent ring.
-/

open Polynomial AddMonoidAlgebra

namespace E7.Laurent2

open E7.BarrierProps

/-- the exponent vector `(i, j)` -/
def vec (i j : ℤ) : Fin 2 → ℤ := ![i, j]

@[simp] lemma vec_zero_apply (i j : ℤ) : vec i j 0 = i := rfl
@[simp] lemma vec_one_apply (i j : ℤ) : vec i j 1 = j := rfl

lemma vec_add (i j k l : ℤ) : vec i j + vec k l = vec (i + k) (j + l) := by
  funext t; fin_cases t <;> rfl

lemma vec_zero : vec 0 0 = 0 := by funext t; fin_cases t <;> rfl

lemma vec_ext (g : Fin 2 → ℤ) : g = vec (g 0) (g 1) := by funext t; fin_cases t <;> rfl

lemma vec_inj {i j k l : ℤ} : vec i j = vec k l ↔ i = k ∧ j = l := by
  constructor
  · intro h; exact ⟨congrFun h 0, congrFun h 1⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma nsmul_vec (n : ℕ) (i j : ℤ) : n • vec i j = vec (n * i) (n * j) := by
  funext t; fin_cases t <;> simp [vec]

/-- the inner variable `X^{(0,1)}` -/
noncomputable def X1 : Laurent 2 := single (vec 0 1) 1
/-- the outer variable `X^{(1,0)}` -/
noncomputable def X0 : Laurent 2 := single (vec 1 0) 1

/-- `ℂ[X] → ℂ[ℤ²]`, `X ↦ X^{(0,1)}` -/
noncomputable def ι₀ : ℂ[X] →+* Laurent 2 := eval₂RingHom (singleZeroRingHom) X1

/-- `ℂ[X][X] → ℂ[ℤ²]`, outer `X ↦ X^{(1,0)}`, inner `X ↦ X^{(0,1)}` -/
noncomputable def ι : ℂ[X][X] →+* Laurent 2 := eval₂RingHom ι₀ X0

@[simp] lemma ι₀_C (c : ℂ) : ι₀ (C c) = single 0 c := by simp [ι₀]
@[simp] lemma ι₀_X : ι₀ X = X1 := by simp [ι₀]
@[simp] lemma ι_C (p : ℂ[X]) : ι (C p) = ι₀ p := by simp [ι]
@[simp] lemma ι_X : ι X = X0 := by simp [ι]

lemma X1_pow (j : ℕ) : X1 ^ j = single (vec 0 j) 1 := by
  rw [X1, single_pow, one_pow]; congr 1; funext t; fin_cases t <;> simp [vec]

lemma X0_pow (i : ℕ) : X0 ^ i = single (vec i 0) 1 := by
  rw [X0, single_pow, one_pow]; congr 1; funext t; fin_cases t <;> simp [vec]

lemma ι₀_monomial (c : ℂ) (j : ℕ) : ι₀ (C c * X ^ j) = single (vec 0 j) c := by
  rw [map_mul, map_pow, ι₀_C, ι₀_X, X1_pow, single_mul_single, zero_add, mul_one]

lemma ι_monomial (c : ℂ) (i j : ℕ) : ι (C (C c * X ^ j) * X ^ i) = single (vec i j) c := by
  rw [map_mul, map_pow, ι_C, ι_X, ι₀_monomial, X0_pow, single_mul_single, mul_one, vec_add]
  simp

lemma ι₀_eq_sum (p : ℂ[X]) : ι₀ p = ∑ j ∈ p.support, single (vec 0 j) (p.coeff j) := by
  conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ι₀_monomial _ _

lemma ι_eq_sum (f : ℂ[X][X]) :
    ι f = ∑ i ∈ f.support, ∑ j ∈ (f.coeff i).support, single (vec i j) ((f.coeff i).coeff j) := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_pow, ι_C, ι_X, X0_pow, ι₀_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_mul_single, mul_one, vec_add]; simp

lemma coeff_finset_sum {α : Type*} (s : Finset α) (x : α → Laurent 2) (g : Fin 2 → ℤ) :
    (∑ a ∈ s, x a).coeff g = ∑ a ∈ s, (x a).coeff g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert y s hy ih =>
    rw [Finset.sum_insert hy, Finset.sum_insert hy, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih]

lemma coeff_single' (v g : Fin 2 → ℤ) (c : ℂ) [Decidable (v = g)] :
    (single v c : Laurent 2).coeff g = if v = g then c else 0 := by
  rw [coeff_single, Finsupp.single_apply]

/-- **coefficients of `ι f`** -/
lemma coeff_ι (f : ℂ[X][X]) (i j : ℕ) : (ι f).coeff (vec i j) = (f.coeff i).coeff j := by
  classical
  rw [ι_eq_sum, coeff_finset_sum]
  simp_rw [coeff_finset_sum, coeff_single']
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro l _ hl; rw [if_neg]; intro h; exact hl (by have := (vec_inj.1 h).2; omega)
    · intro hj; rw [if_pos rfl]; exact Finsupp.notMem_support_iff.1 hj
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg]; intro h; exact hk (by have := (vec_inj.1 h).1; omega)
  · intro hi
    rw [Polynomial.notMem_support_iff.1 hi]; simp

lemma ι_injective : Function.Injective ι := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  ext i j
  rw [← coeff_ι, hf]; simp

/-- the monomial `X^{(N,N)}` -/
noncomputable def mono (N : ℕ) : Laurent 2 := single (vec N N) 1

lemma ι_Z (N : ℕ) : ι ((X * C X) ^ N) = mono N := by
  rw [mul_pow, ← C_pow, mul_comm, show ((X : ℂ[X]) ^ N) = C 1 * X ^ N by simp, ι_monomial]; rfl

lemma isUnit_single (v : Fin 2 → ℤ) (c : ℂ) (hc : c ≠ 0) : IsUnit (single v c : Laurent 2) := by
  refine isUnit_iff_exists_inv.2 ⟨single (-v) c⁻¹, ?_⟩
  rw [single_mul_single, add_neg_cancel, mul_inv_cancel₀ hc]; rfl

lemma isUnit_mono (N : ℕ) : IsUnit (mono N) := isUnit_single _ _ one_ne_zero

lemma mono_add (N M : ℕ) : mono (N + M) = mono N * mono M := by
  rw [mono, mono, mono, single_mul_single, vec_add, mul_one]; push_cast; rfl

/-- every Laurent polynomial times a large monomial is a polynomial -/
lemma exists_mono_mul (s : Laurent 2) : ∃ N : ℕ, ∃ f : ℂ[X][X], mono N * s = ι f := by
  induction s using AddMonoidAlgebra.induction_on with
  | of g =>
    refine ⟨(g 0).natAbs + (g 1).natAbs, C (C 1 * X ^ ((g 0).natAbs + (g 1).natAbs + g 1).toNat) *
      X ^ ((g 0).natAbs + (g 1).natAbs + g 0).toNat, ?_⟩
    rw [ι_monomial, mono, of_apply]
    rw [single_mul_single, mul_one]
    congr 1
    show vec _ _ + g = _
    have h1 := neg_abs_le (g 0); have h2 := neg_abs_le (g 1)
    have h3 := abs_nonneg (g 0); have h4 := abs_nonneg (g 1)
    funext t; fin_cases t <;> simp [vec] <;> omega
  | add x y hx hy =>
    obtain ⟨N₁, f₁, h₁⟩ := hx
    obtain ⟨N₂, f₂, h₂⟩ := hy
    refine ⟨N₁ + N₂, (X * C X) ^ N₂ * f₁ + (X * C X) ^ N₁ * f₂, ?_⟩
    rw [map_add, map_mul, map_mul, ι_Z, ι_Z, ← h₁, ← h₂, mul_add, mono_add]
    ring
  | smul c x hx =>
    obtain ⟨N, f, h⟩ := hx
    refine ⟨N, C (C c) * f, ?_⟩
    rw [map_mul, ← h, ι_C, ι₀_C, mul_smul_comm, Algebra.smul_def]
    rfl

lemma irreducible_CX : Irreducible (C X : ℂ[X][X]) := (Polynomial.prime_C_iff.2 Polynomial.prime_X).irreducible

/-- an irreducible `f` dividing an irreducible `q` is associated to it, so `q ∣ f` -/
lemma dvd_of_irreducible_dvd {f q : ℂ[X][X]} (hf : Irreducible f) (hq : Irreducible q) (h : f ∣ q) : q ∣ f := by
  obtain ⟨k, hk⟩ := h
  rcases hq.isUnit_or_isUnit hk with hu | hu
  · exact absurd hu hf.not_isUnit
  · exact ⟨↑hu.unit⁻¹, by rw [hk, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩

/-- **Transfer of irreducibility** from `ℂ[X][X]` to the Laurent ring `ℂ[ℤ²]`. -/
theorem irreducible_ι {f : ℂ[X][X]} (hf : Irreducible f) (h0 : ¬ (X ∣ f)) (h1 : ¬ (C X ∣ f)) :
    Irreducible (ι f) := by
  have hp : Prime f := hf.prime
  have hf0 : f ≠ 0 := hf.ne_zero
  refine ⟨fun hu => ?_, fun g h hgh => ?_⟩
  · obtain ⟨u, hu'⟩ := isUnit_iff_exists_inv.1 hu
    obtain ⟨N, h₀, hN⟩ := exists_mono_mul u
    have e : ι (f * h₀) = ι ((X * C X) ^ N) := by
      rw [map_mul, ← hN, ι_Z, ← mul_assoc, mul_comm (ι f), mul_assoc, hu', mul_one]
    have e' := ι_injective e
    have hdvd : f ∣ (X * C X) ^ N := ⟨h₀, e'.symm⟩
    rcases hp.dvd_or_dvd (hp.dvd_of_dvd_pow hdvd) with hX | hCX
    · exact h0 (dvd_of_irreducible_dvd hf Polynomial.irreducible_X hX)
    · exact h1 (dvd_of_irreducible_dvd hf irreducible_CX hCX)
  · obtain ⟨N₁, g₀, hg⟩ := exists_mono_mul g
    obtain ⟨N₂, h₀, hh⟩ := exists_mono_mul h
    have e : ι ((X * C X) ^ (N₁ + N₂) * f) = ι (g₀ * h₀) := by
      rw [map_mul, map_mul, ι_Z, ← hg, ← hh, hgh, mono_add]; ring
    have e' := ι_injective e
    rcases hp.dvd_or_dvd ⟨(X * C X) ^ (N₁ + N₂), by rw [← e']; ring⟩ with ⟨k, hk⟩ | ⟨k, hk⟩
    · right
      rw [hk] at e'
      have e'' : (X * C X) ^ (N₁ + N₂) = k * h₀ := by
        apply mul_left_cancel₀ hf0; rw [mul_comm, e']; ring
      have hu : IsUnit (ι h₀) := by
        have := congrArg ι e''
        rw [ι_Z, map_mul] at this
        exact isUnit_of_mul_isUnit_right (this ▸ isUnit_mono _)
      rw [← hh] at hu
      exact isUnit_of_mul_isUnit_right hu
    · left
      rw [hk] at e'
      have e'' : (X * C X) ^ (N₁ + N₂) = g₀ * k := by
        apply mul_left_cancel₀ hf0; rw [mul_comm, e']; ring
      have hu : IsUnit (ι g₀) := by
        have := congrArg ι e''
        rw [ι_Z, map_mul] at this
        exact isUnit_of_mul_isUnit_left (this ▸ isUnit_mono _)
      rw [← hg] at hu
      exact isUnit_of_mul_isUnit_right hu

/-! ## Lattice automorphisms adapted to a vector -/

/-- the automorphism of `ℤ²` with matrix `[[p, q], [r, s]]`, `(ps − qr)² = 1` -/
def matEquiv (p q r s : ℤ) (h : (p * s - q * r) ^ 2 = 1) : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ) where
  toFun z := vec (p * z 0 + q * z 1) (r * z 0 + s * z 1)
  invFun w := vec ((p * s - q * r) * (s * w 0 - q * w 1)) ((p * s - q * r) * (-r * w 0 + p * w 1))
  left_inv z := by
    funext t; fin_cases t
    · show (p * s - q * r) * (s * (p * z 0 + q * z 1) - q * (r * z 0 + s * z 1)) = z 0
      linear_combination z 0 * h
    · show (p * s - q * r) * (-r * (p * z 0 + q * z 1) + p * (r * z 0 + s * z 1)) = z 1
      linear_combination z 1 * h
  right_inv w := by
    funext t; fin_cases t
    · show p * ((p * s - q * r) * (s * w 0 - q * w 1)) + q * ((p * s - q * r) * (-r * w 0 + p * w 1)) = w 0
      linear_combination w 0 * h
    · show r * ((p * s - q * r) * (s * w 0 - q * w 1)) + s * ((p * s - q * r) * (-r * w 0 + p * w 1)) = w 1
      linear_combination w 1 * h
  map_add' z w := by
    funext t; fin_cases t <;> simp [vec] <;> ring

@[simp] lemma matEquiv_apply (p q r s : ℤ) (h : (p * s - q * r) ^ 2 = 1) (z : Fin 2 → ℤ) :
    matEquiv p q r s h z = vec (p * z 0 + q * z 1) (r * z 0 + s * z 1) := rfl

/-- **Adapted coordinates**: for `cross m₁ m₂ ≠ 0` there is an automorphism `L` of `ℤ²` with
`L m₂ = (0, ℓ)`, `ℓ > 0`, and `L m₁ = (a, b)`, `a > 0`. -/
theorem exists_adapted (m₁ m₂ : Fin 2 → ℤ) (hdet : cross m₁ m₂ ≠ 0) :
    ∃ (L : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (a ℓ : ℕ) (b : ℤ), 0 < a ∧ 0 < ℓ ∧
      L m₂ = vec 0 ℓ ∧ L m₁ = vec a b ∧
      ∃ ε : ℤ, ε ^ 2 = 1 ∧ ∀ u v, cross (L u) (L v) = ε * cross u v := by
  set P0 := m₂ 0
  set P1 := m₂ 1
  set g : ℤ := (Int.gcd P0 P1 : ℤ)
  have hm₂ : P0 ≠ 0 ∨ P1 ≠ 0 := by
    by_contra hc; push Not at hc
    apply hdet; simp only [cross]; rw [show m₂ 0 = P0 from rfl, show m₂ 1 = P1 from rfl, hc.1, hc.2]; ring
  have hg0 : 0 < g := by
    have : Int.gcd P0 P1 ≠ 0 := by
      intro h0; rcases Int.gcd_eq_zero_iff.1 h0 with ⟨h1, h2⟩; rcases hm₂ with h | h <;> contradiction
    simp only [g]; omega
  obtain ⟨u0, hu0⟩ : g ∣ P0 := Int.gcd_dvd_left _ _
  obtain ⟨u1, hu1⟩ : g ∣ P1 := Int.gcd_dvd_right _ _
  set x := Int.gcdA P0 P1
  set y := Int.gcdB P0 P1
  have hbez : g = P0 * x + P1 * y := Int.gcd_eq_gcd_ab P0 P1
  have hb1 : u0 * x + u1 * y = 1 := by
    have : g * (u0 * x + u1 * y) = g * 1 := by rw [mul_one]; nth_rewrite 2 [hbez]; rw [hu0, hu1]; ring
    exact mul_left_cancel₀ hg0.ne' this
  set a' := u1 * m₁ 0 - u0 * m₁ 1
  have hcross : cross m₁ m₂ = g * a' := by
    simp only [cross, a']; rw [show m₂ 0 = P0 from rfl, show m₂ 1 = P1 from rfl, hu0, hu1]; ring
  have ha' : a' ≠ 0 := by intro h; apply hdet; rw [hcross, h, mul_zero]
  set σ : ℤ := if 0 < a' then 1 else -1
  have hσ2 : σ * σ = 1 := by simp only [σ]; split_ifs <;> norm_num
  have hσa : 0 < σ * a' := by simp only [σ]; split_ifs with h <;> omega
  have hdet' : ((σ * u1) * y - (-(σ * u0)) * x) ^ 2 = 1 := by
    have : (σ * u1) * y - (-(σ * u0)) * x = σ * (u0 * x + u1 * y) := by ring
    rw [this, hb1, mul_one, sq, hσ2]
  refine ⟨matEquiv (σ * u1) (-(σ * u0)) x y hdet', (σ * a').toNat, g.toNat, x * m₁ 0 + y * m₁ 1,
    by omega, by omega, ?_, ?_, _, hdet', fun u v => ?_⟩
  · rw [matEquiv_apply, vec_inj]
    constructor
    · rw [show m₂ 0 = P0 from rfl, show m₂ 1 = P1 from rfl, hu0, hu1]; ring
    · rw [show m₂ 0 = P0 from rfl, show m₂ 1 = P1 from rfl, Int.toNat_of_nonneg hg0.le, hbez]; ring
  · rw [matEquiv_apply, vec_inj]
    constructor
    · rw [Int.toNat_of_nonneg hσa.le]; simp only [a']; ring
    · rfl
  · simp only [matEquiv_apply, cross, vec_zero_apply, vec_one_apply]; ring

/-- the lattice length (gcd of the coordinates) is invariant under automorphisms of `ℤ²` -/
lemma dvd_map_coord (L : (Fin 2 → ℤ) →+ (Fin 2 → ℤ)) (v : Fin 2 → ℤ) (d : ℤ) (h0 : d ∣ v 0)
    (h1 : d ∣ v 1) (i : Fin 2) : d ∣ (L v) i := by
  have hv : v = v 0 • vec 1 0 + v 1 • vec 0 1 := by funext t; fin_cases t <;> simp [vec]
  rw [hv, map_add, map_zsmul, map_zsmul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_left h0 _) (dvd_mul_of_dvd_left h1 _)

lemma latLen_map (L : (Fin 2 → ℤ) ≃+ (Fin 2 → ℤ)) (v : Fin 2 → ℤ) : latLen (L v) = latLen v := by
  have h1 : latLen v ∣ latLen (L v) := by
    show Int.gcd (v 0) (v 1) ∣ Int.gcd ((L v) 0) ((L v) 1)
    exact_mod_cast Int.dvd_gcd (dvd_map_coord L.toAddMonoidHom v _ (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) 0)
      (dvd_map_coord L.toAddMonoidHom v _ (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _) 1)
  have h2 : latLen (L v) ∣ latLen v := by
    have := dvd_map_coord L.symm.toAddMonoidHom (L v) (Int.gcd ((L v) 0) ((L v) 1))
      (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)
    simp only [AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, AddEquiv.symm_apply_apply] at this
    show Int.gcd ((L v) 0) ((L v) 1) ∣ Int.gcd (v 0) (v 1)
    exact_mod_cast Int.dvd_gcd (this 0) (this 1)
  exact Nat.dvd_antisymm h2 h1

lemma latLen_vec0 (ℓ : ℕ) : latLen (vec 0 ℓ) = ℓ := by simp [latLen]

/-! ## Evaluation at a point of the torus -/

/-- the character `g ↦ u₀^{g₀} u₁^{g₁}` -/
noncomputable def chi (u₀ u₁ : ℂˣ) : Multiplicative (Fin 2 → ℤ) →* ℂ where
  toFun g := ((u₀ ^ (Multiplicative.toAdd g 0) * u₁ ^ (Multiplicative.toAdd g 1) : ℂˣ) : ℂ)
  map_one' := by simp
  map_mul' g h := by
    simp only [toAdd_mul, Pi.add_apply, zpow_add, Units.val_mul]; ring

/-- evaluation of Laurent polynomials at `(u₀, u₁) ∈ (ℂ^*)²` -/
noncomputable def ev (u₀ u₁ : ℂˣ) : Laurent 2 →ₐ[ℂ] ℂ := AddMonoidAlgebra.lift ℂ ℂ (Fin 2 → ℤ) (chi u₀ u₁)

lemma ev_ι (u₀ u₁ : ℂˣ) (f : ℂ[X][X]) :
    ev u₀ u₁ (ι f) = f.eval₂ (evalRingHom (u₁ : ℂ)) (u₀ : ℂ) := by
  have : (ev u₀ u₁ : Laurent 2 →+* ℂ).comp ι = eval₂RingHom (evalRingHom (u₁ : ℂ)) (u₀ : ℂ) := by
    apply Polynomial.ringHom_ext
    · intro p
      have hC : ((ev u₀ u₁ : Laurent 2 →+* ℂ).comp ι).comp C =
          (eval₂RingHom (evalRingHom (u₁ : ℂ)) (u₀ : ℂ)).comp C := by
        apply Polynomial.ringHom_ext
        · intro c; simp [ev, chi]
        · simp [ev, chi, X1, vec]
      exact congrArg (fun φ : ℂ[X] →+* ℂ => φ p) hC
    · simp [ev, chi, X0, vec]
  exact congrArg (fun φ : ℂ[X][X] →+* ℂ => φ f) this

lemma not_isUnit_of_ev {x : Laurent 2} (u₀ u₁ : ℂˣ) (h : ev u₀ u₁ x = 0) : ¬ IsUnit x := by
  intro hu
  have := hu.map (ev u₀ u₁)
  rw [h] at this; exact not_isUnit_zero this

end E7.Laurent2
