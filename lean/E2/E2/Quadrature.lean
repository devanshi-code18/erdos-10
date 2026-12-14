import Mathlib

/-!
# Gauss quadrature for a positive definite linear functional on `ℝ[X]`

Used for Proposition 10.24 (ii) sufficiency (real threshold, `5 ≤ k ≤ 14`).
`L : ℝ[X] →ₗ[ℝ] ℝ` is positive definite on degree `< r`: `L (q * q) > 0` for `q ≠ 0`, `deg q < r`.
* `exists_orth`: there is a monic `P` of degree `r` with `L (P * q) = 0` for `deg q < r`;
* `roots_orth`: such a `P` has `r` distinct real roots (a double root `a` or a non-real pair
  `a ± bi` would give `0 = L (P g) = L (((X − a) g)²) + b² L (g²) > 0`);
* `gauss`: the roots, with weights `L(ℓᵢ) = L(ℓᵢ²) > 0` (Lagrange basis `ℓᵢ`), integrate every
  polynomial of degree `< 2r` exactly;
* `root_ge`: if `L ((X − c) q²) ≥ 0` for `deg q < r` then every root is `≥ c` (`> c` if strict).
Kernel proofs.
-/

open Polynomial Finset

namespace Erdos10.E2.Quadrature

variable (L : ℝ[X] →ₗ[ℝ] ℝ)

/-- Positive definite on degree `< r`. -/
def PD (r : ℕ) : Prop := ∀ q : ℝ[X], q ≠ 0 → q.degree < r → 0 < L (q * q)

/-- The bilinear form `(p, q) ↦ L (p q)` on `degreeLT ℝ r`. -/
noncomputable def form (r : ℕ) : LinearMap.BilinForm ℝ (degreeLT ℝ r) :=
  LinearMap.mk₂ ℝ (fun p q => L (p.1 * q.1))
    (fun p p' q => by simp [add_mul])
    (fun c p q => by simp [smul_mul_assoc])
    (fun p q q' => by simp [mul_add])
    (fun c p q => by simp [mul_smul_comm])

theorem exists_orth (r : ℕ) (hpd : PD L r) :
    ∃ P : ℝ[X], P.Monic ∧ P.natDegree = r ∧ ∀ q : ℝ[X], q.degree < r → L (P * q) = 0 := by
  have : FiniteDimensional ℝ (degreeLT ℝ r) :=
    LinearEquiv.finiteDimensional (degreeLTEquiv ℝ r).symm
  have key : ∀ p : degreeLT ℝ r, (form L r) p p = 0 → p = 0 := by
    intro p h0
    by_contra hne
    have hp0 : p.1 ≠ 0 := fun h => hne (Subtype.ext h)
    have := hpd p.1 hp0 (mem_degreeLT.mp p.2)
    simp only [form, LinearMap.mk₂_apply] at h0
    linarith
  have hB : (form L r).Nondegenerate :=
    ⟨fun p hp => key p (hp p), fun p hp => key p (hp p)⟩
  let φ : Module.Dual ℝ (degreeLT ℝ r) :=
    { toFun := fun q => L (X ^ r * q.1)
      map_add' := fun q q' => by simp [mul_add]
      map_smul' := fun c q => by simp [mul_smul_comm] }
  let u := ((form L r).toDual hB).symm φ
  have hu : ∀ q : degreeLT ℝ r, L (u.1 * q.1) = L (X ^ r * q.1) := by
    intro q
    have := LinearMap.BilinForm.apply_toDual_symm_apply (hB := hB) φ q
    exact this
  have hudeg : u.1.degree < r := mem_degreeLT.mp u.2
  refine ⟨X ^ r - u.1, ?_, ?_, ?_⟩
  · exact monic_X_pow_sub (by simpa using hudeg)
  · apply natDegree_eq_of_degree_eq_some
    rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact hudeg), degree_X_pow]
  · intro q hq
    have := hu ⟨q, mem_degreeLT.mpr hq⟩
    simp only at this
    rw [sub_mul, map_sub, this, sub_self]

variable {L}

/-- The key contradiction: `P = ((X − a)² + c) g` with `c ≥ 0` is impossible. -/
theorem no_quad_factor {r : ℕ} (hpd : PD L r) {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = r)
    (horth : ∀ q : ℝ[X], q.degree < r → L (P * q) = 0) (a c : ℝ) (hc : 0 ≤ c) (g : ℝ[X])
    (hP : P = ((X - C a) ^ 2 + C c) * g) : False := by
  have h2 : ((X - C a) ^ 2).degree = 2 := by
    rw [degree_pow, degree_X_sub_C]; rfl
  have hlt : (C c).degree < ((X - C a) ^ 2).degree := by
    rw [h2]; exact degree_C_le.trans_lt (by decide)
  have hsmon : ((X - C a) ^ 2 + C c).Monic := ((monic_X_sub_C a).pow 2).add_of_left hlt
  have hsdeg : ((X - C a) ^ 2 + C c).natDegree = 2 := by
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_pow, natDegree_X_sub_C]
  have hg : g ≠ 0 := by
    rintro rfl; rw [mul_zero] at hP; exact hmon.ne_zero hP
  have hPdeg : P.natDegree = 2 + g.natDegree := by
    rw [hP, hsmon.natDegree_mul' hg, hsdeg]
  have hgdeg : g.degree < r := by
    calc g.degree ≤ g.natDegree := degree_le_natDegree
      _ < r := by exact_mod_cast (by omega : g.natDegree < r)
  set A := (X - C a) * g with hA
  have hA0 : A ≠ 0 := mul_ne_zero (X_sub_C_ne_zero a) hg
  have hAdeg : A.degree < r := by
    rw [hA, degree_mul, degree_X_sub_C, degree_eq_natDegree hg]
    have : 1 + g.natDegree < r := by omega
    exact_mod_cast this
  have h0 := horth g hgdeg
  have hexp : P * g = A * A + c • (g * g) := by
    rw [hP, hA, smul_eq_C_mul]; ring
  rw [hexp, map_add, map_smul, smul_eq_mul] at h0
  have h1 := hpd A hA0 hAdeg
  have h3 := hpd g hg hgdeg
  nlinarith

theorem quad_monic (a c : ℝ) : ((X - C a) ^ 2 + C c).Monic := by
  have hlt : (C c).degree < ((X - C a) ^ 2).degree := by
    rw [degree_pow, degree_X_sub_C]; exact degree_C_le.trans_lt (by decide)
  exact ((monic_X_sub_C a).pow 2).add_of_left hlt

theorem quad_map (z : ℂ) : ((X - C z.re) ^ 2 + C (z.im ^ 2) : ℝ[X]).map (algebraMap ℝ ℂ) =
    (X - C z) * (X - C ((starRingEnd ℂ) z)) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, z = a + b * Complex.I := ⟨z.re, z.im, (Complex.re_add_im z).symm⟩
  have hre : ((a : ℂ) + b * Complex.I).re = a := by simp
  have him : ((a : ℂ) + b * Complex.I).im = b := by simp
  have hc : (starRingEnd ℂ) ((a : ℂ) + b * Complex.I) = (a : ℂ) - b * Complex.I := by
    simp [Complex.conj_ofReal, sub_eq_add_neg]
  rw [hre, him, hc]
  simp only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
    Complex.coe_algebraMap, Complex.ofReal_pow]
  have hI : C Complex.I * C Complex.I = (-1 : ℂ[X]) := by rw [← C_mul, Complex.I_mul_I, C_neg, C_1]
  simp only [C_add, C_mul, C_sub, C_pow]
  linear_combination (C (b : ℂ)) ^ 2 * hI

/-- **The orthogonal polynomial has `r` distinct real roots.** -/
theorem roots_orth {r : ℕ} (hpd : PD L r) {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = r)
    (horth : ∀ q : ℝ[X], q.degree < r → L (P * q) = 0) :
    P.roots.Nodup ∧ Multiset.card P.roots = r := by
  classical
  constructor
  · rw [Multiset.nodup_iff_count_le_one]
    intro a
    by_contra h
    simp only [not_le] at h
    rw [count_roots] at h
    obtain ⟨g, hg⟩ := (le_rootMultiplicity_iff hmon.ne_zero).mp (show 2 ≤ rootMultiplicity a P by omega)
    exact no_quad_factor hpd hmon hdeg horth a 0 le_rfl g (by rw [hg]; simp)
  · obtain ⟨q, hq, hcard, hqroots⟩ := exists_prod_multiset_X_sub_C_mul P
    by_contra hne
    have hqdeg : 0 < q.natDegree := by omega
    have hq0 : q ≠ 0 := by rintro rfl; simp at hqdeg
    obtain ⟨z, hz⟩ := Complex.exists_root (f := q.map (algebraMap ℝ ℂ))
      (by rw [degree_map]; exact natDegree_pos_iff_degree_pos.mp hqdeg)
    have hzq : aeval z q = 0 := by rw [aeval_def, ← eval_map]; exact hz
    by_cases him : z.im = 0
    · have hre : z = (z.re : ℂ) := by apply Complex.ext <;> simp [him]
      have : q.IsRoot z.re := by
        have h1 : eval₂ (algebraMap ℝ ℂ) (algebraMap ℝ ℂ z.re) q = 0 := by
          rw [← eval_map]
          have : algebraMap ℝ ℂ z.re = z := hre.symm
          rw [this]; exact hz
        rw [eval₂_at_apply] at h1
        exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).mp h1
      have hmem : z.re ∈ q.roots := (mem_roots hq0).mpr this
      rw [hqroots] at hmem
      simp at hmem
    · have hzc : aeval ((starRingEnd ℂ) z) q = 0 := by
        have := aeval_algHom_apply Complex.conjAe z q
        rw [show Complex.conjAe z = (starRingEnd ℂ) z from rfl] at this
        rw [this, hzq, map_zero]
      have hd1 : (X - C z) ∣ q.map (algebraMap ℝ ℂ) := dvd_iff_isRoot.mpr hz
      have hd2 : (X - C ((starRingEnd ℂ) z)) ∣ q.map (algebraMap ℝ ℂ) := by
        apply dvd_iff_isRoot.mpr
        rw [IsRoot, eval_map, ← aeval_def]; exact hzc
      have hcop : IsCoprime (X - C z) (X - C ((starRingEnd ℂ) z)) := by
        apply isCoprime_X_sub_C_of_isUnit_sub
        apply Ne.isUnit
        intro h
        apply him
        have := congrArg Complex.im h
        simp at this
        linarith
      have hs : ((X - C z.re) ^ 2 + C (z.im ^ 2) : ℝ[X]) ∣ q := by
        rw [← map_dvd_map (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective (quad_monic _ _), quad_map]
        exact hcop.mul_dvd hd1 hd2
      obtain ⟨g, hg⟩ := hs
      generalize (P.roots.map fun a => X - C a).prod = Q at hq
      apply no_quad_factor hpd hmon hdeg horth z.re (z.im ^ 2) (sq_nonneg _) (Q * g)
      rw [← hq, hg]; ring

/-- **Gauss quadrature.** Nodes: the roots of `P`; weights `L(ℓₓ)`. -/
theorem gauss {r : ℕ} (hpd : PD L r) {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = r)
    (horth : ∀ q : ℝ[X], q.degree < r → L (P * q) = 0) :
    P.roots.toFinset.card = r ∧ (∀ x ∈ P.roots.toFinset, P.eval x = 0) ∧
    (∀ p : ℝ[X], p.degree < 2 * r →
      L p = ∑ x ∈ P.roots.toFinset, L (Lagrange.basis P.roots.toFinset id x) * p.eval x) ∧
    (∀ x ∈ P.roots.toFinset, 0 < L (Lagrange.basis P.roots.toFinset id x)) := by
  classical
  obtain ⟨hnd, hcard⟩ := roots_orth hpd hmon hdeg horth
  set s := P.roots.toFinset with hs
  have hsc : s.card = r := by rw [hs, Multiset.toFinset_card_of_nodup hnd, hcard]
  have hroot : ∀ x ∈ s, P.eval x = 0 := by
    intro x hx
    rw [hs, Multiset.mem_toFinset] at hx
    exact (mem_roots hmon.ne_zero).mp hx
  have hinj : Set.InjOn (id : ℝ → ℝ) s := Set.injOn_id _
  have hPdeg : P.degree = r := by rw [degree_eq_natDegree hmon.ne_zero, hdeg]
  have hexact : ∀ p : ℝ[X], p.degree < 2 * r →
      L p = ∑ x ∈ s, L (Lagrange.basis s id x) * p.eval x := by
    intro p hp
    have hdiv := modByMonic_add_div p P
    set t := p %ₘ P
    set d := p /ₘ P
    have htdeg : t.degree < s.card := by
      rw [hsc, ← hPdeg]; exact degree_modByMonic_lt p hmon
    have hddeg : d.degree < r := by
      by_cases hp0 : p = 0
      · simp [d, hp0]
      · have hpn : p.natDegree < 2 * r := by
          rw [degree_eq_natDegree hp0] at hp; exact_mod_cast hp
        calc d.degree ≤ d.natDegree := degree_le_natDegree
          _ = p.natDegree - P.natDegree := by rw [natDegree_divByMonic _ hmon]
          _ < r := by rw [hdeg]; exact_mod_cast (by omega : p.natDegree - r < r)
    have hLp : L p = L t := by
      conv_lhs => rw [← hdiv]
      rw [map_add, horth d hddeg, add_zero]
    have ht := Lagrange.eq_interpolate hinj htdeg
    rw [hLp, ht, Lagrange.interpolate_apply, map_sum]
    apply Finset.sum_congr rfl
    intro x hx
    have hev : t.eval x = p.eval x := by
      conv_rhs => rw [← hdiv]
      rw [eval_add, eval_mul, hroot x hx, zero_mul, add_zero]
    rw [← smul_eq_C_mul, map_smul, smul_eq_mul]
    simp only [id_eq, hev]
    ring
  refine ⟨hsc, hroot, hexact, ?_⟩
  intro x hx
  have hb0 : Lagrange.basis s id x ≠ 0 := Lagrange.basis_ne_zero hinj hx
  have hbdeg : (Lagrange.basis s id x).degree < r := by
    rw [Lagrange.degree_basis hinj hx, hsc]
    have : 0 < r := by rw [← hsc]; exact Finset.card_pos.mpr ⟨x, hx⟩
    exact_mod_cast (by omega : r - 1 < r)
  have hsq : L (Lagrange.basis s id x * Lagrange.basis s id x) = L (Lagrange.basis s id x) := by
    rw [hexact _ ?_]
    · rw [Finset.sum_eq_single x]
      · rw [eval_mul]
        have h1 : (Lagrange.basis s id x).eval (id x) = 1 := Lagrange.eval_basis_self hinj hx
        simp only [id_eq] at h1
        rw [h1]; ring
      · intro y hy hyx
        rw [eval_mul]
        have : (Lagrange.basis s id x).eval (id y) = 0 := Lagrange.eval_basis_of_ne hyx.symm hy
        simp only [id_eq] at this
        rw [this]; ring
      · intro h; exact absurd hx h
    · calc (Lagrange.basis s id x * Lagrange.basis s id x).degree
          ≤ (Lagrange.basis s id x).degree + (Lagrange.basis s id x).degree := degree_mul_le _ _
        _ < 2 * r := by
          rw [Lagrange.degree_basis hinj hx, hsc]
          have : 0 < r := by rw [← hsc]; exact Finset.card_pos.mpr ⟨x, hx⟩
          have h2 : (r - 1) + (r - 1) < 2 * r := by omega
          exact_mod_cast h2
  rw [← hsq]
  exact hpd _ hb0 hbdeg

/-- **Node location.** If `L ((X − c) q²) ≥ 0` for `deg q < r`, every root of `P` is `≥ c`. -/
theorem root_ge {r : ℕ} (hpd : PD L r) {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = r)
    (horth : ∀ q : ℝ[X], q.degree < r → L (P * q) = 0) (c : ℝ)
    (hc : ∀ q : ℝ[X], q.degree < r → 0 ≤ L ((X - C c) * (q * q))) (x : ℝ) (hx : P.eval x = 0) :
    c ≤ x := by
  have hdvd : (X - C x) ∣ P := dvd_iff_isRoot.mpr hx
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hmon.ne_zero hg
  have hgdeg : g.degree < r := by
    have := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero x) hg0, natDegree_X_sub_C, hdeg] at this
    rw [degree_eq_natDegree hg0]; exact_mod_cast (by omega : g.natDegree < r)
  have h1 := hc g hgdeg
  have h2 := hpd g hg0 hgdeg
  have h3 := horth g hgdeg
  have hexp : (X - C c) * (g * g) = P * g + (x - c) • (g * g) := by
    rw [hg, smul_eq_C_mul, C_sub]; ring
  rw [hexp, map_add, h3, zero_add, map_smul, smul_eq_mul] at h1
  by_contra hlt
  simp only [not_le] at hlt
  nlinarith

/-- Strict version. -/
theorem root_gt {r : ℕ} (hpd : PD L r) {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = r)
    (horth : ∀ q : ℝ[X], q.degree < r → L (P * q) = 0) (c : ℝ)
    (hc : ∀ q : ℝ[X], q ≠ 0 → q.degree < r → 0 < L ((X - C c) * (q * q))) (x : ℝ)
    (hx : P.eval x = 0) : c < x := by
  have hdvd : (X - C x) ∣ P := dvd_iff_isRoot.mpr hx
  obtain ⟨g, hg⟩ := hdvd
  have hg0 : g ≠ 0 := by rintro rfl; rw [mul_zero] at hg; exact hmon.ne_zero hg
  have hgdeg : g.degree < r := by
    have := congrArg natDegree hg
    rw [natDegree_mul (X_sub_C_ne_zero x) hg0, natDegree_X_sub_C, hdeg] at this
    rw [degree_eq_natDegree hg0]; exact_mod_cast (by omega : g.natDegree < r)
  have h1 := hc g hg0 hgdeg
  have h2 := hpd g hg0 hgdeg
  have h3 := horth g hgdeg
  have hexp : (X - C c) * (g * g) = P * g + (x - c) • (g * g) := by
    rw [hg, smul_eq_C_mul, C_sub]; ring
  rw [hexp, map_add, h3, zero_add, map_smul, smul_eq_mul] at h1
  by_contra hlt
  simp only [not_lt] at hlt
  nlinarith

end Erdos10.E2.Quadrature