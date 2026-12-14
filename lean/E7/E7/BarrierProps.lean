import Mathlib

/-!
# E7 / Section 10 rank-one and rank-two identity families: exact statements (named Props)

Stated exactly here; proved in E7/Parallelogram.lean, E7/Trapezoid.lean and E7/Identity.lean (see THEOREMS.md).
* `IdentityProp` — Theorem `thm:barriers-identity` (irreducibility part): for `k ≥ 2`, `n ≠ 0`, `w ∈ ℤ^k` and an
  integer `k × r` matrix `M` of rank `k`, `F = n − Σ_i 2^{w_i} y^{M_i}` is irreducible in `ℂ[y^{±1}]`
  (`AddMonoidAlgebra ℂ (Fin r → ℤ)`; `Irreducible` = irreducible up to units).
* `ParallelogramProp` — Proposition `prop:barriers-parallelogram`.
* `TrapezoidProp` — Proposition `prop:barriers-trapezoid`, with the trapezoid given by its cyclic vertex order
  `q₀q₁q₂q₃` (convex, `q₀q₁ ∥ q₃q₂`, `q₁q₂ ∦ q₀q₃`) and the edge binomials written along the common primitive
  direction of the parallel edges.
-/

open AddMonoidAlgebra

namespace E7.BarrierProps

/-- the Laurent ring `ℂ[y₁^{±1}, …, y_r^{±1}]` -/
abbrev Laurent (r : ℕ) := AddMonoidAlgebra ℂ (Fin r → ℤ)

/-- `F = n − Σ_i 2^{w_i} y^{M_i}` -/
noncomputable def idF {k r : ℕ} (n : ℤ) (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ) : Laurent r :=
  single 0 (n : ℂ) - ∑ i, single (M i) ((2 : ℂ) ^ (w i))

/-- **Theorem `thm:barriers-identity`** (irreducibility) -/
def IdentityProp : Prop :=
  ∀ (k r : ℕ), 2 ≤ k → ∀ (n : ℤ), n ≠ 0 → ∀ (w : Fin k → ℤ) (M : Matrix (Fin k) (Fin r) ℤ),
    (M.map (Int.cast : ℤ → ℚ)).rank = k → Irreducible (idF n w M)

/-- **Proposition `prop:barriers-parallelogram`** -/
def ParallelogramProp : Prop :=
  ∀ (m₁ m₂ : Fin 2 → ℤ), m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0 ≠ 0 →
    ∀ (a₁ a₂ a₃ n : ℕ), 1 ≤ n →
      Irreducible (single 0 (n : ℂ) - single m₁ ((2 : ℂ) ^ a₁) - single m₂ ((2 : ℂ) ^ a₂) -
        single (m₁ + m₂) ((2 : ℂ) ^ a₃) : Laurent 2)

/-- cross product in `ℤ²` -/
def cross (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- `q₀q₁q₂q₃` is a convex quadrilateral (vertices in cyclic order) with `q₀q₁ ∥ q₃q₂` and `q₁q₂ ∦ q₀q₃` -/
def IsTrapezoid (q : Fin 4 → (Fin 2 → ℤ)) : Prop :=
  (let e : Fin 4 → (Fin 2 → ℤ) := fun i => q (i + 1) - q i
   (∀ i, 0 < cross (e i) (e (i + 1))) ∨ (∀ i, cross (e i) (e (i + 1)) < 0)) ∧
  cross (q 1 - q 0) (q 2 - q 3) = 0 ∧ cross (q 2 - q 1) (q 3 - q 0) ≠ 0

/-- lattice length of `v` (gcd of the coordinates) -/
def latLen (v : Fin 2 → ℤ) : ℕ := Int.gcd (v 0) (v 1)

/-- **Proposition `prop:barriers-trapezoid`**: `P = n − c₁Y^{m₁} − c₂Y^{m₂} − c₃Y^{m₃}` (`c_i = 2^{a_i}`, `n ≥ 1`)
whose Newton polygon is the trapezoid `q₀q₁q₂q₃` (a cyclic order of `{0, m₁, m₂, m₃}`) with parallel edges
`q₀q₁ ∥ q₃q₂` is reducible iff the edge binomials `A(t) = coef(q₀) + coef(q₁) t^{ℓ(q₁−q₀)}` and
`B(t) = coef(q₃) + coef(q₂) t^{ℓ(q₂−q₃)}` have a common complex root; and then `n` is a power of `2`. -/
def TrapezoidProp : Prop :=
  ∀ (m : Fin 3 → (Fin 2 → ℤ)) (a : Fin 3 → ℕ) (n : ℕ), 1 ≤ n →
    ∀ (σ : Equiv.Perm (Fin 4)),
      let pts : Fin 4 → (Fin 2 → ℤ) := ![0, m 0, m 1, m 2]
      let coef : Fin 4 → ℂ := ![(n : ℂ), -(2 : ℂ) ^ a 0, -(2 : ℂ) ^ a 1, -(2 : ℂ) ^ a 2]
      let q := fun i => pts (σ i)
      let c := fun i => coef (σ i)
      IsTrapezoid q →
        let P : Laurent 2 := single 0 (n : ℂ) - single (m 0) ((2 : ℂ) ^ a 0) - single (m 1) ((2 : ℂ) ^ a 1) -
          single (m 2) ((2 : ℂ) ^ a 2)
        ((¬ Irreducible P) ↔
          ∃ ζ : ℂ, c 0 + c 1 * ζ ^ latLen (q 1 - q 0) = 0 ∧ c 3 + c 2 * ζ ^ latLen (q 2 - q 3) = 0) ∧
        ((∃ ζ : ℂ, c 0 + c 1 * ζ ^ latLen (q 1 - q 0) = 0 ∧ c 3 + c 2 * ζ ^ latLen (q 2 - q 3) = 0) →
          ∃ e : ℕ, n = 2 ^ e)

end E7.BarrierProps
