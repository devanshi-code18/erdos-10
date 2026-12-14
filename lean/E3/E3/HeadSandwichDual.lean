import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# Finite linear duality for the head sandwich

The strict-error version below follows from finite-dimensional Hahn–Banach separation,
so linear programming duality is not an external hypothesis.
-/

namespace E3.HeadSandwich

open Finset

/-- Finite expectation with a specified law. -/
noncomputable def expectation {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) : ℝ :=
  ∑ x, μ x * f x

lemma expectation_add {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) :
    expectation μ (fun x => f x + g x) = expectation μ f + expectation μ g := by
  simp [expectation, mul_add, sum_add_distrib]

lemma expectation_sub {Ω : Type*} [Fintype Ω] (μ f g : Ω → ℝ) :
    expectation μ (fun x => f x - g x) = expectation μ f - expectation μ g := by
  simp [expectation, mul_sub, sum_sub_distrib]

lemma expectation_mono {Ω : Type*} [Fintype Ω] {μ f g : Ω → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (h : ∀ x, f x ≤ g x) : expectation μ f ≤ expectation μ g :=
  sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (hμ x)

/-- An affine expression in a fixed finite family of test functions. -/
noncomputable def affineTest {Ω ι : Type*} [Fintype ι] (g : ι → Ω → ℝ) (d : ℝ) (c : ι → ℝ)
    (x : Ω) : ℝ := d + ∑ i, c i * g i x

/-- Finite one-sided duality: if all matching laws have expectation strictly above `b`,
there is an affine minorant in the tested functions whose reference expectation is above `b`. -/
theorem affineMinorant_of_matching {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (g : ι → Ω → ℝ) (f μ : Ω → ℝ) (b : ℝ) (hμ : μ ∈ stdSimplex ℝ Ω)
    (hbound : ∀ ν ∈ stdSimplex ℝ Ω,
      (∀ i, expectation ν (g i) = expectation μ (g i)) → b < expectation ν f) :
    ∃ d c, (∀ x, affineTest g d c x ≤ f x) ∧ b < expectation μ (affineTest g d c) := by
  classical
  let A : (Ω → ℝ) →ₗ[ℝ] (ι → ℝ) × ℝ :=
    { toFun := fun ν => (fun i => expectation ν (g i), expectation ν f)
      map_add' := by
        intro ν ν'
        apply Prod.ext
        · funext i; simp only [expectation, Pi.add_apply, add_mul, sum_add_distrib, Prod.fst_add]
        · simp only [expectation, Pi.add_apply, add_mul, sum_add_distrib, Prod.snd_add]
      map_smul' := by
        intro z ν
        apply Prod.ext
        · funext i
          change (∑ x, (z * ν x) * g i x) = z * ∑ x, ν x * g i x
          simp only [mul_assoc, mul_sum]
        · change (∑ x, (z * ν x) * f x) = z * ∑ x, ν x * f x
          simp only [mul_assoc, mul_sum] }
  let m : ι → ℝ := fun i => expectation μ (g i)
  let C : Set ((ι → ℝ) × ℝ) := A '' stdSimplex ℝ Ω
  have hconv : Convex ℝ C := (convex_stdSimplex ℝ Ω).linear_image A
  have hclosed : IsClosed C := ((isCompact_stdSimplex ℝ Ω).image A.continuous_of_finiteDimensional).isClosed
  have hnot : (m, b) ∉ C := by
    rintro ⟨ν, hν, he⟩
    have h₁ : ∀ i, expectation ν (g i) = expectation μ (g i) :=
      fun i => congrFun (congrArg Prod.fst he) i
    have h₂ : expectation ν f = b := congrArg Prod.snd he
    exact (hbound ν hν h₁).ne h₂.symm
  obtain ⟨l, u, hsep, hC⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  have href : l (m, b) < l (m, expectation μ f) :=
    hsep.trans (hC _ ⟨μ, hμ, rfl⟩)
  let v : ℝ := l (0, 1)
  have hsplit (x : ι → ℝ) (s : ℝ) : l (x, s) = l (x, 0) + s * v := by
    have he : (x, s) = (x, (0 : ℝ)) + s • ((0 : ι → ℝ), (1 : ℝ)) := by simp
    conv_lhs => rw [he]
    simp only [map_add, map_smul, smul_eq_mul, v]
  rw [hsplit m b, hsplit m (expectation μ f)] at href
  have hdiff : b < expectation μ f := hbound μ hμ (fun _ => rfl)
  have hv : 0 < v := by
    by_contra! hv
    have := mul_le_mul_of_nonpos_right hdiff.le hv
    linarith
  have hlin (x : ι → ℝ) : l (x, 0) = ∑ i, x i * l (Pi.single i (1 : ℝ), 0) := by
    have he : (x, (0 : ℝ)) = ∑ i, x i • (Pi.single i (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · funext i
        simp only [Prod.fst_sum, Prod.fst_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · simp [Prod.snd_sum, Prod.snd_smul]
    conv_lhs => rw [he]
    simp only [map_sum, map_smul, smul_eq_mul]
  let d : ℝ := u / v
  let c (i : ι) : ℝ := -(l (Pi.single i (1 : ℝ), 0)) / v
  have htest (x : Ω) : affineTest g d c x = (u - l ((fun i => g i x), 0)) / v := by
    rw [hlin, sub_div, Finset.sum_div]
    simp only [affineTest, d, c, sub_eq_add_neg, ← sum_neg_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  have hminor (x : Ω) : affineTest g d c x ≤ f x := by
    have hx : ((fun i => g i x), f x) ∈ C := by
      refine ⟨Pi.single x 1, single_mem_stdSimplex ℝ x, ?_⟩
      change ((fun i => expectation (Pi.single x 1) (g i)), expectation (Pi.single x 1) f) = _
      simp only [expectation, Pi.single_apply]
      have hsingle (f' : Ω → ℝ) : ∑ y : Ω, (if y = x then 1 else 0) * f' y = f' x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hi; simp [hi]
        · simp
      simp [hsingle]
    have hh := hC _ hx
    rw [hsplit] at hh
    rw [htest, div_le_iff₀ hv]
    linarith
  have hμsum : ∑ x, μ x = 1 := hμ.2
  have hmean : expectation μ (affineTest g d c) = (u - l (m, 0)) / v := by
    unfold expectation
    simp_rw [htest, ← mul_div_assoc]
    rw [← Finset.sum_div]
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    rw [← Finset.sum_mul, hμsum, one_mul]
    congr 1
    have he : (m, (0 : ℝ)) = ∑ x, μ x • ((fun i => g i x), (0 : ℝ)) := by
      apply Prod.ext
      · funext i; simp [m, expectation, Finset.sum_apply, Prod.fst_sum]
      · simp [Prod.snd_sum]
    conv_rhs => rw [he]
    simp only [map_sum, map_smul, smul_eq_mul]
  refine ⟨d, c, hminor, ?_⟩
  rw [hmean, lt_div_iff₀ hv]
  rw [hsplit] at hsep
  linarith

end E3.HeadSandwich
