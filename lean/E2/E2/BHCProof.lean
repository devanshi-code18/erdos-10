import E2.BlocksCount

/-!
# Bretagnolle–Huber–Carol from Hoeffding (proof of the `BHC` input of Theorem 10.22)

`hoeffding_count`: for `f : Ω → ℝ` with values in an interval of length `1` and `Σ_u f u = 0`,
`#{x ∈ Ω^n : Σ_i f(x_i) ≥ ε} ≤ |Ω|^n e^{−2ε²/n}` (Mathlib's Hoeffding inequality
`measure_sum_ge_le_of_iIndepFun` with Hoeffding's lemma, under the uniform product measure).
`bhc_proof : BHC`: if the empirical law is `τ`-far from uniform in `ℓ¹`, the set `A` of
over-represented values has `Σ_i (1_{x_i ∈ A} − |A|/K) ≥ nτ/2`; a union bound over the `2^K` sets `A`.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace Erdos10.E2.BlocksCount

section Hoeffding

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [MeasurableSpace Ω]
  [DiscreteMeasurableSpace Ω]

/-- The uniform probability measure. -/
noncomputable def unif (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  ((Fintype.card Ω : ℝ≥0∞)⁻¹) • Measure.count

instance : IsProbabilityMeasure (unif Ω) := by
  constructor
  rw [unif, Measure.smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset,
    Finset.card_univ]
  exact ENNReal.inv_mul_cancel (by simp [Fintype.card_ne_zero]) (ENNReal.natCast_ne_top _)

theorem unif_singleton (u : Ω) : unif Ω {u} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [unif, Measure.smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]

theorem pi_singleton (n : ℕ) (x : Fin n → Ω) :
    Measure.pi (fun _ : Fin n => unif Ω) {x} = ((Fintype.card Ω : ℝ≥0∞)⁻¹) ^ n := by
  rw [← Set.univ_pi_singleton, Measure.pi_pi]
  simp [unif_singleton]

theorem pi_real (n : ℕ) (S : Finset (Fin n → Ω)) :
    (Measure.pi (fun _ : Fin n => unif Ω)).real (S : Set (Fin n → Ω)) =
      S.card / (Fintype.card Ω : ℝ) ^ n := by
  rw [measureReal_def, ← sum_measure_singleton]
  simp only [pi_singleton, Finset.sum_const, nsmul_eq_mul]
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp [div_eq_mul_inv]

/-- **Hoeffding, counting form.** -/
theorem hoeffding_count (f : Ω → ℝ) (a : ℝ) (hf : ∀ u, a ≤ f u ∧ f u ≤ a + 1)
    (hsum : ∑ u, f u = 0) (n : ℕ) (hn : 0 < n) (ε : ℝ) (hε : 0 ≤ ε) :
    ((univ.filter fun x : Fin n → Ω => ε ≤ ∑ i, f (x i)).card : ℝ) ≤
      (Fintype.card Ω : ℝ) ^ n * Real.exp (-(2 * ε ^ 2 / n)) := by
  set μ := Measure.pi (fun _ : Fin n => unif Ω)
  have hind : iIndepFun (fun i (x : Fin n → Ω) => f (x i)) μ :=
    iIndepFun_pi (X := fun _ => f) (fun _ => (Measurable.of_discrete).aemeasurable)
  have hmean : ∫ u, f u ∂(unif Ω) = 0 := by
    rw [integral_fintype Integrable.of_finite]
    simp only [measureReal_def, unif_singleton, smul_eq_mul]
    rw [← Finset.mul_sum, hsum, mul_zero]
  have hsub : ∀ i ∈ (univ : Finset (Fin n)),
      HasSubgaussianMGF (fun x : Fin n → Ω => f (x i)) ((‖(a + 1) - a‖₊ / 2) ^ 2) μ := by
    intro i _
    apply hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    · exact (Measurable.of_discrete).aemeasurable
    · exact ae_of_all _ (fun x => ⟨(hf (x i)).1, (hf (x i)).2⟩)
    · have hmp := measurePreserving_eval (fun _ : Fin n => unif Ω) i
      have := integral_map (μ := μ) (φ := Function.eval i) (f := f)
        (measurable_pi_apply i).aemeasurable (Measurable.of_discrete).aestronglyMeasurable
      rw [hmp.map_eq] at this
      simp only [Function.comp_def, Function.eval] at this
      rw [← this, hmean]
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsub hε
  have hc : (‖(a + 1) - a‖₊ / 2 : ℝ≥0) ^ 2 = 1 / 4 := by
    have : ‖(a + 1) - a‖₊ = 1 := by simp
    rw [this]; norm_num
  rw [show {ω : Fin n → Ω | ε ≤ ∑ i ∈ univ, f (ω i)} =
    ((univ.filter fun x : Fin n → Ω => ε ≤ ∑ i, f (x i) : Finset _) : Set _) by ext; simp,
    pi_real] at h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hc] at h
  have hK : (0 : ℝ) < (Fintype.card Ω : ℝ) ^ n := by positivity
  rw [div_le_iff₀ hK] at h
  have e : -ε ^ 2 / (2 * ((n : ℝ≥0) * (1 / 4) : ℝ≥0)) = -(2 * ε ^ 2 / n) := by
    push_cast
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  rw [e] at h
  linarith

end Hoeffding

/-- **The Bretagnolle–Huber–Carol inequality holds** (so `count_S`, `count_asymp` are unconditional). -/
theorem bhc_proof : BHC := by
  intro Ω _ _ n hn τ hτ
  letI : MeasurableSpace Ω := ⊤
  by_cases hΩ : Nonempty Ω
  swap
  · have hE : IsEmpty Ω := not_nonempty_iff.mp hΩ
    have : (univ.filter fun x : Fin n → Ω =>
        τ ≤ ∑ u : Ω, |((univ.filter fun i => x i = u).card : ℝ) / n - 1 / Fintype.card Ω|) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x
      exact (hE.false (x ⟨0, hn⟩)).elim
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity
  set K := Fintype.card Ω with hKdef
  have hK : (0 : ℝ) < K := by exact_mod_cast Fintype.card_pos
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set cnt : (Fin n → Ω) → Ω → ℝ := fun x u => ((univ.filter fun i => x i = u).card : ℝ)
  set fA : Finset Ω → Ω → ℝ := fun A u => (if u ∈ A then 1 else 0) - (A.card : ℝ) / K
  -- the sum of the counts is `n`
  have hcnt : ∀ x, ∑ u, cnt x u = n := by
    intro x
    have := (Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => x i) (s := univ) (t := univ)
      (fun _ _ => Finset.mem_univ _)).symm
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [cnt]
    exact_mod_cast this
  -- far from uniform ⟹ some `A` has a large excess
  have key : ∀ x, τ ≤ ∑ u, |cnt x u / n - 1 / K| →
      n * τ / 2 ≤ ∑ i, fA (univ.filter fun u => 1 / K < cnt x u / n) (x i) := by
    intro x hx
    set g : Ω → ℝ := fun u => cnt x u / n - 1 / K
    set A := univ.filter fun u => 1 / K < cnt x u / n
    have hg0 : ∑ u, g u = 0 := by
      simp only [g, Finset.sum_sub_distrib, ← Finset.sum_div, hcnt, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    have habs : ∑ u, |g u| = 2 * ∑ u ∈ A, g u := by
      have h1 : ∑ u, |g u| = ∑ u ∈ A, g u - ∑ u ∈ univ.filter (fun u => ¬ (1 / K < cnt x u / n)), g u := by
        rw [← Finset.sum_filter_add_sum_filter_not univ (fun u => 1 / K < cnt x u / n)]
        congr 1
        · apply Finset.sum_congr rfl; intro u hu
          simp only [mem_filter, mem_univ, true_and] at hu
          exact abs_of_pos (by simp only [g]; linarith)
        · rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro u hu
          simp only [mem_filter, mem_univ, true_and, not_lt] at hu
          exact abs_of_nonpos (by simp only [g]; linarith)
      have h2 : ∑ u ∈ A, g u + ∑ u ∈ univ.filter (fun u => ¬ (1 / K < cnt x u / n)), g u = 0 := by
        rw [Finset.sum_filter_add_sum_filter_not]; exact hg0
      linarith
    have hsumA : ∑ i, fA A (x i) = n * ∑ u ∈ A, g u := by
      simp only [fA, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hc : ∑ i : Fin n, (if x i ∈ A then (1 : ℝ) else 0) = ∑ u ∈ A, cnt x u := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        simp only [cnt]
        have := Finset.card_eq_sum_card_fiberwise (f := fun i : Fin n => x i)
          (s := univ.filter fun i => x i ∈ A) (t := A) (fun i hi => by simpa using hi)
        rw [this]; push_cast
        apply Finset.sum_congr rfl
        intro u hu
        congr 1
        congr 1
        ext i; simp only [mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨_, h⟩; exact h
        · intro h; exact ⟨h ▸ hu, h⟩
      rw [hc]
      simp only [g, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div]
      field_simp
    rw [hsumA]
    have : τ ≤ 2 * ∑ u ∈ A, g u := by rw [← habs]; exact hx
    nlinarith
  -- union bound over the `2^K` sets `A`
  have hsub : (univ.filter fun x : Fin n → Ω => τ ≤ ∑ u, |cnt x u / n - 1 / K|) ⊆
      (univ : Finset (Finset Ω)).biUnion (fun A => univ.filter fun x : Fin n → Ω =>
        n * τ / 2 ≤ ∑ i, fA A (x i)) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and] at hx
    simp only [mem_biUnion, mem_univ, true_and, mem_filter]
    exact ⟨_, key x hx⟩
  have hA : ∀ A : Finset Ω, ((univ.filter fun x : Fin n → Ω => n * τ / 2 ≤ ∑ i, fA A (x i)).card : ℝ) ≤
      (K : ℝ) ^ n * Real.exp (-(n * τ ^ 2 / 2)) := by
    intro A
    have hAK : (A.card : ℝ) ≤ K := by exact_mod_cast Finset.card_le_univ A
    have := hoeffding_count (fA A) (-((A.card : ℝ) / K)) (fun u => by
        simp only [fA]
        have h0 : 0 ≤ (A.card : ℝ) / K := by positivity
        have h1 : (A.card : ℝ) / K ≤ 1 := by rw [div_le_one hK]; exact hAK
        split_ifs <;> constructor <;> linarith)
      (by
        simp only [fA, Finset.sum_sub_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← hKdef]
        field_simp
        ring)
      n hn (n * τ / 2) (by positivity)
    have e : 2 * (n * τ / 2) ^ 2 / n = n * τ ^ 2 / 2 := by field_simp
    rw [e] at this
    exact this
  calc ((univ.filter fun x : Fin n → Ω => τ ≤ ∑ u, |cnt x u / n - 1 / K|).card : ℝ)
      ≤ (((univ : Finset (Finset Ω)).biUnion (fun A => univ.filter fun x : Fin n → Ω =>
          n * τ / 2 ≤ ∑ i, fA A (x i))).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ A : Finset Ω, ((univ.filter fun x : Fin n → Ω => n * τ / 2 ≤ ∑ i, fA A (x i)).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _A : Finset Ω, (K : ℝ) ^ n * Real.exp (-(n * τ ^ 2 / 2)) := Finset.sum_le_sum (fun A _ => hA A)
    _ = (K : ℝ) ^ n * 2 ^ K * Real.exp (-(n * τ ^ 2 / 2)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast; ring

end Erdos10.E2.BlocksCount
