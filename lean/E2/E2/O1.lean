import Mathlib

/-!
# Paper v22, Proposition 10.23 `prop:barriers-O1`: the absolute-value Fourier route fails for
# concentrated moduli

For a finite set `A ⊆ ℤ/f` with `|A| = T` put `Â(v) = T⁻¹ Σ_{g ∈ A} e(g v / f)` (here
`e(g v / f) = ZMod.stdAddChar (g * v)`). Then
* `Σ_v |Â(v)|^{2r} = f E_r(A) / T^{2r}`, where `E_r(A)` counts the solutions of
  `x₁ + ⋯ + x_r = y₁ + ⋯ + y_r` in `A` (`sum_norm_pow_eq`);
* `E_r(A) ≥ r! (T)_r` (permutation solutions; `energy_ge`);
* hence `Σ_{v ≠ 0} |Â(v)|^{2r} ≥ f r! (T)_r / T^{2r} − 1` (`fourier_moment_lower`).
The paper states this for a subgroup `G ≤ (ℤ/f)^*`; it holds for every nonempty subset, and the
subgroup statement is `prop_O1`. All proofs are kernel proofs (no `native_decide`).
-/
namespace Erdos10.E2.O1

open Finset ZMod

variable {f : ℕ} [NeZero f]

/-- The normalised Fourier transform of the indicator of `A`: `T⁻¹ Σ_{g∈A} e(gv/f)`. -/
noncomputable def hat (A : Finset (ZMod f)) (v : ZMod f) : ℂ :=
  (A.card : ℂ)⁻¹ * ∑ g ∈ A, stdAddChar (g * v)

/-- The additive energy `E_r(A)`: solutions of `x₁+⋯+x_r = y₁+⋯+y_r` with all entries in `A`. -/
def energy (A : Finset (ZMod f)) (r : ℕ) : ℕ :=
  ((Fintype.piFinset fun _ : Fin r => A) ×ˢ (Fintype.piFinset fun _ : Fin r => A)).filter
    (fun p => ∑ i, p.1 i = ∑ i, p.2 i) |>.card

omit [NeZero f] in
theorem char_sum {ι : Type*} (ψ : AddChar (ZMod f) ℂ) (s : Finset ι) (g : ι → ZMod f) :
    ψ (∑ i ∈ s, g i) = ∏ i ∈ s, ψ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

theorem pow_sum_char (A : Finset (ZMod f)) (r : ℕ) (v : ZMod f) :
    (∑ g ∈ A, (stdAddChar (g * v) : ℂ)) ^ r =
      ∑ x ∈ Fintype.piFinset (fun _ : Fin r => A), (stdAddChar ((∑ i, x i) * v) : ℂ) := by
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_mul, char_sum]

theorem conj_sum_char (A : Finset (ZMod f)) (v : ZMod f) :
    (starRingEnd ℂ) (∑ g ∈ A, (stdAddChar (g * v) : ℂ)) = ∑ g ∈ A, (stdAddChar (g * (-v)) : ℂ) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro g _
  rw [mul_neg, AddChar.map_neg_eq_conj]

theorem orth (t : ZMod f) :
    ∑ v : ZMod f, (stdAddChar (v * t) : ℂ) = if t = 0 then (f : ℂ) else 0 := by
  rw [AddChar.sum_mulShift t (ZMod.isPrimitive_stdAddChar f)]
  simp

/-- `Σ_v |Σ_{g∈A} e(gv/f)|^{2r} = f · E_r(A)` (unnormalised, in product form). -/
theorem sum_pow_mul_conj (A : Finset (ZMod f)) (r : ℕ) :
    ∑ v : ZMod f, (∑ g ∈ A, (stdAddChar (g * v) : ℂ)) ^ r *
        ((starRingEnd ℂ) (∑ g ∈ A, (stdAddChar (g * v) : ℂ))) ^ r =
      (f : ℂ) * energy A r := by
  set P := Fintype.piFinset (fun _ : Fin r => A)
  have h1 : ∀ v : ZMod f,
      (∑ g ∈ A, (stdAddChar (g * v) : ℂ)) ^ r *
          ((starRingEnd ℂ) (∑ g ∈ A, (stdAddChar (g * v) : ℂ))) ^ r =
        ∑ p ∈ P ×ˢ P, (stdAddChar (v * ((∑ i, p.1 i) - ∑ i, p.2 i)) : ℂ) := by
    intro v
    rw [conj_sum_char, pow_sum_char, pow_sum_char, Finset.sum_mul_sum, ← Finset.sum_product']
    apply Finset.sum_congr rfl
    intro p _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  simp_rw [orth, sub_eq_zero]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, energy]
  ring

theorem norm_pow_eq (z : ℂ) (r : ℕ) :
    (((‖z‖ ^ (2 * r) : ℝ)) : ℂ) = z ^ r * (starRingEnd ℂ z) ^ r := by
  rw [← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]
  push_cast
  ring

/-- `Σ_v |Â(v)|^{2r} = f E_r(A) / T^{2r}`. -/
theorem sum_norm_pow_eq (A : Finset (ZMod f)) (r : ℕ) :
    ∑ v : ZMod f, ‖hat A v‖ ^ (2 * r) = (f : ℝ) * energy A r / (A.card : ℝ) ^ (2 * r) := by
  apply Complex.ofReal_injective
  have h : ∀ v : ZMod f, (((‖hat A v‖ ^ (2 * r) : ℝ)) : ℂ) =
      ((A.card : ℂ)⁻¹) ^ (2 * r) *
        ((∑ g ∈ A, (stdAddChar (g * v) : ℂ)) ^ r *
          ((starRingEnd ℂ) (∑ g ∈ A, (stdAddChar (g * v) : ℂ))) ^ r) := by
    intro v
    rw [norm_pow_eq, hat, map_mul, map_inv₀, map_natCast]
    ring
  rw [Complex.ofReal_sum]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_pow_mul_conj]
  push_cast
  rw [inv_pow]
  ring

omit [NeZero f] in
/-- Permutation solutions: `E_r(A) ≥ r! · (T)_r`. -/
theorem energy_ge (A : Finset (ZMod f)) (r : ℕ) :
    r.factorial * A.card.descFactorial r ≤ energy A r := by
  classical
  let Φ : (Fin r ↪ A) × Equiv.Perm (Fin r) → (Fin r → ZMod f) × (Fin r → ZMod f) :=
    fun q => (fun i => (q.1 i : ZMod f), fun i => (q.1 (q.2 i) : ZMod f))
  have hcard : Fintype.card ((Fin r ↪ A) × Equiv.Perm (Fin r)) =
      A.card.descFactorial r * r.factorial := by
    rw [Fintype.card_prod, Fintype.card_embedding_eq, Fintype.card_perm]
    simp
  rw [mul_comm, ← hcard, ← Finset.card_univ]
  unfold energy
  apply Finset.card_le_card_of_injOn Φ
  · intro q _
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_product,
      Fintype.mem_piFinset, Φ]
    refine ⟨⟨fun i => (q.1 i).2, fun i => (q.1 (q.2 i)).2⟩, ?_⟩
    exact (Equiv.sum_comp q.2 (fun i => (q.1 i : ZMod f))).symm
  · intro q _ q' _ hq
    simp only [Φ, Prod.mk.injEq] at hq
    obtain ⟨h1, h2⟩ := hq
    have he : q.1 = q'.1 := by
      ext i
      exact congrArg Subtype.val (Subtype.ext (congrFun h1 i))
    refine Prod.ext he ?_
    ext i
    have := congrFun h2 i
    rw [he] at this
    exact congrArg Fin.val (q'.1.injective (Subtype.ext this))

/-- **Moment lower bound.** For nonempty `A ⊆ ℤ/f` with `|A| = T`:
`Σ_{v ≠ 0} |Â(v)|^{2r} ≥ f · r! · (T)_r / T^{2r} − 1`. -/
theorem fourier_moment_lower (A : Finset (ZMod f)) (hA : A.Nonempty) (r : ℕ) :
    (f : ℝ) * r.factorial * A.card.descFactorial r / (A.card : ℝ) ^ (2 * r) - 1 ≤
      ∑ v ∈ univ.filter (fun v : ZMod f => v ≠ 0), ‖hat A v‖ ^ (2 * r) := by
  have h0 : hat A 0 = 1 := by
    have hT' : (A.card : ℂ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    simp only [hat, mul_zero, AddChar.map_zero_eq_one, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hT'
  have hsplit := Finset.sum_filter_add_sum_filter_not (univ : Finset (ZMod f))
    (fun v : ZMod f => v ≠ 0) (fun v => ‖hat A v‖ ^ (2 * r))
  have hz : univ.filter (fun v : ZMod f => ¬ v ≠ 0) = {0} := by ext v; simp
  rw [hz, Finset.sum_singleton, h0, norm_one, one_pow, sum_norm_pow_eq] at hsplit
  have hE : (r.factorial * A.card.descFactorial r : ℝ) ≤ energy A r := by
    exact_mod_cast energy_ge A r
  have hpos : (0 : ℝ) < (A.card : ℝ) ^ (2 * r) := by
    have : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    positivity
  have : (f : ℝ) * r.factorial * A.card.descFactorial r / (A.card : ℝ) ^ (2 * r) ≤
      (f : ℝ) * energy A r / (A.card : ℝ) ^ (2 * r) := by
    apply div_le_div_of_nonneg_right _ hpos.le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  linarith

/-- **Proposition O1 (paper form).** Let `G ≤ (ℤ/f)^*` with `|G| = T` and `R = 2r`. Then
`Σ_{v ≠ 0} |Ĝ(v)|^R ≥ f · r! · (T)_r / T^{2r} − 1`, where `Ĝ = hat A` for `A` the image of `G`
in `ℤ/f` (which has `|A| = T`). -/
theorem prop_O1 (G : Subgroup (ZMod f)ˣ) [Fintype G] (r : ℕ) :
    let A : Finset (ZMod f) :=
      (Finset.univ : Finset G).image (fun g : G => ((g : (ZMod f)ˣ) : ZMod f))
    A.card = Fintype.card G ∧
    (f : ℝ) * r.factorial * (Fintype.card G).descFactorial r / (Fintype.card G : ℝ) ^ (2 * r)
        - 1 ≤ ∑ v ∈ univ.filter (fun v : ZMod f => v ≠ 0), ‖hat A v‖ ^ (2 * r) := by
  intro A
  have hcard : A.card = Fintype.card G := by
    rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (Units.ext h)),
      Finset.card_univ]
  refine ⟨hcard, ?_⟩
  have hne : A.Nonempty :=
    ⟨((1 : G) : (ZMod f)ˣ), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  have := fourier_moment_lower A hne r
  rwa [hcard] at this

omit [NeZero f] in
/-- `(T)_r ≥ T^r (1 − r²/T)` for `T > 0`. -/
theorem descFactorial_ge (T r : ℕ) (hT : 0 < T) :
    (T : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / T) ≤ T.descFactorial r := by
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  induction r with
  | zero => simp
  | succ r ih =>
    have e1 : (T : ℝ) ^ (r + 1) * (1 - ((r + 1 : ℕ) : ℝ) ^ 2 / T) =
        (T : ℝ) ^ r * (T - ((r : ℝ) + 1) ^ 2) := by
      push_cast
      field_simp
      ring
    rw [e1, Nat.descFactorial_succ]
    by_cases hrT : r < T
    · rw [Nat.cast_mul, Nat.cast_sub hrT.le]
      have hpos : (0 : ℝ) < (T : ℝ) - r := by
        have : (r : ℝ) < T := by exact_mod_cast hrT
        linarith
      have step : (T : ℝ) ^ r * (T - ((r : ℝ) + 1) ^ 2) ≤
          (T : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / T) * (T - r) := by
        have e2 : (T : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / T) * (T - r) -
            (T : ℝ) ^ r * (T - ((r : ℝ) + 1) ^ 2) =
            (T : ℝ) ^ r * ((r : ℝ) + 1 + (r : ℝ) ^ 3 / T) := by
          field_simp
          ring
        have : 0 ≤ (T : ℝ) ^ r * ((r : ℝ) + 1 + (r : ℝ) ^ 3 / T) := by positivity
        linarith
      calc (T : ℝ) ^ r * (T - ((r : ℝ) + 1) ^ 2)
          ≤ (T : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / T) * (T - r) := step
        _ ≤ (T - r) * (T.descFactorial r : ℝ) := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left ih hpos.le
    · rw [not_lt] at hrT
      have hz : T - r = 0 := Nat.sub_eq_zero_of_le hrT
      rw [hz, zero_mul, Nat.cast_zero]
      have : (T : ℝ) ≤ r := by exact_mod_cast hrT
      have h2 : (T : ℝ) - ((r : ℝ) + 1) ^ 2 ≤ 0 := by nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h2

/-- **Consequence in Proposition O1.** If `r² < T` and `f > C T^r / (r! (1 − r²/T))`, then
`Σ_{v ≠ 0} |Â(v)|^{2r} > C − 1`; so the absolute-value bound
`|Pr(f ∣ m) − 1/f| ≤ f⁻¹ Σ_{v≠0} |Â(v)|^R` cannot give `Pr(f ∣ m) ≤ C/f`. -/
theorem route_fails (A : Finset (ZMod f)) (hA : A.Nonempty) (r : ℕ) (C : ℝ)
    (hr : (r : ℝ) ^ 2 < A.card)
    (hf : C * (A.card : ℝ) ^ r / (r.factorial * (1 - (r : ℝ) ^ 2 / A.card)) < f) :
    C - 1 < ∑ v ∈ univ.filter (fun v : ZMod f => v ≠ 0), ‖hat A v‖ ^ (2 * r) := by
  have hT : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hq : 0 < 1 - (r : ℝ) ^ 2 / A.card := by
    rw [sub_pos, div_lt_one hT]; exact hr
  have hfac : (0 : ℝ) < r.factorial := by exact_mod_cast r.factorial_pos
  have hden : 0 < (r.factorial : ℝ) * (1 - (r : ℝ) ^ 2 / A.card) := mul_pos hfac hq
  have hlow := fourier_moment_lower A hA r
  have hdesc := descFactorial_ge A.card r hA.card_pos
  have hTr : (0 : ℝ) < (A.card : ℝ) ^ r := by positivity
  have hf' : C * (A.card : ℝ) ^ r < f * (r.factorial * (1 - (r : ℝ) ^ 2 / A.card)) := by
    rwa [div_lt_iff₀ hden] at hf
  have key : C < (f : ℝ) * r.factorial * A.card.descFactorial r / (A.card : ℝ) ^ (2 * r) := by
    have h2 : (A.card : ℝ) ^ (2 * r) = (A.card : ℝ) ^ r * (A.card : ℝ) ^ r := by ring
    rw [h2, lt_div_iff₀ (by positivity)]
    have h3 : C * ((A.card : ℝ) ^ r * (A.card : ℝ) ^ r) <
        f * (r.factorial * (1 - (r : ℝ) ^ 2 / A.card)) * (A.card : ℝ) ^ r := by
      rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hf' hTr
    have h4 : (f : ℝ) * (r.factorial * (1 - (r : ℝ) ^ 2 / A.card)) * (A.card : ℝ) ^ r =
        f * r.factorial * ((A.card : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / A.card)) := by ring
    have h5 : (f : ℝ) * r.factorial * ((A.card : ℝ) ^ r * (1 - (r : ℝ) ^ 2 / A.card)) ≤
        f * r.factorial * A.card.descFactorial r :=
      mul_le_mul_of_nonneg_left hdesc (by positivity)
    linarith
  linarith

omit [NeZero f] in
/-- **Support statement in Proposition O1.** For `R` independent uniform draws from a set `Ω` of
size `T`, every event has probability `0` or a value in `[T^{-R}, 1]`. -/
theorem prob_zero_or_ge {Ω : Type*} [Fintype Ω] (R : ℕ) (E : (Fin R → Ω) → Prop)
    [DecidablePred E] :
    let p : ℚ := ((univ.filter E).card : ℚ) / (Fintype.card Ω : ℚ) ^ R
    p = 0 ∨ (1 / (Fintype.card Ω : ℚ) ^ R ≤ p ∧ p ≤ 1) := by
  intro p
  have hle : (univ.filter E).card ≤ Fintype.card Ω ^ R := by
    have := Finset.card_filter_le (univ : Finset (Fin R → Ω)) E
    simpa [Finset.card_univ, Fintype.card_fun] using this
  by_cases h : (univ.filter E).card = 0
  · left; simp [p, h]
  · right
    have hpos : 0 < (univ.filter E).card := Nat.pos_of_ne_zero h
    have hD : (0 : ℚ) < (Fintype.card Ω : ℚ) ^ R := by
      have : 0 < Fintype.card Ω ^ R := lt_of_lt_of_le hpos hle
      exact_mod_cast this
    refine ⟨?_, ?_⟩
    · apply div_le_div_of_nonneg_right _ hD.le
      exact_mod_cast hpos
    · rw [div_le_one hD]
      exact_mod_cast hle

end Erdos10.E2.O1
