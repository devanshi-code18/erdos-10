import DyadicGRH.Edges

/-!
# The horizontal edges (under GRH)

`horizontal_bound`: for `U ≥ 3` there is `T ∈ [U, U+1]` with no zero on the line at heights `±T`
and `‖L'/L(σ ± iT)‖ ≤ 2M(M+1) + KLd log(300N(T+3))` for `1/10 ≤ σ ≤ 2`, where
`M = 6 log(420N(U+5))/log(4/3)` bounds the multiplicity of the zeros with `|γ| ∈ [U−2, U+3]`.
`T` avoids the `|γ|` of these zeros by `1/(2(M+1))` (pigeonhole).
-/

namespace DyadicGRH

open Complex Finset Metric Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N]

/-- the six unit windows around `±[U, U+1]` -/
lemma six_windows (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (U : ℝ) (hU : 3 ≤ U) :
    ∃ Z : Finset ℂ,
      (∀ ρ, ρ.re = 1 / 2 → χ.LFunction ρ = 0 →
        ((U - 1 ≤ ρ.im ∧ ρ.im ≤ U + 2) ∨ (-U - 2 ≤ ρ.im ∧ ρ.im ≤ -U + 1)) → ρ ∈ Z) ∧
      (∀ ρ ∈ Z, χ.LFunction ρ = 0) ∧
      (∑ ρ ∈ Z, (zeroMult χ ρ : ℝ)) ≤ 6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3)) := by
  set X := Real.log (420 * N * (U + 5)) / Real.log (4 / 3)
  obtain ⟨S1, h1, c1⟩ := window_count χ hχ (U - 1) (U + 5) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨S2, h2, c2⟩ := window_count χ hχ U (U + 5) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨S3, h3, c3⟩ := window_count χ hχ (U + 1) (U + 5) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨S4, h4, c4⟩ := window_count χ hχ (-U - 2) (U + 5) (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨S5, h5, c5⟩ := window_count χ hχ (-U - 1) (U + 5) (by rw [abs_of_neg (by linarith)]; linarith)
  obtain ⟨S6, h6, c6⟩ := window_count χ hχ (-U) (U + 5) (by rw [abs_of_neg (by linarith)]; linarith)
  refine ⟨S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6, ?_, ?_, ?_⟩
  · intro ρ hre hz hρ
    simp only [Finset.mem_union]
    rcases hρ with ⟨a, b⟩ | ⟨a, b⟩
    · rcases le_or_gt ρ.im U with h | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_of_coe h1 ⟨hre, a, by linarith, hz⟩)))))
      rcases le_or_gt ρ.im (U + 1) with h' | h'
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (mem_of_coe h2 ⟨hre, h.le, h', hz⟩)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr (mem_of_coe h3 ⟨hre, h'.le, by linarith, hz⟩))))
    · rcases le_or_gt ρ.im (-U - 1) with h | h
      · exact Or.inl (Or.inl (Or.inr (mem_of_coe h4 ⟨hre, a, by linarith, hz⟩)))
      rcases le_or_gt ρ.im (-U) with h' | h'
      · exact Or.inl (Or.inr (mem_of_coe h5 ⟨hre, h.le, by linarith, hz⟩))
      · exact Or.inr (mem_of_coe h6 ⟨hre, h'.le, by linarith, hz⟩)
  · intro ρ hρ
    simp only [Finset.mem_union] at hρ
    have key : ∀ (S : Finset ℂ) (a : ℝ), (↑S : Set ℂ) = lineZeros χ a (a + 1) → ρ ∈ S →
        χ.LFunction ρ = 0 := by
      intro S a hS hm
      have : ρ ∈ (↑S : Set ℂ) := hm
      rw [hS] at this; exact this.2.2.2
    rcases hρ with ((((h | h) | h) | h) | h) | h
    exacts [key _ _ h1 h, key _ _ h2 h, key _ _ h3 h, key _ _ h4 h, key _ _ h5 h, key _ _ h6 h]
  · have hnn : ∀ x, (0 : ℝ) ≤ zeroMult χ x := fun x => Nat.cast_nonneg _
    have u5 := sum_le_union (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6) (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) S6 _ hnn le_rfl
    have u4 := sum_le_union (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5) (S1 ∪ S2 ∪ S3 ∪ S4) S5 _ hnn le_rfl
    have u3 := sum_le_union (S1 ∪ S2 ∪ S3 ∪ S4) (S1 ∪ S2 ∪ S3) S4 _ hnn le_rfl
    have u2 := sum_le_union (S1 ∪ S2 ∪ S3) (S1 ∪ S2) S3 _ hnn le_rfl
    have u1 := sum_le_union (S1 ∪ S2) S1 S2 _ hnn le_rfl
    linarith

/-- **Horizontal edges.** -/
theorem horizontal_bound (hZ : DirichletLZerosOnLine) (hNV : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (U : ℝ) (hU : 3 ≤ U) :
    ∃ T : ℝ, U ≤ T ∧ T ≤ U + 1 ∧
      (∀ s ∈ lineZeros χ (-T) T, s.im ≠ T ∧ s.im ≠ -T) ∧
      (∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
        ‖dLogL χ ((σ : ℂ) + (T : ℂ) * I)‖ ≤
          2 * (6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3))) *
            (6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3)) + 1) +
            KLd * Real.log (300 * N * (T + 3)) ∧
        ‖dLogL χ ((σ : ℂ) - (T : ℂ) * I)‖ ≤
          2 * (6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3))) *
            (6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3)) + 1) +
            KLd * Real.log (300 * N * (T + 3))) := by
  set M := 6 * (Real.log (420 * N * (U + 5)) / Real.log (4 / 3)) with hM
  obtain ⟨Z, hZin, hZz, hZsum⟩ := six_windows χ hχ U hU
  set P : Finset ℝ := Z.image (fun ρ => |ρ.im|) with hP
  obtain ⟨T, hT1, hT2, hfar⟩ := exists_far P U
  set δ : ℝ := 1 / (2 * ((P.card : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hnn : ∀ x, (0 : ℝ) ≤ zeroMult χ x := fun x => Nat.cast_nonneg _
  -- |P| ≤ Σ_Z mult ≤ M
  have hcard : (P.card : ℝ) ≤ M := by
    have h1 : P.card ≤ Z.card := Finset.card_image_le
    have h2 : (Z.card : ℝ) ≤ ∑ ρ ∈ Z, (zeroMult χ ρ : ℝ) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one]
      exact Finset.sum_le_sum fun ρ hρ => by exact_mod_cast zeroMult_pos χ hχ ρ (hZz ρ hρ)
    have : (P.card : ℝ) ≤ Z.card := by exact_mod_cast h1
    linarith
  have hM0 : 0 ≤ M := le_trans (Nat.cast_nonneg _) hcard
  -- a zero of `Z` has `|γ|` at distance `≥ δ` from `T`
  have hsep : ∀ ρ ∈ Z, δ ≤ |T - (|ρ.im|)| := fun ρ hρ => hfar _ (Finset.mem_image_of_mem _ hρ)
  -- zeros on the line at heights `±T` would be in `Z`
  have hnoT : ∀ ρ, ρ.re = 1 / 2 → χ.LFunction ρ = 0 → (ρ.im = T ∨ ρ.im = -T) → False := by
    intro ρ hre hz h
    have hmem : ρ ∈ Z := by
      apply hZin ρ hre hz
      rcases h with h | h
      · left; constructor <;> linarith
      · right; constructor <;> linarith
    have := hsep ρ hmem
    rcases h with h | h
    · rw [h, abs_of_pos (show (0 : ℝ) < T by linarith), sub_self, abs_zero] at this; linarith
    · rw [h, abs_neg, abs_of_pos (show (0 : ℝ) < T by linarith), sub_self, abs_zero] at this; linarith
  refine ⟨T, hT1, hT2, fun s hs => ⟨fun h => hnoT s hs.1 hs.2.2.2 (Or.inl h),
    fun h => hnoT s hs.1 hs.2.2.2 (Or.inr h)⟩, fun σ hσ1 hσ2 => ?_⟩
  -- the bound at height `ε T`, `ε = ±1`
  have main : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) →
      ‖dLogL χ ((σ : ℂ) + ((ε * T : ℝ) : ℂ) * I)‖ ≤ 2 * M * (M + 1) + KLd * Real.log (300 * N * (T + 3)) := by
    intro ε hε
    have hεabs : |ε * T| = T := by
      rcases hε with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
    set s : ℂ := (σ : ℂ) + ((ε * T : ℝ) : ℂ) * I with hs
    have hsre : s.re = σ := by simp [hs]
    have hsim : s.im = ε * T := by simp [hs]
    have hdist : ‖s - cen (ε * T)‖ ≤ 19 / 20 := by
      have : s - cen (ε * T) = ((σ - 21 / 20 : ℝ) : ℂ) := by rw [hs, cen]; push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
    have hLs : χ.LFunction s ≠ 0 := by
      intro h
      have hre := zero_on_line hZ hNV χ hχ s h (by rw [hsre]; linarith)
      apply hnoT s hre h
      rw [hsim]; rcases hε with rfl | rfl
      · left; ring
      · right; ring
    obtain ⟨F, hF, hb⟩ := landau_L χ hχ (ε * T) s hdist hLs
    -- each zero in `F` is in `Z` and at vertical distance `≥ δ` from `s`
    have hFZ : ∀ ρ ∈ F, ρ ∈ Z ∧ δ ≤ ‖s - ρ‖ := by
      intro ρ hρ
      obtain ⟨hd, hz⟩ := hF ρ hρ
      have hre := Complex.abs_re_le_norm (ρ - cen (ε * T))
      have him := Complex.abs_im_le_norm (ρ - cen (ε * T))
      simp only [sub_re, sub_im, cen_re, cen_im] at hre him
      have hρre : ρ.re = 1 / 2 :=
        zero_on_line hZ hNV χ hχ ρ hz (by linarith [neg_abs_le (ρ.re - 21 / 20)])
      have hi1 := neg_abs_le (ρ.im - ε * T)
      have hi2 := le_abs_self (ρ.im - ε * T)
      have hmem : ρ ∈ Z := by
        apply hZin ρ hρre hz
        rcases hε with rfl | rfl
        · left; constructor <;> linarith
        · right; constructor <;> linarith
      refine ⟨hmem, ?_⟩
      have h1 := hsep ρ hmem
      have h2 : |T - (|ρ.im|)| ≤ |s.im - ρ.im| := by
        rw [hsim]
        rcases hε with rfl | rfl
        · have : 0 < ρ.im := by linarith
          rw [abs_of_pos this, one_mul]
        · have : ρ.im < 0 := by linarith
          rw [abs_of_neg this, neg_one_mul, show T - -ρ.im = -(-T - ρ.im) by ring, abs_neg]
      have h3 := Complex.abs_im_le_norm (s - ρ)
      simp only [sub_im] at h3
      linarith
    have hterm : ∀ ρ ∈ F, ‖(zeroMult χ ρ : ℂ) / (s - ρ)‖ ≤ (zeroMult χ ρ : ℝ) * (2 * ((P.card : ℝ) + 1)) := by
      intro ρ hρ
      obtain ⟨-, hd⟩ := hFZ ρ hρ
      rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
      have h2 : 1 ≤ ‖s - ρ‖ * (2 * ((P.card : ℝ) + 1)) := by
        rw [hδ, div_le_iff₀ (by positivity)] at hd; linarith
      nlinarith [hnn ρ]
    have hsumF : ∑ ρ ∈ F, (zeroMult χ ρ : ℝ) ≤ M := by
      refine le_trans ?_ hZsum
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun ρ hρ => (hFZ ρ hρ).1) fun x _ _ => hnn x
    have hsum : ‖∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ ≤ 2 * M * (M + 1) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
      rw [← Finset.sum_mul]
      have hpc : 2 * ((P.card : ℝ) + 1) ≤ 2 * (M + 1) := by linarith
      calc (∑ ρ ∈ F, (zeroMult χ ρ : ℝ)) * (2 * ((P.card : ℝ) + 1))
          ≤ M * (2 * (M + 1)) :=
            mul_le_mul hsumF hpc (by positivity) hM0
        _ = 2 * M * (M + 1) := by ring
    rw [hεabs] at hb
    calc ‖dLogL χ s‖ ≤ ‖dLogL χ s - ∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ +
          ‖∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ := by
          have := norm_add_le (dLogL χ s - ∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ))
            (∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ))
          simpa using this
      _ ≤ KLd * Real.log (300 * N * (T + 3)) + 2 * M * (M + 1) := add_le_add hb hsum
      _ = _ := by ring
  constructor
  · have := main 1 (Or.inl rfl)
    simpa using this
  · have := main (-1) (Or.inr rfl)
    have e : (σ : ℂ) + (((-1) * T : ℝ) : ℂ) * I = (σ : ℂ) - (T : ℂ) * I := by push_cast; ring
    rw [e] at this; exact this

end

end DyadicGRH
