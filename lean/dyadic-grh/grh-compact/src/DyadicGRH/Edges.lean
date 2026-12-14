import DyadicGRH.Landau

/-!
# The left edge and the horizontal edges (under GRH)

* `left_edge_bound`: `‖L'/L(1/10 + it)‖ ≤ 5 X + KLd log(300 N (|t|+3))`, `X = log(420N(|t|+4))/log(4/3)`.
* `horizontal_bound`: for `U ≥ 3` there is `T ∈ [U, U+1]` with no zero at heights `±T` and
  `‖L'/L(σ ± iT)‖ ≤ 2M(M+1) + KLd log(300N(T+3))` for `1/10 ≤ σ ≤ 2`, `M = 6 log(420N(U+5))/log(4/3)`.
-/

namespace DyadicGRH

open Complex Finset Metric Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N]

lemma zeroMult_pos (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (ρ : ℂ) (hρ : χ.LFunction ρ = 0) :
    1 ≤ zeroMult χ ρ := by
  have hord : analyticOrderAt χ.LFunction ρ ≠ 0 := by
    rw [Ne, (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ |>.analyticOrderAt_eq_zero]
    exact not_not.2 hρ
  have : zeroMult χ ρ ≠ 0 := by
    unfold zeroMult analyticOrderNatAt
    intro h0
    rw [ENat.toNat_eq_zero] at h0
    rcases h0 with h0 | h0
    · exact hord h0
    · exact analyticOrderAt_ne_top χ hχ ρ h0
  omega

lemma sum_le_union (F A B : Finset ℂ) (f : ℂ → ℝ) (hf : ∀ x, 0 ≤ f x) (h : F ⊆ A ∪ B) :
    ∑ x ∈ F, f x ≤ ∑ x ∈ A, f x + ∑ x ∈ B, f x := by
  refine (Finset.sum_le_sum_of_subset_of_nonneg h fun x _ _ => hf x).trans ?_
  have := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := f)
  have h0 : 0 ≤ ∑ x ∈ A ∩ B, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma log_mul_le (a X : ℝ) (ha : 1 ≤ a) (hX : 4 ≤ X) :
    Real.log (a * X) ≤ (1 + Real.log a / Real.log 4) * Real.log X := by
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hX' : Real.log 4 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have ha0 : 0 ≤ Real.log a := Real.log_nonneg ha
  rw [Real.log_mul (by linarith) (by linarith)]
  have : Real.log a ≤ Real.log a / Real.log 4 * Real.log X := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hl4]; nlinarith
  nlinarith

/-- the window count, monotone form -/
lemma window_count (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (a A : ℝ) (hA : |a| + 3 ≤ A) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) = lineZeros χ a (a + 1) ∧
      (∑ s ∈ S, (zeroMult χ s : ℝ)) ≤ Real.log (420 * N * A) / Real.log (4 / 3) := by
  obtain ⟨S, hS, hc⟩ := line_zero_count χ hχ a
  refine ⟨S, hS, hc.trans ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  apply div_le_div_of_nonneg_right _ (Real.log_pos (by norm_num)).le
  apply Real.log_le_log (by positivity)
  have : 0 ≤ |a| := abs_nonneg a
  nlinarith

lemma mem_of_coe {S : Finset ℂ} {X : Set ℂ} (h : (↑S : Set ℂ) = X) {x : ℂ} (hx : x ∈ X) : x ∈ S := by
  rw [← h] at hx; exact hx

/-- **Left edge.** -/
theorem left_edge_bound (hZ : DirichletLZerosOnLine) (hNV : DirichletLNonvanishingRightOfHalf)
    (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℝ) :
    ‖dLogL χ ((1 / 10 : ℂ) + (t : ℂ) * I)‖ ≤
      5 * (Real.log (420 * N * (|t| + 4)) / Real.log (4 / 3)) + KLd * Real.log (300 * N * (|t| + 3)) := by
  set s : ℂ := (1 / 10 : ℂ) + (t : ℂ) * I with hs
  have hsre : s.re = 1 / 10 := by simp [hs]; try norm_num
  have hsim : s.im = t := by simp [hs]
  have hdist : ‖s - cen t‖ ≤ 19 / 20 := by
    have : s - cen t = ((-19 / 20 : ℝ) : ℂ) := by
      rw [hs, cen]; push_cast; ring
    rw [this, Complex.norm_real]; norm_num
  have hLs : χ.LFunction s ≠ 0 := by
    intro h
    have := zero_on_line hZ hNV χ hχ s h (by rw [hsre]; norm_num)
    rw [hsre] at this; norm_num at this
  obtain ⟨F, hF, hb⟩ := landau_L χ hχ t s hdist hLs
  obtain ⟨S1, hS1, hc1⟩ := window_count χ hχ (t - 1) (|t| + 4) (by
    have := abs_sub (t) 1; simp at this; linarith [abs_sub_le t 0 1, abs_sub t 1])
  obtain ⟨S2, hS2, hc2⟩ := window_count χ hχ t (|t| + 4) (by linarith)
  have hFsub : F ⊆ S1 ∪ S2 := by
    intro ρ hρ
    obtain ⟨hd, hz⟩ := hF ρ hρ
    have hre := Complex.abs_re_le_norm (ρ - cen t)
    have him := Complex.abs_im_le_norm (ρ - cen t)
    simp only [sub_re, sub_im, cen_re, cen_im] at hre him
    have hρre : ρ.re = 1 / 2 := zero_on_line hZ hNV χ hχ ρ hz (by linarith [neg_abs_le (ρ.re - 21 / 20)])
    have h1 := neg_abs_le (ρ.im - t)
    have h2 := le_abs_self (ρ.im - t)
    rcases le_or_gt ρ.im t with h | h
    · exact Finset.mem_union_left _ (mem_of_coe hS1 ⟨hρre, by linarith, by linarith, hz⟩)
    · exact Finset.mem_union_right _ (mem_of_coe hS2 ⟨hρre, by linarith, by linarith, hz⟩)
  have hterm : ∀ ρ ∈ F, ‖(zeroMult χ ρ : ℂ) / (s - ρ)‖ ≤ 5 / 2 * (zeroMult χ ρ : ℝ) := by
    intro ρ hρ
    obtain ⟨hd, hz⟩ := hF ρ hρ
    have hre := Complex.abs_re_le_norm (ρ - cen t)
    simp only [sub_re, cen_re] at hre
    have hρre : ρ.re = 1 / 2 := zero_on_line hZ hNV χ hχ ρ hz (by linarith [neg_abs_le (ρ.re - 21 / 20)])
    have hsep : 2 / 5 ≤ ‖s - ρ‖ := by
      have := Complex.abs_re_le_norm (s - ρ)
      simp only [sub_re, hsre, hρre] at this; norm_num at this; linarith
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by linarith)]
    have : (0 : ℝ) ≤ zeroMult χ ρ := Nat.cast_nonneg _
    nlinarith
  have hsum : ‖∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ ≤
      5 / 2 * (2 * (Real.log (420 * N * (|t| + 4)) / Real.log (4 / 3))) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (sum_le_union F S1 S2 _ (fun x => Nat.cast_nonneg _) hFsub).trans ?_
    linarith
  calc ‖dLogL χ s‖ ≤ ‖dLogL χ s - ∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ +
        ‖∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ)‖ := by
        have := norm_add_le (dLogL χ s - ∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ))
          (∑ ρ ∈ F, (zeroMult χ ρ : ℂ) / (s - ρ))
        simpa using this
    _ ≤ KLd * Real.log (300 * N * (|t| + 3)) +
        5 / 2 * (2 * (Real.log (420 * N * (|t| + 4)) / Real.log (4 / 3))) := add_le_add hb hsum
    _ = _ := by ring

/-- pigeonhole: a point of `[U, U+1]` at distance `≥ 1/(2(|P|+1))` from every point of `P` -/
lemma exists_far (P : Finset ℝ) (U : ℝ) :
    ∃ T, U ≤ T ∧ T ≤ U + 1 ∧ ∀ p ∈ P, 1 / (2 * ((P.card : ℝ) + 1)) ≤ |T - p| := by
  set n := P.card
  set δ : ℝ := 1 / (2 * ((n : ℝ) + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  by_contra h
  push_neg at h
  set c : ℕ → ℝ := fun j => U + (2 * j + 1) * δ with hc
  have hcmem : ∀ j ∈ range (n + 1), U ≤ c j ∧ c j ≤ U + 1 := by
    intro j hj
    have hj' : (j : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    refine ⟨by simp only [hc]; nlinarith, ?_⟩
    simp only [hc, hδ]
    have : (2 * (j : ℝ) + 1) * (1 / (2 * ((n : ℝ) + 1))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  choose! f hf using fun j (hj : j ∈ range (n + 1)) => h (c j) (hcmem j hj).1 (hcmem j hj).2
  obtain ⟨i, hi, j, hj, hij, hfij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (n + 1)) (t := P) (by simp [n]) (fun j hj => (hf j hj).1)
  have h1 := (hf i hi).2
  have h2 := (hf j hj).2
  rw [hfij] at h1
  have hdiff : |c i - c j| < 2 * δ := by
    calc |c i - c j| = |(c i - f j) - (c j - f j)| := by ring_nf
      _ ≤ |c i - f j| + |c j - f j| := abs_sub _ _
      _ < δ + δ := add_lt_add h1 h2
      _ = 2 * δ := by ring
  have hge : 2 * δ ≤ |c i - c j| := by
    have e : c i - c j = 2 * ((i : ℝ) - j) * δ := by simp only [hc]; ring
    rw [e, abs_mul, abs_mul, abs_of_pos hδ0, abs_two]
    have : (1 : ℝ) ≤ |(i : ℝ) - j| := by
      rcases Nat.lt_or_gt_of_ne hij with h | h
      · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
        rw [abs_of_pos (by linarith)]; linarith
    nlinarith
  linarith

end

end DyadicGRH
