import E4RH.Landau

/-!
# Choosing the height `T` away from the ordinates of zeros

`exists_good_T`: under RH and the local zero count, for every `T₀ ≥ 3` there is `T ∈ [T₀, T₀+1]`
with `|γ ∓ T| ≥ δ` for every nontrivial zero `ρ = β + iγ`, `δ = 1/(4(4A log(T₀+4) + 1))`.
-/

namespace E4RH

open Real Complex Finset

noncomputable section

lemma one_le_mult_of_mem {a b : ℝ} {ρ : ℂ} (h : ρ ∈ Z a b) : 1 ≤ mult ρ := by
  have hz := (mem_Z _ _ _).1 h
  have hρ1 : ρ ≠ 1 := ne_one_of_mem_Z h
  have han := analyticAt_riemannZeta hρ1
  have hne : analyticOrderAt riemannZeta ρ ≠ ⊤ := by
    intro htop
    have := meromorphicOrderAt_riemannZeta_ne_top ρ
    rw [han.meromorphicOrderAt_eq, htop] at this; simp at this
  have h0 : analyticOrderAt riemannZeta ρ ≠ 0 := by
    rw [Ne, han.analyticOrderAt_eq_zero]; push_neg; exact hz.2.2.2.2
  rw [← analyticOrderNatAt_eq_mult ρ hρ1]
  have : analyticOrderNatAt riemannZeta ρ ≠ 0 := by
    unfold analyticOrderNatAt
    intro h
    rcases ENat.toNat_eq_zero.1 h with h | h
    · exact h0 h
    · exact hne h
  have : 1 ≤ analyticOrderNatAt riemannZeta ρ := Nat.one_le_iff_ne_zero.2 this
  exact_mod_cast this

lemma card_le_sum_mult (a b : ℝ) : ((Z a b).card : ℝ) ≤ ∑ ρ ∈ Z a b, mult ρ := by
  rw [Finset.card_eq_sum_ones]; push_cast
  exact Finset.sum_le_sum (fun ρ h => one_le_mult_of_mem h)

/-- pigeonhole: a finite set `G` of reals with `|G| < M` misses the `1/(4M)`-neighbourhood of one
of the points `T₀ + (k + 1/2)/M`, `k < M` -/
lemma exists_far_point (G : Finset ℝ) (M : ℕ) (hM : G.card < M) (T0 : ℝ) :
    ∃ k < M, ∀ g ∈ G, 1 / (4 * M) ≤ |T0 + ((k : ℝ) + 1 / 2) / M - g| := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (Nat.zero_le _).trans_lt hM
  set B := G.biUnion (fun g => (range M).filter (fun k : ℕ => |T0 + ((k : ℝ) + 1 / 2) / M - g| < 1 / (4 * M)))
  have hB : B.card ≤ G.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ g ∈ G, ((range M).filter (fun k : ℕ => |T0 + ((k : ℝ) + 1 / 2) / M - g| < 1 / (4 * M))).card
        ≤ ∑ g ∈ G, 1 := by
          apply Finset.sum_le_sum; intro g _
          rw [Finset.card_le_one]
          intro k hk j hj
          simp only [Finset.mem_filter, Finset.mem_range] at hk hj
          by_contra hkj
          have h1 : |((k : ℝ) - j) / M| < 1 / (2 * M) := by
            have := abs_sub_le (T0 + ((k : ℝ) + 1 / 2) / M) g (T0 + ((j : ℝ) + 1 / 2) / M)
            rw [abs_sub_comm g] at this
            have e : T0 + ((k : ℝ) + 1 / 2) / M - (T0 + ((j : ℝ) + 1 / 2) / M) = ((k : ℝ) - j) / M := by ring
            rw [e] at this
            have : (1 : ℝ) / (4 * M) + 1 / (4 * M) = 1 / (2 * M) := by field_simp; ring
            linarith [hk.2, hj.2]
          have h2 : (1 : ℝ) ≤ |(k : ℝ) - j| := by
            have : (k : ℤ) ≠ j := by exact_mod_cast hkj
            have h3 : (1 : ℤ) ≤ |(k : ℤ) - j| := Int.one_le_abs (sub_ne_zero.2 this)
            exact_mod_cast h3
          rw [abs_div, abs_of_pos hM0, div_lt_div_iff₀ hM0 (by positivity)] at h1
          nlinarith
      _ = G.card := by simp
  have hlt : B.card < (range M).card := by rw [Finset.card_range]; omega
  obtain ⟨k, hk, hkB⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B) (t := range M) hlt
  refine ⟨k, Finset.mem_range.1 hk, fun g hg => ?_⟩
  by_contra h; push_neg at h
  exact hkB (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_filter.2 ⟨hk, h⟩⟩)

/-- **choice of `T`** -/
theorem exists_good_T (hRH : RiemannHypothesis) (A : ℝ) (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (T0 : ℝ) (hT0 : 3 ≤ T0) :
    ∃ T : ℝ, T0 ≤ T ∧ T ≤ T0 + 1 ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 →
      1 / (4 * (4 * A * Real.log (T0 + 4) + 1)) ≤ |ρ.im - T| ∧
      1 / (4 * (4 * A * Real.log (T0 + 4) + 1)) ≤ |ρ.im + T| := by
  have hA0 := A_nonneg hA
  set u := T0 + 1 / 2 with hu'
  set G : Finset ℝ := (Z (u - 1) (u + 1)).image Complex.im ∪
    (Z (-u - 1) (-u + 1)).image (fun ρ => -ρ.im)
  have hG : (G.card : ℝ) ≤ 4 * A * Real.log (T0 + 4) := by
    have h1 : (G.card : ℝ) ≤ (Z (u - 1) (u + 1)).card + (Z (-u - 1) (-u + 1)).card := by
      have := Finset.card_union_le ((Z (u - 1) (u + 1)).image Complex.im)
        ((Z (-u - 1) (-u + 1)).image (fun ρ => -ρ.im))
      have h2 := Finset.card_image_le (s := Z (u - 1) (u + 1)) (f := Complex.im)
      have h3 := Finset.card_image_le (s := Z (-u - 1) (-u + 1)) (f := fun ρ => -ρ.im)
      exact_mod_cast this.trans (add_le_add h2 h3)
    have c1 := (card_le_sum_mult _ _).trans (count_two A hA u)
    have c2 := (card_le_sum_mult _ _).trans (count_two A hA (-u))
    rw [abs_neg] at c2
    have hu : |u| + 3 ≤ T0 + 4 := by
      rw [abs_of_pos (by rw [hu']; linarith), hu']; linarith
    have hl : Real.log (|u| + 3) ≤ Real.log (T0 + 4) := Real.log_le_log (by positivity) hu
    nlinarith
  set N := G.card
  obtain ⟨k, hk, hfar⟩ := exists_far_point G (N + 1) (by omega) T0
  set M : ℝ := ((N + 1 : ℕ) : ℝ)
  have hM0 : (0 : ℝ) < M := by positivity
  set T := T0 + ((k : ℝ) + 1 / 2) / M
  have hk' : (k : ℝ) + 1 / 2 ≤ M := by
    have : (k : ℝ) + 1 ≤ M := by simp only [M]; push_cast; exact_mod_cast hk
    linarith
  have hTlo : T0 ≤ T := by have : 0 ≤ ((k : ℝ) + 1 / 2) / M := by positivity
                           linarith
  have hThi : T ≤ T0 + 1 := by
    have : ((k : ℝ) + 1 / 2) / M ≤ 1 := by rw [div_le_one hM0]; exact hk'
    linarith
  set δ := 1 / (4 * (4 * A * Real.log (T0 + 4) + 1))
  have hδM : δ ≤ 1 / (4 * M) := by
    apply one_div_le_one_div_of_le (by positivity)
    simp only [M]; push_cast; linarith
  have hδ2 : δ ≤ 1 / 2 := by
    have : 0 ≤ 4 * A * Real.log (T0 + 4) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ T0 + 4 by linarith); positivity
    apply one_div_le_one_div_of_le (by norm_num); linarith
  refine ⟨T, hTlo, hThi, fun ρ hρ h0 h1 => ⟨?_, ?_⟩⟩
  · by_cases hin : u - 1 ≤ ρ.im ∧ ρ.im ≤ u + 1
    · have hmem : ρ.im ∈ G := by
        apply Finset.mem_union_left
        exact Finset.mem_image.2 ⟨ρ, (mem_Z _ _ _).2 ⟨h0, h1, hin.1, hin.2, hρ⟩, rfl⟩
      have := hfar ρ.im hmem
      rw [abs_sub_comm]; exact hδM.trans this
    · push_neg at hin
      by_cases h : u - 1 ≤ ρ.im
      · have := hin h
        rw [abs_of_pos (by linarith)]; linarith
      · push_neg at h
        rw [abs_of_neg (by linarith)]; linarith
  · by_cases hin : -u - 1 ≤ ρ.im ∧ ρ.im ≤ -u + 1
    · have hmem : -ρ.im ∈ G := by
        apply Finset.mem_union_right
        exact Finset.mem_image.2 ⟨ρ, (mem_Z _ _ _).2 ⟨h0, h1, hin.1, hin.2, hρ⟩, rfl⟩
      have := hfar (-ρ.im) hmem
      rw [show ρ.im + T = T - -ρ.im by ring]; exact hδM.trans this
    · push_neg at hin
      by_cases h : -u - 1 ≤ ρ.im
      · have := hin h
        rw [abs_of_pos (by linarith)]; linarith
      · push_neg at h
        rw [abs_of_neg (by linarith)]; linarith

end

end E4RH
