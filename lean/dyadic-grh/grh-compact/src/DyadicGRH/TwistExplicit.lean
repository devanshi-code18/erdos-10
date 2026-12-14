import DyadicGRH.FormulaEdges

/-!
# The truncated explicit formula for `χ mod q` at real points

`psiTwist_perron_bound_real`: the truncated Perron formula at real `x ≥ 2` (the two nearest integers
are the only near terms); `explicit_twist_real`: the explicit formula
`‖ψ(x, χ) + Σ_{|γ| ≤ T} x^ρ/ρ‖ ≤ …` at real `x ≥ 2`, with one height `T` for all `x`.
-/

namespace DyadicGRH

open Real Complex Finset ArithmeticFunction

noncomputable section

lemma psiTwist_floor_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℝ) (hx : 0 ≤ x) :
    psiTwist χ ⌊x⌋₊ = ∑' n : ℕ, twistCoeff χ n * (if (n : ℝ) ≤ x then 1 else 0) := by
  rw [tsum_eq_sum (s := range (⌊x⌋₊ + 1))]
  · unfold psiTwist
    refine sum_congr rfl fun n hn => ?_
    have h : (n : ℝ) ≤ x := (Nat.cast_le.2 (Nat.lt_succ_iff.1 (mem_range.1 hn))).trans (Nat.floor_le hx)
    rw [if_pos h, mul_one]
  · intro n hn
    simp only [mem_range, not_lt] at hn
    have h : ¬ (n : ℝ) ≤ x := by intro h; have := Nat.le_floor h; omega
    rw [if_neg h, mul_zero]

/-- **Truncated Perron at real `x`.** -/
theorem psiTwist_perron_bound_real {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x T : ℝ) (hx : 2 ≤ x) (hT : 1 ≤ T) :
    ‖psiTwist χ ⌊x⌋₊ - perronTwist χ x T‖ ≤
      E4RH.KΛ * x ^ 2 * (x + 1) / (Real.pi * T) +
        2 * Real.log (x + 1) * (1 + 4 * Real.log (T + 1) / Real.pi) := by
  have hx0 : 0 < x := by linarith
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  set C' := 1 + 4 * Real.log (T + 1) / Real.pi with hC'
  have hlogT : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  have hC'0 : 0 ≤ C' := by positivity
  set a : ℕ → ℂ := fun n => twistCoeff χ n * (if (n : ℝ) ≤ x then 1 else 0)
  set b : ℕ → ℂ := fun n => twistCoeff χ n * E4RH.perronI 2 T (x / n)
  have ha : Summable a := by
    apply summable_of_ne_finset_zero (s := Finset.range (⌊x⌋₊ + 1))
    intro n hn
    simp only [Finset.mem_range, not_lt] at hn
    have : ¬ ((n : ℝ) ≤ x) := by intro h; have := Nat.le_floor h; omega
    simp [a, this]
  have hb : Summable b := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => x ^ 2 * Real.log (T + 1) / Real.pi *
      (vonMangoldt n / (n : ℝ) ^ 2)) (E4RH.summable_vonMangoldt_div_sq.mul_left _) (fun n => ?_)
    simp only [b, norm_mul]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [twistCoeff]
    have htr := E4RH.perron_triv (x / n) 2 T (by positivity) (by norm_num) hT0.le
    rw [E4RH.rpow_two_eq, show 2 * (T / 2) + 1 = T + 1 by ring, div_pow] at htr
    calc ‖twistCoeff χ n‖ * ‖E4RH.perronI 2 T (x / n)‖
        ≤ vonMangoldt n * (x ^ 2 / (n : ℝ) ^ 2 * Real.log (T + 1) / Real.pi) :=
          mul_le_mul (norm_twistCoeff_le χ n) htr (norm_nonneg _) vonMangoldt_nonneg
      _ = x ^ 2 * Real.log (T + 1) / Real.pi * (vonMangoldt n / (n : ℝ) ^ 2) := by ring
  rw [psiTwist_floor_eq_tsum χ x hx0.le, perronTwist_eq_tsum χ x T hx0, ← ha.tsum_sub hb]
  set g1 : ℕ → ℝ := fun n => x ^ 2 * (x + 1) / (Real.pi * T) * (vonMangoldt n / (n : ℝ) ^ 2)
  set g2 : ℕ → ℝ := fun n => vonMangoldt n * (if |(n : ℝ) - x| < 1 then C' else 0)
  have hg1 : HasSum g1 (E4RH.KΛ * x ^ 2 * (x + 1) / (Real.pi * T)) := by
    have := (E4RH.summable_vonMangoldt_div_sq.mul_left (x ^ 2 * (x + 1) / (Real.pi * T))).hasSum
    convert this using 1
    rw [tsum_mul_left, E4RH.KΛ]; ring
  set S : Finset ℕ := {⌊x⌋₊, ⌊x⌋₊ + 1}
  have hS : ∀ n ∉ S, g2 n = 0 := by
    intro n hn
    simp only [g2]
    rw [if_neg, mul_zero]
    intro hlt
    apply hn
    have h1 := (abs_lt.1 hlt).1; have h2 := (abs_lt.1 hlt).2
    have hfl := Nat.floor_le hx0.le
    have hfl2 := Nat.lt_floor_add_one x
    simp only [S, Finset.mem_insert, Finset.mem_singleton]
    have e1 : ⌊x⌋₊ ≤ n := by
      have : (⌊x⌋₊ : ℝ) < n + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have e2 : n ≤ ⌊x⌋₊ + 1 := by
      have : (n : ℝ) < ⌊x⌋₊ + 2 := by linarith
      have : n < ⌊x⌋₊ + 2 := by exact_mod_cast this
      omega
    omega
  have hg2 : HasSum g2 (∑ n ∈ S, g2 n) := hasSum_sum_of_ne_finset_zero hS
  have hg2le : ∑ n ∈ S, g2 n ≤ 2 * Real.log (x + 1) * C' := by
    have hterm : ∀ n ∈ S, g2 n ≤ Real.log (x + 1) * C' := by
      intro n _
      simp only [g2]
      split_ifs with hlt
      · apply mul_le_mul_of_nonneg_right _ hC'0
        refine vonMangoldt_le_log.trans ?_
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; simp; exact Real.log_nonneg (by linarith)
        · exact Real.log_le_log (by exact_mod_cast h) (by linarith [(abs_lt.1 hlt).2])
      · rw [mul_zero]
        have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
        positivity
    calc ∑ n ∈ S, g2 n ≤ ∑ n ∈ S, Real.log (x + 1) * C' := Finset.sum_le_sum hterm
      _ = S.card * (Real.log (x + 1) * C') := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (Real.log (x + 1) * C') := by
          gcongr
          · have : 0 ≤ Real.log (x + 1) := Real.log_nonneg (by linarith)
            positivity
          · exact_mod_cast Finset.card_le_two
      _ = 2 * Real.log (x + 1) * C' := by ring
  have hbound : ∀ n : ℕ, ‖a n - b n‖ ≤ g1 n + g2 n := by
    intro n
    simp only [a, b, g1, g2]
    rw [← mul_sub, norm_mul]
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [twistCoeff]
    have hn0 : (0 : ℝ) < n := by exact_mod_cast h
    have he := E4RH.perron_err_n x T hx hT n h
    have hΛ := vonMangoldt_nonneg (n := n)
    calc ‖twistCoeff χ n‖ * ‖(if (n : ℝ) ≤ x then (1 : ℂ) else 0) - E4RH.perronI 2 T (x / n)‖
        ≤ vonMangoldt n * ((x / n) ^ 2 * (x + 1) / (Real.pi * T) +
            (if |(n : ℝ) - x| < 1 then C' else 0)) :=
          mul_le_mul (norm_twistCoeff_le χ n) he (norm_nonneg _) hΛ
      _ = x ^ 2 * (x + 1) / (Real.pi * T) * (vonMangoldt n / (n : ℝ) ^ 2) +
            vonMangoldt n * (if |(n : ℝ) - x| < 1 then C' else 0) := by
          rw [div_pow]; field_simp
  have := tsum_of_norm_bounded (hg1.add hg2) hbound
  linarith

/-- **Explicit formula at real `x`.** -/
theorem explicit_twist_real (hgrh : DirichletLZerosOnLine) (hright : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 2 ≤ x) {T M L : ℝ} (hT : 2 ≤ T) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (S : Finset ℂ) (hS : (↑S : Set ℂ) = lineZeros χ (-T) T)
    (hgap : ∀ z ∈ lineZeros χ (-T) T, z.im ≠ T ∧ z.im ≠ -T)
    (hH : ∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖dLogL χ ((σ : ℂ) + (T : ℂ) * I)‖ ≤ M ∧ ‖dLogL χ ((σ : ℂ) - (T : ℂ) * I)‖ ≤ M)
    (hV : ∀ u ∈ Set.Icc (-T) T, ‖dLogL χ ((1 / 10 : ℂ) + (u : ℂ) * I)‖ ≤ L) :
    ‖psiTwist χ ⌊x⌋₊ + ∑ s ∈ S, E4RH.pk x s * (zeroMult χ s : ℂ)‖ ≤
      (E4RH.KΛ * x ^ 2 * (x + 1) / (Real.pi * T) +
        2 * Real.log (x + 1) * (1 + 4 * Real.log (T + 1) / Real.pi)) +
        1 / (2 * Real.pi) * (2 * ((19 / 10) * (M * x ^ 2 / T)) +
          L * x ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hT0 : 0 < T := by linarith
  let F := integrand χ x
  let J := perronTwist χ x T
  let Z := ∑ s ∈ S, E4RH.pk x s * (zeroMult χ s : ℂ)
  have hR : RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T) = -Z :=
    rect_twist hgrh hright χ hχ hx0 hT S hS hgap
  have hJ : J = (1 / (2 * Real.pi * I)) • VIntegral F 2 (-T) T := rfl
  have hRdef : RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T) = (1 / (2 * Real.pi * I)) •
      (HIntegral F (1 / 10) 2 (-T) - HIntegral F (1 / 10) 2 T + VIntegral F 2 (-T) T -
        VIntegral F (1 / 10) (-T) T) := by
    simp only [RectangleIntegral', RectangleIntegral, E4RH.rz, E4RH.rw']
  have hsplit : psiTwist χ ⌊x⌋₊ + Z = (psiTwist χ ⌊x⌋₊ - J) + (1 / (2 * Real.pi * I)) •
      (HIntegral F (1 / 10) 2 T - HIntegral F (1 / 10) 2 (-T) + VIntegral F (1 / 10) (-T) T) := by
    have hZ : Z = -(RectangleIntegral' F (E4RH.rz T) (E4RH.rw' T)) := by rw [hR, neg_neg]
    rw [hZ, hRdef, hJ]
    simp only [smul_eq_mul]
    ring
  have hH₁ := horizontal_edge_bound χ hx1 hT0 (abs_of_pos hT0) hM (fun σ h₁ h₂ => (hH σ h₁ h₂).1)
  have hH₂ := horizontal_edge_bound χ hx1 hT0 (by rw [abs_neg, abs_of_pos hT0]) hM
    (fun σ h₁ h₂ => by push_cast; rw [neg_mul, ← sub_eq_add_neg]; exact (hH σ h₁ h₂).2)
  have hV' := left_integral_bound χ hx0 hT0.le hL hV
  rw [hsplit]
  calc
    _ ≤ ‖psiTwist χ ⌊x⌋₊ - J‖ + ‖(1 / (2 * Real.pi * I)) •
        (HIntegral F (1 / 10) 2 T - HIntegral F (1 / 10) 2 (-T) + VIntegral F (1 / 10) (-T) T)‖ :=
        norm_add_le _ _
    _ ≤ _ := by
      rw [norm_smul, E4RH.norm_one_div_two_pi_I]
      apply add_le_add (psiTwist_perron_bound_real χ x T hx (by linarith))
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ ‖HIntegral F (1 / 10) 2 T‖ + ‖HIntegral F (1 / 10) 2 (-T)‖ +
            ‖VIntegral F (1 / 10) (-T) T‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
        _ ≤ _ := by linarith only [hH₁, hH₂, hV']

end

end DyadicGRH
