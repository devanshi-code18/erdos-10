import E4RH.Contour

/-!
# (S4) under RH: the explicit formula on a window, with error `≪ X^{1/10} log² X`

`explicit_window`: under RH there are `C, X₁` such that for every `X ≥ X₁` some
`T ∈ [X³, X³+1]` satisfies, for all `y ∈ [X, 3X]`,
`|ψ(y) - y + Σ_{0<β<1, |γ| ≤ T} m_ρ y^ρ/ρ| ≤ C X^{1/10} (log X)²`.

Route: truncated Perron at `Re s = 2` (`psi_perron_bound`), the residue theorem on
`[1/10, 2] × [-T, T]` (`rect_explicit`), Landau's lemma for `ζ'/ζ` on `Re s = 1/10` and on the
horizontal sides (`logDeriv_bound`), with `T` chosen away from the ordinates (`exists_good_T`).
-/

namespace E4RH

open Real Complex Finset Filter Topology MeasureTheory intervalIntegral

noncomputable section

lemma log_Bu_le (u : ℝ) (hu : 3 ≤ |u|) :
    Real.log (Bu u) ≤ (Real.log 3604 / Real.log 6 + 2) * Real.log (|u| + 3) := by
  have h6 : Real.log 6 ≤ Real.log (|u| + 3) := Real.log_le_log (by norm_num) (by linarith)
  have hl6 : 0 < Real.log 6 := Real.log_pos (by norm_num)
  have hB : Bu u ≤ 3604 * (|u| + 3) ^ 2 := by unfold Bu; nlinarith [abs_nonneg u]
  have hBpos : 0 < Bu u := by unfold Bu; positivity
  calc Real.log (Bu u) ≤ Real.log (3604 * (|u| + 3) ^ 2) := Real.log_le_log hBpos hB
    _ = Real.log 3604 + 2 * Real.log (|u| + 3) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ Real.log 3604 / Real.log 6 * Real.log (|u| + 3) + 2 * Real.log (|u| + 3) := by
        have : Real.log 3604 ≤ Real.log 3604 / Real.log 6 * Real.log (|u| + 3) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hl6]
          have := Real.log_nonneg (show (1 : ℝ) ≤ 3604 by norm_num); nlinarith
        linarith
    _ = _ := by ring

lemma crit_line (hRH : RiemannHypothesis) (s : ℂ) (hs : riemannZeta s = 0) (h0 : 0 < s.re)
    (h1 : s.re < 1) : s.re = 1 / 2 := by
  apply hRH s hs
  · rintro ⟨n, hn⟩
    have : s.re = -2 * (n + 1) := by rw [hn]; simp
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  · intro h; rw [h] at h1; simp at h1

/-- `ζ'/ζ` on the line `Re s = 1/10`, under RH: `≪ log(|u|+3)` -/
theorem left_line_bound (hRH : RiemannHypothesis) :
    ∃ ML : ℝ, 0 ≤ ML ∧ ∀ u : ℝ,
      ‖deriv riemannZeta ((1 / 10 : ℂ) + u * I) / riemannZeta ((1 / 10 : ℂ) + u * I)‖ ≤
        ML * Real.log (|u| + 3) := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  have hA0 := A_nonneg hA
  -- no zeros and no pole on the line
  have hnz : ∀ u : ℝ, riemannZeta ((1 / 10 : ℂ) + u * I) ≠ 0 := by
    intro u h
    have := crit_line hRH _ h (by simp) (by norm_num)
    norm_num at this
  have hn1 : ∀ u : ℝ, ((1 / 10 : ℂ) + u * I) ≠ 1 := by
    intro u h; have := congrArg Complex.re h; norm_num at this
  -- compact part
  have hcont : ContinuousOn (fun u : ℝ => deriv riemannZeta ((1 / 10 : ℂ) + u * I) /
      riemannZeta ((1 / 10 : ℂ) + u * I)) (Set.Icc (-3) 3) := by
    intro u _
    apply ContinuousAt.continuousWithinAt
    have hlin : ContinuousAt (fun u : ℝ => (1 / 10 : ℂ) + u * I) u := by fun_prop
    have h1 : ContinuousAt (fun s => deriv riemannZeta s) ((1 / 10 : ℂ) + u * I) :=
      (analyticAt_riemannZeta (hn1 u)).deriv.continuousAt
    have h2 : ContinuousAt riemannZeta ((1 / 10 : ℂ) + u * I) :=
      (analyticAt_riemannZeta (hn1 u)).continuousAt
    exact (ContinuousAt.comp (g := fun s => deriv riemannZeta s)
      (f := fun u : ℝ => (1 / 10 : ℂ) + u * I) h1 hlin).div
      (ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ => (1 / 10 : ℂ) + u * I) h2 hlin)
      (hnz u)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 3)).exists_bound_of_continuousOn hcont
  set c1 := KL * (Real.log 3604 / Real.log 6 + 2) + 5 * A
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hKL : 0 ≤ KL := by
    unfold KL
    have : 0 < Real.log ((99 / 100 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (99 / 100) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
    positivity
  have hc1 : 0 ≤ c1 := by
    have : 0 ≤ Real.log 3604 / Real.log 6 := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 3604 by norm_num)
      have := Real.log_pos (show (1 : ℝ) < 6 by norm_num); positivity
    positivity
  refine ⟨max c1 (max M0 0 / Real.log 3), le_max_of_le_left hc1, fun u => ?_⟩
  have hlog : Real.log 3 ≤ Real.log (|u| + 3) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg u])
  have hlpos : 0 < Real.log (|u| + 3) := lt_of_lt_of_le hl3 hlog
  rcases lt_or_ge |u| 3 with hu | hu
  · have hb := hM0 u ⟨by linarith [neg_abs_le u], by linarith [le_abs_self u]⟩
    calc _ ≤ max M0 0 := hb.trans (le_max_left _ _)
      _ = max M0 0 / Real.log 3 * Real.log 3 := by field_simp
      _ ≤ max M0 0 / Real.log 3 * Real.log (|u| + 3) := by
          gcongr
      _ ≤ _ := by gcongr; exact le_max_right _ _
  · have hs : ‖((1 / 10 : ℂ) + u * I) - s0 u‖ ≤ 37 / 40 := by
      simp only [s0]
      rw [show (1 / 10 : ℂ) + u * I - (51 / 50 + I * u) = ((-23 / 25 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]
      norm_num [abs_of_neg]
    have hb := logDeriv_bound hRH A hA u hu _ hs (hnz u) (2 / 5) (by norm_num) (by
      intro ρ hρ hd
      have hre := (zero_near_s0 hRH u ρ hρ hd).1
      have := Complex.abs_re_le_norm ((1 / 10 : ℂ) + u * I - ρ)
      simp only [sub_re, add_re, hre] at this; simp at this; norm_num at this
      linarith)
    calc _ ≤ KL * Real.log (Bu u) + 2 * A * Real.log (|u| + 3) / (2 / 5) := hb
      _ ≤ KL * ((Real.log 3604 / Real.log 6 + 2) * Real.log (|u| + 3)) +
            5 * A * Real.log (|u| + 3) := by
          gcongr
          · exact log_Bu_le u hu
          · linarith
      _ = c1 * Real.log (|u| + 3) := by ring
      _ ≤ _ := by gcongr; exact le_max_left _ _

/-- `ζ'/ζ` on a horizontal segment `σ + it`, `σ ∈ [1/10, 2]`, at a height `t` with `|γ - t| ≥ δ`
for all nontrivial zeros, under RH -/
theorem horiz_bound (hRH : RiemannHypothesis) (C32 : ℝ)
    (hC32 : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖deriv riemannZeta s / riemannZeta s‖ ≤ C32)
    (A : ℝ) (hA : ∀ T : ℝ,
      riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
        A * Real.log (|T| + 2))
    (t δ : ℝ) (ht : 3 ≤ |t|) (hδ : 0 < δ)
    (hgap : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → δ ≤ |ρ.im - t|)
    (σ : ℝ) (hσ1 : 1 / 10 ≤ σ) (hσ2 : σ ≤ 2) :
    ‖deriv riemannZeta (σ + t * I) / riemannZeta (σ + t * I)‖ ≤
      C32 + KL * Real.log (Bu t) + 2 * A * Real.log (|t| + 3) / δ := by
  have hA0 := A_nonneg hA
  have hKL : 0 ≤ KL := by
    unfold KL
    have : 0 < Real.log ((99 / 100 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (99 / 100) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
    positivity
  have hC320 : 0 ≤ C32 := (norm_nonneg _).trans (hC32 2 (by norm_num))
  have hlogB : 0 ≤ Real.log (Bu t) := Real.log_nonneg (by unfold Bu; nlinarith [abs_nonneg t])
  have hlog3 : 0 ≤ Real.log (|t| + 3) := Real.log_nonneg (by linarith [abs_nonneg t])
  have hrest : 0 ≤ KL * Real.log (Bu t) + 2 * A * Real.log (|t| + 3) / δ := by positivity
  rcases le_or_gt (3 / 2) σ with h32 | h32
  · have := hC32 (σ + t * I) (by simp; linarith)
    linarith
  · have hnz : riemannZeta (σ + t * I) ≠ 0 := by
      intro h
      have hre1 : (σ + t * I : ℂ).re < 1 := by
        by_contra hc; push_neg at hc; exact riemannZeta_ne_zero_of_one_le_re hc h
      have := hgap _ h (by simp; linarith) hre1
      simp at this; linarith
    have hs : ‖((σ : ℂ) + t * I) - s0 t‖ ≤ 37 / 40 := by
      simp only [s0]
      rw [show (σ : ℂ) + t * I - (51 / 50 + I * t) = ((σ - 51 / 50 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith
    have hb := logDeriv_bound hRH A hA t ht _ hs hnz δ hδ (by
      intro ρ hρ hd
      have hmem := (zero_near_s0 hRH t ρ hρ hd).2
      have hz := (mem_Z _ _ _).1 hmem
      have hg := hgap ρ hρ hz.1 hz.2.1
      have := Complex.abs_im_le_norm ((σ : ℂ) + t * I - ρ)
      simp only [sub_im, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add] at this
      rw [abs_sub_comm] at this
      linarith)
    linarith

lemma norm_wgt (y : ℝ) (hy : 0 < y) (s : ℂ) : ‖wgt y s‖ = y ^ s.re / ‖s‖ := by
  rw [wgt, norm_div, norm_cpow_eq_rpow_re_of_pos hy]

lemma norm_FF (y : ℝ) (hy : 0 < y) (s : ℂ) :
    ‖FF y s‖ = ‖deriv riemannZeta s / riemannZeta s‖ * (y ^ s.re / ‖s‖) := by
  rw [FF, norm_mul, norm_wgt y hy, neg_div, norm_neg]

/-- **the explicit formula at one `(y, T)`**, with all error terms -/
theorem explicit_at (hRH : RiemannHypothesis) (ML : ℝ) (hML0 : 0 ≤ ML)
    (hML : ∀ u : ℝ, ‖deriv riemannZeta ((1 / 10 : ℂ) + u * I) /
      riemannZeta ((1 / 10 : ℂ) + u * I)‖ ≤ ML * Real.log (|u| + 3))
    (MH T : ℝ) (hT : 3 ≤ T)
    (hgapT : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T)
    (hH : ∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH)
    (y : ℝ) (hy : 2 ≤ y) :
    ‖((Chebyshev.psi y : ℝ) : ℂ) - y + ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ≤
      (KΛ * y ^ 2 * (y + 1) / (π * T) + 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π)) +
      1 / (2 * π) * (2 * ((19 / 10) * (MH * y ^ 2 / T)) +
        ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) := by
  have hy0 : 0 < y := by linarith
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  have hMH : 0 ≤ MH := (norm_nonneg _).trans (hH 1 (by norm_num) (by norm_num)).1
  -- Perron
  have hP := psi_perron_bound y T hy (by linarith)
  -- residue theorem
  have hR := rect_explicit hRH y T hy0 (by linarith) hgapT
  have hJ : psiJ y T = (1 / (2 * π * I)) • VIntegral (FF y) 2 (-T) T := by
    unfold psiJ VIntegral'
    congr 2
    funext s; simp only [FF, wgt, neg_div]
  have hRdef : RectangleIntegral' (FF y) (rz T) (rw' T) = (1 / (2 * π * I)) •
      (HIntegral (FF y) (1 / 10) 2 (-T) - HIntegral (FF y) (1 / 10) 2 T +
        VIntegral (FF y) 2 (-T) T - VIntegral (FF y) (1 / 10) (-T) T) := by
    simp only [RectangleIntegral', RectangleIntegral, rz, rw']
  have hdec : ((Chebyshev.psi y : ℝ) : ℂ) - y + ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
      (((Chebyshev.psi y : ℝ) : ℂ) - psiJ y T) + (1 / (2 * π * I)) •
        (HIntegral (FF y) (1 / 10) 2 T - HIntegral (FF y) (1 / 10) 2 (-T) +
          VIntegral (FF y) (1 / 10) (-T) T) := by
    have e1 : ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ) =
        ∑ ρ ∈ Z (-T) T, wgt y ρ * (riemannZeta.order ρ : ℂ) := rfl
    rw [e1]
    have e2 : ∑ ρ ∈ Z (-T) T, wgt y ρ * (riemannZeta.order ρ : ℂ) =
        (y : ℂ) - RectangleIntegral' (FF y) (rz T) (rw' T) := by rw [hR]; ring
    rw [e2, hRdef, hJ]
    simp only [smul_eq_mul]
    ring
  rw [hdec]
  -- horizontal sides
  have hHor : ∀ t : ℝ, |t| = T → (∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ ≤ MH) →
      ‖HIntegral (FF y) (1 / 10) 2 t‖ ≤ (19 / 10) * (MH * y ^ 2 / T) := by
    intro t ht hb
    unfold HIntegral
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 1 / 10) (b := 2)
      (C := MH * y ^ 2 / T) (f := fun σ : ℝ => FF y ((σ : ℂ) + (t : ℂ) * I)) (by
        intro σ hσ
        rw [Set.uIoc_of_le (by norm_num)] at hσ
        rw [norm_FF y hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        have h1 := hb σ hσ.1.le hσ.2
        have h2 : y ^ σ ≤ y ^ 2 := by
          calc y ^ σ ≤ y ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ.2
            _ = y ^ 2 := rpow_two_eq y
        have h3 : T ≤ ‖(σ : ℂ) + (t : ℂ) * I‖ := by
          have := Complex.abs_im_le_norm ((σ : ℂ) + (t : ℂ) * I); simp at this; linarith
        calc ‖deriv riemannZeta ((σ : ℂ) + (t : ℂ) * I) / riemannZeta ((σ : ℂ) + (t : ℂ) * I)‖ *
              (y ^ σ / ‖(σ : ℂ) + (t : ℂ) * I‖) ≤ MH * (y ^ 2 / T) := by
              gcongr
            _ = MH * y ^ 2 / T := by ring)
    rw [show |(2 : ℝ) - 1 / 10| = 19 / 10 by norm_num] at this
    linarith
  have hH1 := hHor T (abs_of_pos hT0) (fun σ h1 h2 => (hH σ h1 h2).1)
  have hH2 := hHor (-T) (by rw [abs_neg, abs_of_pos hT0]) (fun σ h1 h2 => (hH σ h1 h2).2)
  -- the left side
  have hV : ‖VIntegral (FF y) (1 / 10) (-T) T‖ ≤
      ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1)) := by
    unfold VIntegral
    rw [norm_smul, Complex.norm_I, one_mul]
    have hb : ‖∫ u in -T..T, FF y (((1 / 10 : ℝ) : ℂ) + u * I)‖ ≤
        ∫ u in -T..T, ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) *
          (1 / Real.sqrt ((1 / 10) ^ 2 + u ^ 2)) := by
      apply intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      · refine Eventually.of_forall (fun u hu => ?_)
        rw [Set.mem_Ioc] at hu
        rw [norm_FF y hy0]
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero]
        have hn : ‖(((1 / 10 : ℝ) : ℂ) + u * I)‖ = Real.sqrt ((1 / 10) ^ 2 + u ^ 2) := by
          rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
        have h1 := hML u
        have e : (((1 / 10 : ℝ) : ℂ) + u * I) = (1 / 10 : ℂ) + u * I := by push_cast; ring
        rw [e] at hn ⊢
        have hlog : ML * Real.log (|u| + 3) ≤ ML * Real.log (T + 3) := by
          apply mul_le_mul_of_nonneg_left _ hML0
          apply Real.log_le_log (by positivity)
          have : |u| ≤ T := abs_le.2 ⟨by linarith [hu.1], hu.2⟩
          linarith
        rw [hn]
        have hsq : 0 < Real.sqrt ((1 / 10) ^ 2 + u ^ 2) := Real.sqrt_pos.2 (by positivity)
        calc ‖deriv riemannZeta ((1 / 10 : ℂ) + u * I) / riemannZeta ((1 / 10 : ℂ) + u * I)‖ *
              (y ^ ((1 / 10 : ℝ)) / Real.sqrt ((1 / 10) ^ 2 + u ^ 2))
            ≤ ML * Real.log (T + 3) * (y ^ ((1 / 10 : ℝ)) / Real.sqrt ((1 / 10) ^ 2 + u ^ 2)) := by
              gcongr; exact h1.trans hlog
          _ = _ := by ring
      · apply ContinuousOn.intervalIntegrable
        apply continuousOn_const.mul
        apply ContinuousOn.div continuousOn_const
        · exact (continuous_const.add (continuous_pow 2)).sqrt.continuousOn
        · intro t _; positivity
    rw [intervalIntegral.integral_const_mul, integral_inv_sqrt (1 / 10) T (by norm_num)] at hb
    have ha := arsinh_le_log (T / (1 / 10)) (by positivity)
    have hc : 0 ≤ ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ T + 3 by linarith); positivity
    calc _ ≤ ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.arsinh (T / (1 / 10))) := hb
      _ ≤ _ := by gcongr
  -- combine
  calc _ ≤ ‖((Chebyshev.psi y : ℝ) : ℂ) - psiJ y T‖ + ‖(1 / (2 * π * I)) •
        (HIntegral (FF y) (1 / 10) 2 T - HIntegral (FF y) (1 / 10) 2 (-T) +
          VIntegral (FF y) (1 / 10) (-T) T)‖ := norm_add_le _ _
    _ ≤ _ := by
        rw [norm_smul, norm_one_div_two_pi_I]
        gcongr
        calc _ ≤ ‖HIntegral (FF y) (1 / 10) 2 T‖ + ‖HIntegral (FF y) (1 / 10) 2 (-T)‖ +
              ‖VIntegral (FF y) (1 / 10) (-T) T‖ := by
              refine (norm_add_le _ _).trans ?_; gcongr; exact norm_sub_le _ _
          _ ≤ _ := by linarith

lemma KΛ_nonneg : 0 ≤ KΛ := tsum_nonneg (fun n => div_nonneg
  ArithmeticFunction.vonMangoldt_nonneg (by positivity))

/-- elementary logarithm bounds for `X ≥ 5`, `X³ ≤ T ≤ X³ + 1`, `X ≤ y ≤ 3X` -/
lemma log_bounds2 (X T y : ℝ) (hX : 5 ≤ X) (hT1 : X ^ 3 ≤ T) (hT2 : T ≤ X ^ 3 + 1)
    (hy1 : X ≤ y) (hy2 : y ≤ 3 * X) :
    Real.log (T + 1) ≤ 4 * Real.log X ∧ Real.log (T + 3) ≤ 4 * Real.log X ∧
    Real.log (X ^ 3 + 4) ≤ 4 * Real.log X ∧
    Real.log (2 * (T / (1 / 10)) + 1) ≤ 5 * Real.log X ∧ Real.log (y + 1) ≤ 2 * Real.log X := by
  have hX0 : 0 < X := by linarith
  have hpow : ∀ (a : ℝ) (k : ℕ), 0 < a → a ≤ X ^ k → Real.log a ≤ k * Real.log X := by
    intro a k ha hak; rw [← Real.log_pow]; exact Real.log_le_log ha hak
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; linarith
  have h4 : 5 * X ^ 3 ≤ X ^ 4 := by
    have e : X ^ 4 = X * X ^ 3 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hX (by positivity)
  have h5 : 25 * X ^ 3 ≤ X ^ 5 := by
    have e : X ^ 5 = X ^ 2 * X ^ 3 := by ring
    rw [e]; apply mul_le_mul_of_nonneg_right _ (by positivity); nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have := hpow (T + 1) 4 (by linarith) (by linarith); push_cast at this; linarith
  · have := hpow (T + 3) 4 (by linarith) (by linarith); push_cast at this; linarith
  · have := hpow (X ^ 3 + 4) 4 (by linarith) (by linarith); push_cast at this; linarith
  · have e : 2 * (T / (1 / 10)) + 1 = 20 * T + 1 := by ring
    rw [e]
    have := hpow (20 * T + 1) 5 (by linarith) (by linarith); push_cast at this; linarith
  · have := hpow (y + 1) 2 (by linarith) (by nlinarith); push_cast at this; linarith

/-- **(S4) under RH, on a window**: there are `C, X₁` such that for every `X ≥ X₁` some
`T ∈ [X³, X³+1]` gives `|ψ(y) - y + Σ_{|γ| ≤ T} m_ρ y^ρ/ρ| ≤ C X^{1/10} (log X)²` for all
`y ∈ [X, 3X]`. -/
theorem explicit_window (hRH : RiemannHypothesis) :
    ∃ C X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X → ∃ T : ℝ, X ^ 3 ≤ T ∧ T ≤ X ^ 3 + 1 ∧
      ∀ y ∈ Set.Icc X (3 * X), ‖((Chebyshev.psi y : ℝ) : ℂ) - y +
        ∑ ρ ∈ Z (-T) T, (y : ℂ) ^ ρ / ρ * (riemannZeta.order ρ : ℂ)‖ ≤
          C * X ^ (1 / 10 : ℝ) * Real.log X ^ 2 := by
  obtain ⟨A, hA⟩ := localZeroCount_of_RH hRH
  have hA0 := A_nonneg hA
  obtain ⟨ML, hML0, hML⟩ := left_line_bound hRH
  obtain ⟨C32, hC32⟩ := LogDerivZetaBdd_of_Re_ge_three_halves
  have hC320 : 0 ≤ C32 := (norm_nonneg _).trans (hC32 2 (by norm_num))
  have hKL : 0 ≤ KL := by
    unfold KL
    have : 0 < Real.log ((99 / 100 : ℝ) / (97 / 100)) := Real.log_pos (by norm_num)
    have : (0 : ℝ) < (99 / 100) ^ 2 / (97 / 100) - 97 / 100 := by norm_num
    positivity
  set cB := Real.log 3604 / Real.log 6 + 2 with hcB
  have hcB0 : 0 ≤ cB := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 3604 by norm_num)
    have := Real.log_pos (show (1 : ℝ) < 6 by norm_num); positivity
  set cH := C32 + 4 * KL * cB + 8 * A * (64 * A + 4) with hcH
  have hcH0 : 0 ≤ cH := by positivity
  have hpi := Real.pi_pos
  refine ⟨36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML, 5, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  have hL1 : 1 ≤ Real.log X := by
    have : Real.exp 1 ≤ X := by have := Real.exp_one_lt_d9; linarith
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) this
  set L := Real.log X with hLdef
  have hx3 : (125 : ℝ) ≤ X ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hX 3; norm_num at this; linarith
  obtain ⟨T, hT1, hT2, hgap⟩ := exists_good_T hRH A hA (X ^ 3) (by linarith)
  set δ := 1 / (4 * (4 * A * Real.log (X ^ 3 + 4) + 1))
  have hδ0 : 0 < δ := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ X ^ 3 + 4 by linarith); positivity
  have hT3 : 3 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  set MH := C32 + KL * Real.log (Bu T) + 2 * A * Real.log (T + 3) / δ with hMHdef
  have hH : ∀ σ : ℝ, 1 / 10 ≤ σ → σ ≤ 2 →
      ‖deriv riemannZeta ((σ : ℂ) + (T : ℂ) * I) / riemannZeta ((σ : ℂ) + (T : ℂ) * I)‖ ≤ MH ∧
      ‖deriv riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I) /
        riemannZeta ((σ : ℂ) + ((-T : ℝ) : ℂ) * I)‖ ≤ MH := by
    intro σ h1 h2
    constructor
    · have := horiz_bound hRH C32 hC32 A hA T δ (by rw [abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => (hgap ρ hρ a b).1) σ h1 h2
      rw [abs_of_pos hT0] at this; exact this
    · have := horiz_bound hRH C32 hC32 A hA (-T) δ (by rw [abs_neg, abs_of_pos hT0]; exact hT3) hδ0
        (fun ρ hρ a b => by rw [sub_neg_eq_add]; exact (hgap ρ hρ a b).2) σ h1 h2
      have e1 : Bu (-T) = Bu T := by simp [Bu]
      rw [e1, abs_neg, abs_of_pos hT0] at this; exact this
  have hgapT : ∀ ρ : ℂ, riemannZeta ρ = 0 → 0 < ρ.re → ρ.re < 1 → ρ.im ≠ T ∧ ρ.im ≠ -T := by
    intro ρ hρ a b
    obtain ⟨g1, g2⟩ := hgap ρ hρ a b
    constructor
    · intro h; rw [h, sub_self, abs_zero] at g1; linarith
    · intro h; rw [h, neg_add_cancel, abs_zero] at g2; linarith
  obtain ⟨b1, b2, b3, b4, b5⟩ := log_bounds2 X T X hX hT1 hT2 le_rfl (by linarith)
  rw [← hLdef] at b1 b2 b3 b4 b5
  -- the bound on `MH`
  have hMH : MH ≤ cH * L ^ 2 := by
    have hBu := log_Bu_le T (by rw [abs_of_pos hT0]; exact hT3)
    rw [abs_of_pos hT0] at hBu
    have hδinv : 1 / δ ≤ (64 * A + 4) * L := by
      simp only [δ, one_div_one_div]; nlinarith
    have hLL : L ≤ L ^ 2 := by nlinarith
    have h1 : KL * Real.log (Bu T) ≤ 4 * KL * cB * L ^ 2 := by
      have : Real.log (Bu T) ≤ cB * (4 * L) := hBu.trans (by gcongr)
      calc KL * Real.log (Bu T) ≤ KL * (cB * (4 * L)) := by gcongr
        _ = 4 * KL * cB * L := by ring
        _ ≤ 4 * KL * cB * L ^ 2 := by gcongr
    have h2 : 2 * A * Real.log (T + 3) / δ ≤ 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [div_eq_mul_one_div]
      have hl0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith)
      calc 2 * A * Real.log (T + 3) * (1 / δ) ≤ 2 * A * (4 * L) * ((64 * A + 4) * L) := by
            gcongr
        _ = 8 * A * (64 * A + 4) * L ^ 2 := by ring
    have h3 : C32 ≤ C32 * L ^ 2 := le_mul_of_one_le_right hC320 (by nlinarith)
    have e : cH * L ^ 2 = C32 * L ^ 2 + 4 * KL * cB * L ^ 2 + 8 * A * (64 * A + 4) * L ^ 2 := by
      rw [hcH]; ring
    rw [hMHdef, e]
    linarith
  refine ⟨T, hT1, hT2, fun y hy => ?_⟩
  have hy2 : 2 ≤ y := by linarith only [hy.1, hX]
  have hE := explicit_at hRH ML hML0 hML MH T hT3 hgapT hH y hy2
  refine hE.trans ?_
  obtain ⟨c1, c2, c3, c4, c5⟩ := log_bounds2 X T y hX hT1 hT2 hy.1 hy.2
  rw [← hLdef] at c1 c2 c3 c4 c5
  have hX10 : 1 ≤ X ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hy10 : y ^ (1 / 10 : ℝ) ≤ 3 * X ^ (1 / 10 : ℝ) := by
    calc y ^ (1 / 10 : ℝ) ≤ (3 * X) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by linarith) hy.2 (by norm_num)
      _ = 3 ^ (1 / 10 : ℝ) * X ^ (1 / 10 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 3 * X ^ (1 / 10 : ℝ) := by
          have : (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 := by
            calc (3 : ℝ) ^ (1 / 10 : ℝ) ≤ 3 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 3 := Real.rpow_one 3
          exact mul_le_mul_of_nonneg_right this (by positivity)
  have hL2 : 1 ≤ L ^ 2 := by nlinarith only [hL1]
  set W := X ^ (1 / 10 : ℝ) * L ^ 2 with hW
  have hW1 : 1 ≤ W := by
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * L ^ 2 := mul_le_mul hX10 hL2 (by norm_num) (by linarith)
  have hL2W : L ^ 2 ≤ W := by
    calc L ^ 2 = 1 * L ^ 2 := by ring
      _ ≤ X ^ (1 / 10 : ℝ) * L ^ 2 := by gcongr
  have hK := KΛ_nonneg
  -- the Perron term
  have hP1 : KΛ * y ^ 2 * (y + 1) / (π * T) ≤ 36 * KΛ / π * W := by
    have hy2' : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
    have hy1' : y + 1 ≤ 4 * X := by linarith only [hy.2, hX]
    have h36 : y ^ 2 * (y + 1) ≤ 36 * T := by
      calc y ^ 2 * (y + 1) ≤ 9 * X ^ 2 * (4 * X) := by gcongr
        _ = 36 * X ^ 3 := by ring
        _ ≤ 36 * T := by linarith only [hT1]
    calc KΛ * y ^ 2 * (y + 1) / (π * T) = KΛ * (y ^ 2 * (y + 1)) / (π * T) := by ring
      _ ≤ KΛ * (36 * T) / (π * T) := by gcongr
      _ = 36 * KΛ / π := by field_simp
      _ ≤ 36 * KΛ / π * W := le_mul_of_one_le_right (by positivity) hW1
  have hP2 : 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π) ≤ (4 + 64 / π) * W := by
    have hl0 : 0 ≤ Real.log (y + 1) := Real.log_nonneg (by linarith only [hy2])
    have hlT : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith only [hT0])
    have hLL : L ≤ L ^ 2 := by nlinarith only [hL1]
    have h1 : 1 + 4 * Real.log (T + 1) / π ≤ 1 + 4 * (4 * L) / π := by
      have := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left c1 (by norm_num : (0 : ℝ) ≤ 4))
        hpi.le
      linarith
    calc 2 * Real.log (y + 1) * (1 + 4 * Real.log (T + 1) / π)
        ≤ 2 * (2 * L) * (1 + 4 * (4 * L) / π) :=
          mul_le_mul (mul_le_mul_of_nonneg_left c5 (by norm_num)) h1 (by positivity) (by positivity)
      _ = 4 * L + 64 / π * (L * L) := by ring
      _ ≤ 4 * L ^ 2 + 64 / π * L ^ 2 := by
          have : L * L = L ^ 2 := by ring
          rw [this]; gcongr
      _ = (4 + 64 / π) * L ^ 2 := by ring
      _ ≤ (4 + 64 / π) * W := by gcongr
  -- the horizontal and left terms
  have hMH0 : 0 ≤ MH := (norm_nonneg _).trans (hH 1 (by norm_num) (by norm_num)).1
  have hQ1 : MH * y ^ 2 / T ≤ 9 * cH * W := by
    have h9 : y ^ 2 / T ≤ 9 := by
      rw [div_le_iff₀ hT0]
      have : y ^ 2 ≤ 9 * X ^ 2 := by nlinarith only [hy.1, hy.2, hX]
      have hx2 : X ^ 2 ≤ X ^ 3 := by nlinarith only [hX]
      linarith only [this, hx2, hT1]
    calc MH * y ^ 2 / T = MH * (y ^ 2 / T) := by ring
      _ ≤ (cH * L ^ 2) * 9 := mul_le_mul hMH h9 (by positivity) (by positivity)
      _ = 9 * cH * L ^ 2 := by ring
      _ ≤ 9 * cH * W := by gcongr
  have hQ2 : ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1)) ≤
      120 * ML * W := by
    have h0 : 0 ≤ Real.log (T + 3) := Real.log_nonneg (by linarith only [hT0])
    have h0' : 0 ≤ Real.log (2 * (T / (1 / 10)) + 1) := Real.log_nonneg (by
      have : 0 ≤ T / (1 / 10) := by positivity
      linarith only [this])
    calc ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))
        ≤ ML * (4 * L) * (3 * X ^ (1 / 10 : ℝ)) * (2 * (5 * L)) := by gcongr
      _ = 120 * ML * W := by rw [hW]; ring
  have hQ : 1 / (2 * π) * (2 * ((19 / 10) * (MH * y ^ 2 / T)) +
        ML * Real.log (T + 3) * y ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) ≤
      (171 / (10 * π) * cH + 60 / π * ML) * W := by
    calc _ ≤ 1 / (2 * π) * (2 * ((19 / 10) * (9 * cH * W)) + 120 * ML * W) := by gcongr
      _ = (171 / (10 * π) * cH + 60 / π * ML) * W := by field_simp; ring
  have e : (36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML) *
      X ^ (1 / 10 : ℝ) * L ^ 2 = (36 * KΛ / π + (4 + 64 / π) + 171 / (10 * π) * cH + 60 / π * ML) * W := by
    rw [hW]; ring
  rw [e]
  linarith

end

end E4RH
