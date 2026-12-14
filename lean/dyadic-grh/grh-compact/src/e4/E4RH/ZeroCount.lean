import E4RH.ZeroSums
import PrimeNumberTheoremAnd.ZetaBounds

/-!
# (S1) The local zero count, under RH

`localZeroCount_of_RH : RiemannHypothesis → LocalZeroCount`.

Jensen's inequality (Mathlib `AnalyticOnNhd.sum_divisor_le`) for `ζ` on the disks
`|s - (3 + i(T+1/2))| ≤ 2.55 < 2.75`: under RH the zeros with `T ≤ γ ≤ T+1` lie on `Re s = 1/2`,
inside the smaller disk; the larger disk stays in `Re s ≥ 1/4`, where the Euler–Maclaurin
representation (PNT+ `Zeta0EqZeta`, `ZetaBnd_aux1b`) gives `|ζ(s)| ≤ 2 + 4|s|`; at the center
`|ζ(3+it)| ≥ 1/(14 + 8|t|)` (PNT+ `ZetaLowerBound2`, the 3-4-1 inequality).
-/

namespace E4RH

open Real Complex Finset MeasureTheory Metric

noncomputable section

/-- `|ζ(s)| ≤ 2 + 4|s|` for `Re s ≥ 1/4`, `|1 - s| ≥ 2` -/
lemma zeta_upper (s : ℂ) (h1 : 1 / 4 ≤ s.re) (h2 : 2 ≤ ‖1 - s‖) :
    ‖riemannZeta s‖ ≤ 2 + 4 * ‖s‖ := by
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h2; norm_num at h2
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have hre : 0 < s.re := by linarith
  have e := Zeta0EqZeta (N := 1) one_pos hre hs1
  rw [← e, riemannZeta0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Complex.zero_cpow hs0, div_zero, zero_add, Complex.one_cpow, div_one]
  have hI := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hre
  rw [Complex.re_add_im] at hI
  simp only [Nat.cast_one, Real.one_rpow] at hI
  have h1s : ‖(1 : ℂ) - s‖ ≠ 0 := by linarith
  calc ‖1 + -1 / (1 - s) + -1 / 2 + s * ∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖-1 / (1 - s)‖ + ‖(-1 / 2 : ℂ)‖ +
          ‖s‖ * ‖∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 + 1 / 2 + 1 / 2 + ‖s‖ * 4 := by
        have a1 : ‖(-1 : ℂ) / (1 - s)‖ ≤ 1 / 2 := by
          rw [norm_div, norm_neg, norm_one, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have a2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have a3 : ‖∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤ 4 := by
          refine hI.trans ?_
          rw [div_le_iff₀ hre]; linarith
        rw [norm_one, a2]
        gcongr
    _ = 2 + 4 * ‖s‖ := by ring

/-- `|ζ(3 + it)| ≥ 1/(14 + 8|t|)` -/
lemma zeta_lower (t : ℝ) : 1 / (14 + 8 * |t|) ≤ ‖riemannZeta (3 + t * I)‖ := by
  have hL := ZetaLowerBound2 (σ := 3) (t := t) (by norm_num)
  have b3 : ‖riemannZeta (3 : ℝ)‖ ≤ 14 := by
    have := zeta_upper ((3 : ℝ) : ℂ) (by simp; norm_num) (by
      rw [show (1 : ℂ) - ((3 : ℝ) : ℂ) = ((-2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real]
      norm_num)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at this; linarith
  have b2 : ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ ≤ 14 + 8 * |t| := by
    have hre : (((3 : ℝ) : ℂ) + 2 * t * I).re = 3 := by simp
    have := zeta_upper (((3 : ℝ) : ℂ) + 2 * t * I) (by rw [hre]; norm_num) (by
      have h := Complex.abs_re_le_norm (1 - (((3 : ℝ) : ℂ) + 2 * t * I))
      have : (1 - (((3 : ℝ) : ℂ) + 2 * t * I)).re = -2 := by simp; norm_num
      have e2 : |(1 - (((3 : ℝ) : ℂ) + 2 * t * I)).re| = 2 := by rw [this]; norm_num
      linarith)
    have hn : ‖((3 : ℝ) : ℂ) + 2 * t * I‖ ≤ 3 + 2 * |t| := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
      simp [Real.norm_eq_abs]
    linarith
  have hb0 : 0 < ‖riemannZeta (3 : ℝ)‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_lt_re (by simp)
  have hb20 : 0 < ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_lt_re (by simp)
  have hK : 0 < 14 + 8 * |t| := by positivity
  have h1 : ‖riemannZeta (3 : ℝ)‖ ^ ((3 : ℝ) / 4) ≤ (14 + 8 * |t|) ^ ((3 : ℝ) / 4) :=
    Real.rpow_le_rpow hb0.le (by linarith [abs_nonneg t]) (by norm_num)
  have h2 : ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4) ≤ (14 + 8 * |t|) ^ ((1 : ℝ) / 4) :=
    Real.rpow_le_rpow hb20.le b2 (by norm_num)
  have hprod : ‖riemannZeta (3 : ℝ)‖ ^ ((3 : ℝ) / 4) * ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4)
      ≤ 14 + 8 * |t| := by
    calc _ ≤ (14 + 8 * |t|) ^ ((3 : ℝ) / 4) * (14 + 8 * |t|) ^ ((1 : ℝ) / 4) :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 14 + 8 * |t| := by rw [← Real.rpow_add hK]; norm_num
  have hpos : 0 < ‖riemannZeta (3 : ℝ)‖ ^ ((3 : ℝ) / 4) *
      ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4) := by positivity
  calc 1 / (14 + 8 * |t|) ≤ 1 / (‖riemannZeta (3 : ℝ)‖ ^ ((3 : ℝ) / 4) *
        ‖riemannZeta ((3 : ℝ) + 2 * t * I)‖ ^ ((1 : ℝ) / 4)) :=
        one_div_le_one_div_of_le hpos hprod
    _ ≤ ‖riemannZeta ((3 : ℝ) + t * I)‖ := hL
    _ = ‖riemannZeta (3 + t * I)‖ := by norm_num

/-- Jensen's inequality on the disks around `3 + i t₀` -/
lemma jensen_count (t0 : ℝ) (ht0 : 19 / 4 ≤ |t0|) :
    ((∑ᶠ u, MeromorphicOn.divisor riemannZeta (closedBall (3 + t0 * I) |(51 / 20 : ℝ)|) u : ℤ) : ℝ) ≤
      (Real.log (26 + 4 * |t0|) + Real.log (14 + 8 * |t0|)) / Real.log ((11 / 4) / (51 / 20)) := by
  set c : ℂ := 3 + t0 * I with hc
  have hcre : c.re = 3 := by simp [hc]
  have hcim : c.im = t0 := by simp [hc]
  have hR : |(11 / 4 : ℝ)| = 11 / 4 := abs_of_pos (by norm_num)
  have hnot1 : ∀ z ∈ closedBall c |(11 / 4 : ℝ)|, z ≠ 1 := by
    intro z hz h1
    rw [h1, mem_closedBall, hR, dist_comm, dist_eq_norm] at hz
    have := Complex.abs_im_le_norm (c - 1)
    simp only [sub_im, one_im, sub_zero, hcim] at this
    linarith
  have han : AnalyticOnNhd ℂ riemannZeta (closedBall c |(11 / 4 : ℝ)|) :=
    riemannZeta_analyticOn_compl_one.mono (fun z hz => hnot1 z hz)
  have hc0 : riemannZeta c ≠ 0 := riemannZeta_ne_zero_of_one_lt_re (by rw [hcre]; norm_num)
  have hM : (1 : ℝ) ≤ 26 + 4 * |t0| := by linarith [abs_nonneg t0]
  have hbound : ∀ z ∈ sphere c |(11 / 4 : ℝ)|, ‖riemannZeta z‖ ≤ 26 + 4 * |t0| := by
    intro z hz
    rw [mem_sphere, hR, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    have him := Complex.abs_im_le_norm (z - c)
    rw [hz] at hre him
    simp only [sub_re, sub_im, hcre, hcim] at hre him
    have h1 : 1 / 4 ≤ z.re := by linarith [neg_abs_le (z.re - 3)]
    have h2 : 2 ≤ ‖1 - z‖ := by
      have := Complex.abs_im_le_norm (1 - z)
      simp only [sub_im, one_im, zero_sub, abs_neg] at this
      have : |t0| ≤ |z.im| + 11 / 4 := by
        have := abs_sub_abs_le_abs_sub t0 z.im
        rw [abs_sub_comm] at this; linarith
      linarith
    have hzn : ‖z‖ ≤ 23 / 4 + |t0| := by
      have : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        have := norm_add_le c (z - c); simpa using this
      have hcn : ‖c‖ ≤ 3 + |t0| := by
        rw [hc]; refine (norm_add_le _ _).trans ?_
        simp [Real.norm_eq_abs]
      linarith
    have := zeta_upper z h1 h2
    linarith
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 51 / 20) (R := 11 / 4)
    (by norm_num) (by norm_num) hM han hc0 hbound
  refine hJ.trans ?_
  have hlogpos : 0 < Real.log ((11 / 4) / (51 / 20) : ℝ) := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hlogpos.le
  have hz := zeta_lower t0
  have hzpos : 0 < ‖riemannZeta c‖ := norm_pos_iff.2 hc0
  rw [Real.log_div (by linarith) hzpos.ne']
  have : -Real.log ‖riemannZeta c‖ ≤ Real.log (14 + 8 * |t0|) := by
    rw [← Real.log_inv]
    apply Real.log_le_log (by positivity)
    rw [inv_le_comm₀ hzpos (by positivity)]
    simpa [hc] using hz
  linarith

/-- the count in a unit window, under RH, for `|T + 1/2| ≥ 19/4` -/
lemma count_le (hRH : RiemannHypothesis) (T : ℝ) (hT : 19 / 4 ≤ |T + 1 / 2|) :
    ∑ ρ ∈ Z T (T + 1), mult ρ ≤
      (Real.log (26 + 4 * |T + 1 / 2|) + Real.log (14 + 8 * |T + 1 / 2|)) /
        Real.log ((11 / 4) / (51 / 20)) := by
  set c : ℂ := 3 + (T + 1 / 2 : ℝ) * I with hc
  set B := closedBall c |(51 / 20 : ℝ)|
  set D := MeromorphicOn.divisor riemannZeta B
  have hcre : c.re = 3 := by simp [hc]
  have hcim : c.im = T + 1 / 2 := by simp [hc]
  -- the zeros lie in `B`
  have hsub : ∀ ρ ∈ Z T (T + 1), ρ ∈ B := by
    intro ρ hρ
    have hre := re_of_RH hRH hρ
    have hz := (mem_Z _ _ _).1 hρ
    simp only [B, mem_closedBall, dist_eq_norm, abs_of_pos (show (0 : ℝ) < 51 / 20 by norm_num)]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (51 / 20) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, hre, hcre, hcim]
      nlinarith [hz.2.2.1, hz.2.2.2.1]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hnot1 : ∀ z ∈ B, z ≠ 1 := by
    intro z hz h1
    simp only [B, mem_closedBall, abs_of_pos (show (0 : ℝ) < 51 / 20 by norm_num)] at hz
    rw [h1, dist_comm, dist_eq_norm] at hz
    have := Complex.abs_im_le_norm (c - 1)
    simp only [sub_im, one_im, sub_zero, hcim] at this
    linarith
  have han : AnalyticOnNhd ℂ riemannZeta B :=
    riemannZeta_analyticOn_compl_one.mono (fun z hz => hnot1 z hz)
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg han u
  have hDeq : ∀ ρ ∈ Z T (T + 1), D ρ = riemannZeta.order ρ := by
    intro ρ hρ
    simp only [D]
    rw [MeromorphicOn.divisor_apply han.meromorphicOn (hsub ρ hρ)]
    rfl
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  set S := hfin.toFinset ∪ Z T (T + 1)
  have hfs : ∑ᶠ u, D u = ∑ u ∈ S, D u :=
    finsum_eq_sum_of_support_subset D (by intro u hu; simp [S, hu])
  have hle : ∑ ρ ∈ Z T (T + 1), D ρ ≤ ∑ᶠ u, D u := by
    rw [hfs]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun u _ _ => hDnn u)
  have hJ := jensen_count (T + 1 / 2) hT
  have hcast : ∑ ρ ∈ Z T (T + 1), mult ρ = ((∑ ρ ∈ Z T (T + 1), D ρ : ℤ) : ℝ) := by
    push_cast
    apply Finset.sum_congr rfl; intro ρ hρ
    rw [hDeq ρ hρ]; rfl
  rw [hcast]
  refine le_trans ?_ hJ
  exact_mod_cast hle

/-- **(S1) under RH**: the local zero count `N(T+1) - N(T) ≪ log(|T|+2)` -/
theorem localZeroCount_of_RH (hRH : RiemannHypothesis) : LocalZeroCount := by
  set κ := Real.log ((11 / 4) / (51 / 20) : ℝ)
  have hκ : 0 < κ := Real.log_pos (by norm_num)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M0 := ∑ ρ ∈ Z (-6) 6, mult ρ
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg (fun ρ hρ => mult_nonneg_of_mem hρ)
  set K := (Real.log 126 / Real.log 2 + 2) / κ
  have hK : 0 ≤ K := by
    have : 0 ≤ Real.log 126 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨K + M0 / Real.log 2, fun T => ?_⟩
  rw [zeroes_sum_eq]
  simp only [one_mul]
  have hL : Real.log 2 ≤ Real.log (|T| + 2) :=
    Real.log_le_log (by norm_num) (by linarith [abs_nonneg T])
  have hL0 : 0 < Real.log (|T| + 2) := lt_of_lt_of_le hl2 hL
  change ∑ ρ ∈ Z T (T + 1), mult ρ ≤ _
  rcases le_or_gt (19 / 4) |T + 1 / 2| with hT | hT
  · -- Jensen
    have h := count_le hRH T hT
    have ht0 : |T + 1 / 2| ≤ |T| + 1 / 2 := by
      have := abs_add_le T (1 / 2); rwa [abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)] at this
    have e1 : Real.log (26 + 4 * |T + 1 / 2|) ≤ Real.log 14 + Real.log (|T| + 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log (by positivity); nlinarith [abs_nonneg T]
    have e2 : Real.log (14 + 8 * |T + 1 / 2|) ≤ Real.log 9 + Real.log (|T| + 2) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      apply Real.log_le_log (by positivity); nlinarith [abs_nonneg T]
    have e3 : Real.log 14 + Real.log 9 = Real.log 126 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have e4 : Real.log 126 ≤ Real.log 126 / Real.log 2 * Real.log (|T| + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]
      have : 0 ≤ Real.log 126 := Real.log_nonneg (by norm_num)
      nlinarith
    have hsum : Real.log (26 + 4 * |T + 1 / 2|) + Real.log (14 + 8 * |T + 1 / 2|) ≤
        (Real.log 126 / Real.log 2 + 2) * Real.log (|T| + 2) := by nlinarith
    calc ∑ ρ ∈ Z T (T + 1), mult ρ ≤ _ := h
      _ ≤ (Real.log 126 / Real.log 2 + 2) * Real.log (|T| + 2) / κ := by
          apply div_le_div_of_nonneg_right hsum hκ.le
      _ = K * Real.log (|T| + 2) := by simp only [K]; ring
      _ ≤ (K + M0 / Real.log 2) * Real.log (|T| + 2) := by
          have : 0 ≤ M0 / Real.log 2 := by positivity
          nlinarith
  · -- small heights: finitely many zeros
    have hsub : Z T (T + 1) ⊆ Z (-6) 6 := by
      intro ρ hρ
      rw [mem_Z] at hρ ⊢
      have := abs_lt.1 hT
      refine ⟨hρ.1, hρ.2.1, by linarith [hρ.2.2.1], by linarith [hρ.2.2.2.1], hρ.2.2.2.2⟩
    have h1 : ∑ ρ ∈ Z T (T + 1), mult ρ ≤ M0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ hρ _ => mult_nonneg_of_mem hρ)
    have h2 : M0 ≤ M0 / Real.log 2 * Real.log (|T| + 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hl2]; nlinarith
    calc ∑ ρ ∈ Z T (T + 1), mult ρ ≤ M0 / Real.log 2 * Real.log (|T| + 2) := h1.trans h2
      _ ≤ (K + M0 / Real.log 2) * Real.log (|T| + 2) := by nlinarith

end

end E4RH
