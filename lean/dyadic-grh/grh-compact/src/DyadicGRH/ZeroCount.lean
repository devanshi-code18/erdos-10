import DyadicGRH.LBound
import DyadicGRH.ZeroInterface

/-!
# Lower bound at `Re s = 21/20` and the local zero count

* `norm_LFunction_ge`: `‖L(s, χ)‖ ≥ 1/(1 + 1/(σ−1))` for `σ = Re s > 1` (Möbius inverse series).
* `line_zero_count`: for `χ ≠ 1` modulo `N`, the zeros on `Re s = 1/2` with `t ≤ γ ≤ t+1` form a finite
  set of total multiplicity `≤ log(420 N (|t|+3)) / log(4/3)` (Jensen on the disks of radii `3/4 < 1`
  around `21/20 + i(t+1/2)`; no hypothesis on the zeros is needed).
-/

namespace DyadicGRH

open Complex Finset Metric Filter Topology

noncomputable section

variable {N : ℕ} [NeZero N]

/-- `(n+2)^{-σ} ≤ ∫_{n+1}^{n+2} x^{-σ}`. -/
lemma rpow_le_Jint (σ : ℝ) (hσ : 0 ≤ σ) (n : ℕ) : ((n + 2 : ℕ) : ℝ) ^ (-σ) ≤ Jint (σ - 1) n := by
  unfold Jint
  have e : -(σ - 1) - 1 = -σ := by ring
  rw [e]
  have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume)
    (a := ((n + 1 : ℕ) : ℝ)) (b := ((n + 1 + 1 : ℕ) : ℝ)) (f := fun _ => ((n + 2 : ℕ) : ℝ) ^ (-σ))
    (g := fun x => x ^ (-σ)) (by push_cast; linarith) intervalIntegrable_const
    (by
      apply intervalIntegral.intervalIntegrable_rpow; right
      rw [Set.uIcc_of_le (by push_cast; linarith)]
      intro h; have := h.1; push_cast at this; linarith)
    (fun x hx => by
      have h1 : 0 < x := by have := hx.1; push_cast at this; linarith
      have h2 : x ≤ ((n + 2 : ℕ) : ℝ) := by have := hx.2; push_cast at this ⊢; linarith
      exact Real.rpow_le_rpow_of_nonpos h1 h2 (by linarith))
  rw [intervalIntegral.integral_const] at h
  simp only [smul_eq_mul] at h
  have hl : ((n + 1 + 1 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 := by push_cast; ring
  rw [hl, one_mul] at h
  exact h

lemma tsum_norm_term_le (f : ℕ → ℂ) (hf : ∀ n, ‖f n‖ ≤ 1) (s : ℂ) (hs : 1 < s.re) :
    ∑' n, ‖LSeries.term f s n‖ ≤ 1 + 1 / (s.re - 1) := by
  have hσ : 0 < s.re - 1 := by linarith
  have hnn : ∀ n, 0 ≤ ‖LSeries.term f s n‖ := fun n => norm_nonneg _
  have h2 : ∀ n, ‖LSeries.term f s (n + 2)‖ ≤ Jint (s.re - 1) n := by
    intro n
    rw [LSeries.norm_term_eq, if_neg (by omega)]
    refine le_trans ?_ (rpow_le_Jint s.re (by linarith) n)
    have hp : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) ^ s.re := by positivity
    rw [div_le_iff₀ hp, Real.rpow_neg (by positivity), inv_mul_cancel₀ hp.ne']
    exact hf _
  have h1 : ‖LSeries.term f s 1‖ ≤ 1 := by
    rw [LSeries.norm_term_eq, if_neg one_ne_zero]; simpa using hf 1
  have h0 : ‖LSeries.term f s 0‖ = 0 := by simp
  refine Real.tsum_le_of_sum_range_le hnn fun M => ?_
  calc ∑ i ∈ range M, ‖LSeries.term f s i‖ ≤ ∑ i ∈ range (M + 2), ‖LSeries.term f s i‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun i _ _ => hnn i
    _ = ∑ i ∈ range M, ‖LSeries.term f s (i + 2)‖ + ‖LSeries.term f s 1‖ + ‖LSeries.term f s 0‖ := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
    _ ≤ ∑ i ∈ range M, Jint (s.re - 1) i + 1 + 0 := by
        rw [h0]; gcongr with i; exact h2 i
    _ ≤ 1 / (s.re - 1) + 1 + 0 := by
        have := sum_integral_le (s.re - 1) hσ M
        unfold Jint; linarith
    _ = 1 + 1 / (s.re - 1) := by ring

/-- `‖L(s, χ)‖ ≥ 1/(1 + 1/(σ−1))` for `σ = Re s > 1`. -/
theorem norm_LFunction_ge (χ : DirichletCharacter ℂ N) (s : ℂ) (hs : 1 < s.re) :
    1 / (1 + 1 / (s.re - 1)) ≤ ‖χ.LFunction s‖ := by
  have hσ : 0 < s.re - 1 := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
  have hm := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  set g : ℕ → ℂ := (fun n : ℕ => χ (n : ZMod N)) * fun n => (ArithmeticFunction.moebius n : ℂ)
  have hg : ∀ n, ‖g n‖ ≤ 1 := by
    intro n
    simp only [g, Pi.mul_apply, norm_mul]
    have h1 := DirichletCharacter.norm_le_one χ (n : ZMod N)
    have h2 : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
    nlinarith [norm_nonneg (χ (n : ZMod N))]
  have hsum : LSeriesSummable g s :=
    LSeriesSummable_of_le_const_mul_rpow (x := 1) hs ⟨1, fun n _ => by simpa using hg n⟩
  have hLg : ‖LSeries g s‖ ≤ 1 + 1 / (s.re - 1) :=
    (norm_tsum_le_tsum_norm hsum.norm).trans (tsum_norm_term_le g hg s hs)
  have hB : 0 < 1 + 1 / (s.re - 1) := by positivity
  have hmul : ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * ‖LSeries g s‖ = 1 := by
    rw [← norm_mul]; simpa [g] using congrArg norm hm
  have hg0 : 0 < ‖LSeries g s‖ := by
    rcases (norm_nonneg (LSeries g s)).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hmul; norm_num at hmul
  rw [div_le_iff₀ hB]
  calc 1 = ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * ‖LSeries g s‖ := hmul.symm
    _ ≤ ‖LSeries (fun n : ℕ => χ (n : ZMod N)) s‖ * (1 + 1 / (s.re - 1)) :=
        mul_le_mul_of_nonneg_left hLg (norm_nonneg _)

/-- the center `21/20 + i t` -/
def cen (t : ℝ) : ℂ := (21 / 20 : ℂ) + (t : ℂ) * I

lemma cen_re (t : ℝ) : (cen t).re = 21 / 20 := by simp [cen]; try norm_num
lemma cen_im (t : ℝ) : (cen t).im = t := by simp [cen]

lemma norm_L_cen_ge (χ : DirichletCharacter ℂ N) (t : ℝ) : 1 / 21 ≤ ‖χ.LFunction (cen t)‖ := by
  have h := norm_LFunction_ge χ (cen t) (by rw [cen_re]; norm_num)
  rw [cen_re] at h; convert h using 1; norm_num

lemma L_ne_zero_cen (χ : DirichletCharacter ℂ N) (t : ℝ) : χ.LFunction (cen t) ≠ 0 := by
  intro h; have := norm_L_cen_ge χ t; rw [h, norm_zero] at this; norm_num at this

/-- the order of `L` at any point is finite. -/
lemma analyticOrderAt_ne_top (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (z : ℂ) :
    analyticOrderAt χ.LFunction z ≠ ⊤ := by
  intro h
  rw [analyticOrderAt_eq_top] at h
  have han : AnalyticOnNhd ℂ χ.LFunction Set.univ :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    (h.mono fun w hw => by rw [hw]; rfl) (Set.mem_univ (cen 0))
  exact L_ne_zero_cen χ 0 (by simpa using this)

lemma divisor_eq_mult (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (U : Set ℂ) (z : ℂ) (hz : z ∈ U) :
    MeromorphicOn.divisor χ.LFunction U z = (zeroMult χ z : ℤ) := by
  have hanz : AnalyticAt ℂ χ.LFunction z :=
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hmer : MeromorphicOn χ.LFunction U := fun w _ =>
    ((DirichletCharacter.differentiable_LFunction hχ).analyticAt w).meromorphicAt
  rw [MeromorphicOn.divisor_apply hmer hz, hanz.meromorphicOrderAt_eq, zeroMult,
    ← Nat.cast_analyticOrderNatAt (analyticOrderAt_ne_top χ hχ z)]
  rfl

/-- **Local zero count** for the zeros on the critical line. -/
theorem line_zero_count (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1) (t : ℝ) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) = lineZeros χ t (t + 1) ∧
      (∑ s ∈ S, (zeroMult χ s : ℝ)) ≤ Real.log (420 * N * (|t| + 3)) / Real.log (4 / 3) := by
  set c := cen (t + 1 / 2) with hc
  have hcre : c.re = 21 / 20 := cen_re _
  have hcim : c.im = t + 1 / 2 := cen_im _
  set B := closedBall c |(3 / 4 : ℝ)| with hB
  set D := MeromorphicOn.divisor χ.LFunction B with hD
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne N)
  have han : AnalyticOnNhd ℂ χ.LFunction (closedBall c |(1 : ℝ)|) := fun w _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt w
  have hc0 := L_ne_zero_cen χ (t + 1 / 2)
  set M : ℝ := 20 * N * (|t| + 3) with hM
  have hM1 : 1 ≤ M := by rw [hM]; nlinarith [abs_nonneg t]
  have hbound : ∀ z ∈ sphere c |(1 : ℝ)|, ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, abs_one, dist_eq_norm] at hz
    have hre := Complex.abs_re_le_norm (z - c)
    rw [hz] at hre
    simp only [sub_re, hcre] at hre
    have hzre : 1 / 20 ≤ z.re := by linarith [neg_abs_le (z.re - 21 / 20)]
    have hzn : ‖z‖ ≤ |t| + 3 := by
      have h1 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by simpa using norm_add_le c (z - c)
      have h2 : ‖c‖ ≤ 21 / 20 + (|t| + 1 / 2) := by
        rw [hc, cen]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
        have : |t + 1 / 2| ≤ |t| + 1 / 2 := by
          refine (abs_add_le _ _).trans ?_; norm_num
        have h21 : ‖(21 / 20 : ℂ)‖ = 21 / 20 := by norm_num
        linarith
      linarith
    have := norm_LFunction_le χ hχ z (by linarith)
    calc ‖χ.LFunction z‖ ≤ N * ‖z‖ / z.re := this
      _ ≤ N * (|t| + 3) / (1 / 20) := by
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hzn (by positivity))
            (by norm_num) hzre
      _ = M := by rw [hM]; ring
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := 3 / 4) (R := 1)
    (by norm_num) (by norm_num) hM1 han hc0 hbound
  -- the zeros on the line in the window lie in `B`
  have hsub : lineZeros χ t (t + 1) ⊆ B := by
    intro ρ hρ
    obtain ⟨hre, h1, h2, -⟩ := hρ
    simp only [hB, mem_closedBall, dist_eq_norm, abs_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)]
    have hsq : ‖ρ - c‖ ^ 2 ≤ (3 / 4) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [sub_re, sub_im, hre, hcre, hcim]
      nlinarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall _ _)
  have hzs : lineZeros χ t (t + 1) ⊆ Function.support D := by
    intro ρ hρ
    rw [Function.mem_support, hD, divisor_eq_mult χ hχ B ρ (hsub hρ)]
    have hord : analyticOrderAt χ.LFunction ρ ≠ 0 := by
      rw [Ne, (DirichletCharacter.differentiable_LFunction hχ).analyticAt ρ |>.analyticOrderAt_eq_zero]
      exact not_not.2 hρ.2.2.2
    have : zeroMult χ ρ ≠ 0 := by
      unfold zeroMult analyticOrderNatAt
      intro h0
      rw [ENat.toNat_eq_zero] at h0
      rcases h0 with h0 | h0
      · exact hord h0
      · exact analyticOrderAt_ne_top χ hχ ρ h0
    exact_mod_cast this
  have hSfin : (lineZeros χ t (t + 1)).Finite := hfin.subset hzs
  refine ⟨hSfin.toFinset, by simp, ?_⟩
  have hDnn : ∀ u, 0 ≤ D u := fun u => MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (fun w _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt w) u
  set S := hfin.toFinset ∪ hSfin.toFinset
  have hfs : ∑ᶠ u, D u = ∑ u ∈ S, D u :=
    finsum_eq_sum_of_support_subset D (by intro u hu; simp [S, hu])
  have hle : ∑ ρ ∈ hSfin.toFinset, D ρ ≤ ∑ᶠ u, D u := by
    rw [hfs]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right (fun u _ _ => hDnn u)
  have hcast : ∑ ρ ∈ hSfin.toFinset, (zeroMult χ ρ : ℝ) = ((∑ ρ ∈ hSfin.toFinset, D ρ : ℤ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun ρ hρ => ?_
    rw [hD, divisor_eq_mult χ hχ B ρ (hsub ((Set.Finite.mem_toFinset _).1 hρ))]
    simp
  rw [hcast]
  refine le_trans (by exact_mod_cast hle) (hJ.trans ?_)
  have hl43 : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  rw [show ((1 : ℝ) / (3 / 4)) = 4 / 3 by norm_num]
  apply div_le_div_of_nonneg_right _ hl43.le
  have hcpos : 0 < ‖χ.LFunction c‖ := norm_pos_iff.2 hc0
  apply Real.log_le_log (by positivity)
  have hcl := norm_L_cen_ge χ (t + 1 / 2)
  rw [div_le_iff₀ hcpos, hM]
  nlinarith [abs_nonneg t]

end

end DyadicGRH
