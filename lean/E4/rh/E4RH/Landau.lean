import E4RH.ZeroCount
import PrimeNumberTheoremAnd.StrongPNT
import PrimeNumberTheoremAnd.IEANTN.KadiriEq12Helpers

/-!
# (S2) Landau's lemma for `ζ'/ζ` in the strip `Re s ≥ 1/10`

PNT+'s `FinalBound` (Borel–Carathéodory for `ζ` divided by its zeros, on the unit disk) applied
to `f(z) = ζ(z + s₀)/ζ(s₀)`, `s₀ = 51/50 + iu`, `|u| ≥ 3`, radii `r' = 37/40 < r = 19/20 <
R' = 97/100 < R = 99/100`. The unit disk around `s₀` stays in `Re s ≥ 1/50`, where the
Euler–Maclaurin bound applies; `|ζ(s₀)|` is bounded below by the 3-4-1 inequality.
-/

namespace E4RH

open Real Complex Finset Metric

noncomputable section

/-- `|ζ(s)| ≤ 3/2 + 1/|1-s| + |s|/δ` for `Re s ≥ δ > 0`, `s ≠ 1` -/
lemma zeta_upper_gen (s : ℂ) (δ : ℝ) (hδ : 0 < δ) (h1 : δ ≤ s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s‖ ≤ 3 / 2 + 1 / ‖1 - s‖ + ‖s‖ / δ := by
  have hs0 : s ≠ 0 := by intro h; rw [h] at h1; simp at h1; linarith
  have hre : 0 < s.re := by linarith
  have e := Zeta0EqZeta (N := 1) one_pos hre hs1
  rw [← e, riemannZeta0]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Complex.zero_cpow hs0, div_zero, zero_add, Complex.one_cpow, div_one]
  have hI := ZetaBnd_aux1b 1 le_rfl (σ := s.re) (t := s.im) hre
  rw [Complex.re_add_im] at hI
  simp only [Nat.cast_one, Real.one_rpow] at hI
  have h1s : 0 < ‖(1 : ℂ) - s‖ := norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hs1))
  calc ‖1 + -1 / (1 - s) + -1 / 2 + s * ∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖
      ≤ ‖(1 : ℂ)‖ + ‖-1 / (1 - s)‖ + ‖(-1 / 2 : ℂ)‖ +
          ‖s‖ * ‖∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ 1 + 1 / ‖1 - s‖ + 1 / 2 + ‖s‖ * (1 / δ) := by
        have a1 : ‖(-1 : ℂ) / (1 - s)‖ = 1 / ‖1 - s‖ := by rw [norm_div, norm_neg, norm_one]
        have a2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        have a3 : ‖∫ x in Set.Ioi (1 : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤ 1 / δ := by
          refine hI.trans ?_
          exact div_le_div_of_nonneg_left (by norm_num) hδ h1
        rw [norm_one, a1, a2]
        gcongr
    _ = 3 / 2 + 1 / ‖1 - s‖ + ‖s‖ / δ := by ring

/-- the center `s₀ = 51/50 + iu` -/
def s0 (u : ℝ) : ℂ := (51 / 50 : ℂ) + I * u

/-- the shifted function `ζ(z + s₀)` -/
def fz (u : ℝ) : ℂ → ℂ := fun z => riemannZeta (z + s0 u)

lemma s0_re (u : ℝ) : (s0 u).re = 51 / 50 := by simp [s0]
lemma s0_im (u : ℝ) : (s0 u).im = u := by simp [s0]

/-- `|ζ(s₀)| ≥ 1/(53 (3 + 2|u|))` for `|u| ≥ 3` -/
lemma zeta_s0_lower (u : ℝ) (hu : 3 ≤ |u|) : 1 / (53 * (3 + 2 * |u|)) ≤ ‖riemannZeta (s0 u)‖ := by
  have hL := ZetaLowerBound2 (σ := 51 / 50) (t := u) (by norm_num)
  have b1 : ‖riemannZeta ((51 / 50 : ℝ) : ℂ)‖ ≤ 53 := by
    have h := zeta_upper_gen ((51 / 50 : ℝ) : ℂ) (51 / 50) (by norm_num) (by simp)
      (by intro h; have := congrArg Complex.re h; simp at this; norm_num at this)
    have e1 : ‖(1 : ℂ) - ((51 / 50 : ℝ) : ℂ)‖ = 1 / 50 := by
      rw [show (1 : ℂ) - ((51 / 50 : ℝ) : ℂ) = ((-1 / 50 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real]; norm_num
    have e2 : ‖((51 / 50 : ℝ) : ℂ)‖ = 51 / 50 := by
      rw [Complex.norm_real]; norm_num
    rw [e1, e2] at h; linarith
  have b2 : ‖riemannZeta (((51 / 50 : ℝ) : ℂ) + 2 * u * I)‖ ≤ 3 + 2 * |u| := by
    set w : ℂ := ((51 / 50 : ℝ) : ℂ) + 2 * u * I
    have hwre : w.re = 51 / 50 := by simp [w]
    have hwim : w.im = 2 * u := by simp [w]
    have hw1 : 6 ≤ ‖1 - w‖ := by
      have := Complex.abs_im_le_norm (1 - w)
      simp only [sub_im, one_im, zero_sub, abs_neg, hwim, abs_mul, abs_two] at this
      linarith
    have h := zeta_upper_gen w (51 / 50) (by norm_num) hwre.ge (by
      intro h; rw [h] at hw1; simp at hw1; linarith)
    have hwn : ‖w‖ ≤ 51 / 50 + 2 * |u| := by
      refine (norm_add_le _ _).trans ?_
      rw [Complex.norm_real, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real]
      simp [Real.norm_eq_abs]
    have : 1 / ‖1 - w‖ ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) hw1
    have : ‖w‖ / (51 / 50) ≤ 1 + 2 * |u| := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg u]
    linarith
  have hb0 : 0 < ‖riemannZeta ((51 / 50 : ℝ) : ℂ)‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
  have hb20 : 0 < ‖riemannZeta (((51 / 50 : ℝ) : ℂ) + 2 * u * I)‖ := by
    rw [norm_pos_iff]; exact riemannZeta_ne_zero_of_one_lt_re (by simp; norm_num)
  have hK : 0 < 3 + 2 * |u| := by positivity
  have h1 : ‖riemannZeta ((51 / 50 : ℝ) : ℂ)‖ ^ ((3 : ℝ) / 4) ≤ 53 :=
    calc _ ≤ (53 : ℝ) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hb0.le b1 (by norm_num)
      _ ≤ (53 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 53 := by norm_num
  have h2 : ‖riemannZeta (((51 / 50 : ℝ) : ℂ) + 2 * u * I)‖ ^ ((1 : ℝ) / 4) ≤ 3 + 2 * |u| :=
    calc _ ≤ (3 + 2 * |u|) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow hb20.le b2 (by norm_num)
      _ ≤ (3 + 2 * |u|) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = 3 + 2 * |u| := Real.rpow_one _
  have hpos : 0 < ‖riemannZeta ((51 / 50 : ℝ) : ℂ)‖ ^ ((3 : ℝ) / 4) *
      ‖riemannZeta (((51 / 50 : ℝ) : ℂ) + 2 * u * I)‖ ^ ((1 : ℝ) / 4) := by positivity
  have hprod := mul_le_mul h1 h2 (by positivity) (by norm_num)
  have e : s0 u = ((51 / 50 : ℝ) : ℂ) + u * I := by simp [s0]; ring
  rw [e]
  calc 1 / (53 * (3 + 2 * |u|)) ≤ 1 / (‖riemannZeta ((51 / 50 : ℝ) : ℂ)‖ ^ ((3 : ℝ) / 4) *
        ‖riemannZeta (((51 / 50 : ℝ) : ℂ) + 2 * u * I)‖ ^ ((1 : ℝ) / 4)) :=
        one_div_le_one_div_of_le hpos hprod
    _ ≤ _ := hL

/-- `|ζ(z + s₀)| ≤ 102 + 34|u|` for `‖z‖ ≤ 99/100`, `|u| ≥ 3` -/
lemma zeta_disk_upper (u : ℝ) (hu : 3 ≤ |u|) (z : ℂ) (hz : ‖z‖ ≤ 99 / 100) :
    ‖riemannZeta (z + s0 u)‖ ≤ 102 + 34 * |u| := by
  set s := z + s0 u
  have hre : 3 / 100 ≤ s.re := by
    have := Complex.abs_re_le_norm z
    simp only [s, add_re, s0_re]; linarith [neg_abs_le z.re]
  have him : |u| - 99 / 100 ≤ |s.im| := by
    have := Complex.abs_im_le_norm z
    simp only [s, add_im, s0_im]
    have := abs_sub_abs_le_abs_sub u (-z.im)
    rw [sub_neg_eq_add, add_comm] at this
    rw [abs_neg] at this; linarith
  have h1s : 2 ≤ ‖1 - s‖ := by
    have := Complex.abs_im_le_norm (1 - s)
    simp only [sub_im, one_im, zero_sub, abs_neg] at this; linarith
  have h := zeta_upper_gen s (3 / 100) (by norm_num) hre (by
    intro h; rw [h] at h1s; simp at h1s; linarith)
  have hsn : ‖s‖ ≤ 99 / 100 + (51 / 50 + |u|) := by
    refine (norm_add_le _ _).trans (add_le_add hz ?_)
    simp only [s0]; refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have : 1 / ‖1 - s‖ ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h1s
  have : ‖s‖ / (3 / 100) ≤ 100 + 34 * |u| := by
    rw [div_le_iff₀ (by norm_num)]; nlinarith [abs_nonneg u]
  linarith

/-- the growth bound on the unit disk around `s₀`, relative to `ζ(s₀)` -/
def Bu (u : ℝ) : ℝ := (102 + 34 * |u|) * (53 * (3 + 2 * |u|))

/-- the Landau constant -/
def KL : ℝ := 16 * (19 / 20 : ℝ) ^ 2 / ((19 / 20 : ℝ) - 37 / 40) ^ 3 +
  1 / (((99 / 100 : ℝ) ^ 2 / (97 / 100) - 97 / 100) * Real.log ((99 / 100) / (97 / 100)))

lemma ne_one_of_disk (u : ℝ) (hu : 3 ≤ |u|) (z : ℂ) (hz : ‖z‖ ≤ 1) : z + s0 u ≠ 1 := by
  intro h
  have := congrArg Complex.im h
  simp only [add_im, s0_im, one_im] at this
  have h2 := Complex.abs_im_le_norm z
  have : |u| ≤ |z.im| := by rw [show u = -z.im by linarith, abs_neg]
  linarith

/-- **Landau's lemma** at `s₀ = 51/50 + iu`, `|u| ≥ 3`: for `‖z‖ ≤ 37/40` with `ζ(z+s₀) ≠ 0`,
`|ζ'/ζ(z+s₀) - Σ_{ρ ∈ F} m(ρ+s₀)/(z-ρ)| ≤ KL log B(u)`, `F` the zeros of `ζ(·+s₀)` in
`‖ρ‖ ≤ 19/20`. -/
theorem landau (u : ℝ) (hu : 3 ≤ |u|) (z : ℂ) (hz : ‖z‖ ≤ 37 / 40)
    (hzζ : riemannZeta (z + s0 u) ≠ 0) :
    ∃ F : Finset ℂ, (∀ ρ ∈ F, ‖ρ‖ ≤ 19 / 20 ∧ riemannZeta (ρ + s0 u) = 0) ∧
      ‖deriv riemannZeta (z + s0 u) / riemannZeta (z + s0 u) -
        ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℂ) / (z - ρ)‖ ≤
        KL * Real.log (Bu u) := by
  have hc : riemannZeta (s0 u) ≠ 0 :=
    riemannZeta_ne_zero_of_one_lt_re (by rw [s0_re]; norm_num)
  set g : ℂ → ℂ := fun z => riemannZeta (z + s0 u) / riemannZeta (s0 u) with hg
  have gAn : AnalyticOnNhd ℂ g (closedBall (0 : ℂ) 1) := by
    intro w hw
    rw [mem_closedBall, dist_zero_right] at hw
    have hadd : AnalyticAt ℂ (fun z : ℂ => z + s0 u) w := analyticAt_id.add analyticAt_const
    exact (AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => z + s0 u)
      (analyticAt_riemannZeta (ne_one_of_disk u hu w hw)) hadd).div_const
  have g0 : g 0 = 1 := by simp [hg, hc]
  have gFin : (SetOfZeros 1 g).Finite := by
    have hfin := riemannZeta.zeroes_on_Compact_finite' (isCompact_closedBall (s0 u) 1)
    refine (hfin.image (fun w => w - s0 u)).subset ?_
    intro ρ hρ
    simp only [SetOfZeros, Set.mem_ofPred_eq, hg, div_eq_zero_iff, hc, or_false] at hρ
    refine ⟨ρ + s0 u, ⟨?_, hρ.2⟩, by ring⟩
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]; exact hρ.1
  have hB : 1 < Bu u := by
    unfold Bu; nlinarith [abs_nonneg u]
  have gBound : ∀ w : ℂ, ‖w‖ ≤ 99 / 100 → ‖g w‖ ≤ Bu u := by
    intro w hw
    have h1 := zeta_disk_upper u hu w hw
    have h2 := zeta_s0_lower u hu
    have hpos : 0 < ‖riemannZeta (s0 u)‖ := norm_pos_iff.2 hc
    simp only [hg, norm_div]
    rw [div_le_iff₀ hpos, Bu]
    have : 1 ≤ 53 * (3 + 2 * |u|) * ‖riemannZeta (s0 u)‖ := by
      rw [div_le_iff₀ (by positivity)] at h2; linarith
    nlinarith [abs_nonneg u, norm_nonneg (riemannZeta (w + s0 u))]
  have hzmem : z ∈ closedBall (0 : ℂ) (37 / 40) \ SetOfZeros (97 / 100) g := by
    refine ⟨by rw [mem_closedBall, dist_zero_right]; exact hz, ?_⟩
    simp only [SetOfZeros, Set.mem_ofPred_eq, hg, div_eq_zero_iff, hc, or_false, not_and]
    intro _; exact hzζ
  have hFB := FinalBound (r' := 37 / 40) (r := 19 / 20) (R' := 97 / 100) (R := 99 / 100) hB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) gAn g0 gFin gBound hzmem
  refine ⟨(finiteSetOfZeros_mono (by norm_num : (19 / 20 : ℝ) < 1) gFin).toFinset, ?_, ?_⟩
  · intro ρ hρ
    simp only [Set.Finite.mem_toFinset, SetOfZeros, Set.mem_ofPred_eq, hg, div_eq_zero_iff, hc,
      or_false] at hρ
    exact hρ
  · refine le_trans (le_of_eq ?_) (hFB.trans (le_of_eq (by rw [KL])))
    apply congrArg norm
    congr 1
    · simp only [hg, deriv_div_const, deriv_comp_add_const]
      rw [div_div_div_cancel_right₀ hc]
    · refine Finset.sum_congr rfl fun ρ hρ => ?_
      congr 2
      have hρ1 : ‖ρ‖ ≤ 1 := by
        simp only [Set.Finite.mem_toFinset, SetOfZeros, Set.mem_ofPred_eq] at hρ; linarith [hρ.1]
      have hadd : AnalyticAt ℂ (fun z : ℂ => z + s0 u) ρ := analyticAt_id.add analyticAt_const
      have han : AnalyticAt ℂ (fun z : ℂ => riemannZeta (z + s0 u)) ρ :=
        AnalyticAt.comp (g := riemannZeta) (f := fun z : ℂ => z + s0 u)
          (analyticAt_riemannZeta (ne_one_of_disk u hu ρ hρ1)) hadd
      have h1 : analyticOrderNatAt (fun z => riemannZeta (z + s0 u) / riemannZeta (s0 u)) ρ =
          analyticOrderNatAt (fun z => riemannZeta (z + s0 u)) ρ :=
        analyticOrderNatAt_fun_div_const (f := fun z => riemannZeta (z + s0 u)) hc han
      rw [hg, h1, analyticOrderNatAt_fun_comp_add_right]

lemma analyticOrderNatAt_eq_mult (w : ℂ) (hw : w ≠ 1) :
    (analyticOrderNatAt riemannZeta w : ℝ) = mult w := by
  have han := analyticAt_riemannZeta hw
  unfold mult riemannZeta.order analyticOrderNatAt
  rw [han.meromorphicOrderAt_eq]
  cases h : analyticOrderAt riemannZeta w with
  | top => simp
  | coe n =>
    show (n : ℝ) = (((WithTop.map (Nat.cast : ℕ → ℤ) (n : ℕ∞)).untopD 0 : ℤ) : ℝ)
    rfl

/-- a zero of `ζ` within `19/20` of `s₀` is a nontrivial zero with `|γ - u| ≤ 1` (on the line
under RH) -/
lemma zero_near_s0 (hRH : RiemannHypothesis) (u : ℝ) (ρ : ℂ) (hρ : riemannZeta ρ = 0)
    (hd : ‖ρ - s0 u‖ ≤ 19 / 20) : ρ.re = 1 / 2 ∧ ρ ∈ Z (u - 1) (u + 1) := by
  have hre := Complex.abs_re_le_norm (ρ - s0 u)
  have him := Complex.abs_im_le_norm (ρ - s0 u)
  simp only [sub_re, sub_im, s0_re, s0_im] at hre him
  have hre1 : ρ.re < 1 := by
    by_contra h; push_neg at h; exact riemannZeta_ne_zero_of_one_le_re h hρ
  have hmem : ρ ∈ Z (u - 1) (u + 1) := by
    rw [mem_Z]
    refine ⟨by linarith [neg_abs_le (ρ.re - 51 / 50)], hre1, ?_, ?_, hρ⟩ <;>
      linarith [neg_abs_le (ρ.im - u), le_abs_self (ρ.im - u)]
  exact ⟨re_of_RH hRH hmem, hmem⟩

/-- the zeros in `Z(u-1, u+1)` number `≤ 2A log(|u|+3)` -/
lemma count_two (A : ℝ) (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (u : ℝ) :
    ∑ ρ ∈ Z (u - 1) (u + 1), mult ρ ≤ 2 * A * Real.log (|u| + 3) := by
  have hA0 := A_nonneg hA
  have hsub : Z (u - 1) (u + 1) ⊆ Z (u - 1) (u - 1 + 1) ∪ Z u (u + 1) := by
    intro ρ hρ
    rw [mem_Z] at hρ
    rw [Finset.mem_union, mem_Z, mem_Z]
    rcases le_or_gt ρ.im u with h | h
    · left; exact ⟨hρ.1, hρ.2.1, hρ.2.2.1, by linarith, hρ.2.2.2.2⟩
    · right; exact ⟨hρ.1, hρ.2.1, h.le, hρ.2.2.2.1, hρ.2.2.2.2⟩
  have h1 := sum_mult_le_log hA (u - 1) (Z (u - 1) (u - 1 + 1)) le_rfl
  have h2 := sum_mult_le_log hA u (Z u (u + 1)) le_rfl
  have hl1 : Real.log (|u - 1| + 2) ≤ Real.log (|u| + 3) := by
    apply Real.log_le_log (by positivity)
    have := abs_sub u 1; norm_num at this; linarith
  have hl2 : Real.log (|u| + 2) ≤ Real.log (|u| + 3) :=
    Real.log_le_log (by positivity) (by linarith)
  have hnn : ∀ ρ ∈ Z (u - 1) (u - 1 + 1) ∪ Z u (u + 1), 0 ≤ mult ρ := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h
    · exact mult_nonneg_of_mem h
    · exact mult_nonneg_of_mem h
  calc ∑ ρ ∈ Z (u - 1) (u + 1), mult ρ
      ≤ ∑ ρ ∈ Z (u - 1) (u - 1 + 1) ∪ Z u (u + 1), mult ρ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ρ h _ => hnn ρ h)
    _ ≤ ∑ ρ ∈ Z (u - 1) (u - 1 + 1), mult ρ + ∑ ρ ∈ Z u (u + 1), mult ρ := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ ρ ∈ Z (u - 1) (u - 1 + 1) ∩ Z u (u + 1), mult ρ :=
          Finset.sum_nonneg (fun ρ h => mult_nonneg_of_mem (Finset.mem_inter.1 h).1)
        linarith
    _ ≤ A * Real.log (|u - 1| + 2) + A * Real.log (|u| + 2) := add_le_add h1 h2
    _ ≤ A * Real.log (|u| + 3) + A * Real.log (|u| + 3) := by gcongr
    _ = 2 * A * Real.log (|u| + 3) := by ring

/-- **the log-derivative bound** at points within `37/40` of `s₀`, under RH -/
theorem logDeriv_bound (hRH : RiemannHypothesis) (A : ℝ) (hA : ∀ T : ℝ,
    riemannZeta.zeroes_sum (Set.Ioo 0 1) (Set.Icc T (T + 1)) (fun _ => (1 : ℝ)) ≤
      A * Real.log (|T| + 2)) (u : ℝ) (hu : 3 ≤ |u|) (s : ℂ) (hs : ‖s - s0 u‖ ≤ 37 / 40)
    (hsζ : riemannZeta s ≠ 0) (d : ℝ) (hd : 0 < d)
    (hdist : ∀ ρ : ℂ, riemannZeta ρ = 0 → ‖ρ - s0 u‖ ≤ 19 / 20 → d ≤ ‖s - ρ‖) :
    ‖deriv riemannZeta s / riemannZeta s‖ ≤ KL * Real.log (Bu u) + 2 * A * Real.log (|u| + 3) / d := by
  have hA0 := A_nonneg hA
  set z := s - s0 u
  have hzs : z + s0 u = s := by simp [z]
  obtain ⟨F, hF, hb⟩ := landau u hu z hs (by rw [hzs]; exact hsζ)
  rw [hzs] at hb
  have hsum : ‖∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℂ) / (z - ρ)‖ ≤
      (∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℝ)) / d := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro ρ hρ
    obtain ⟨h1, h2⟩ := hF ρ hρ
    have hdz : d ≤ ‖z - ρ‖ := by
      have := hdist (ρ + s0 u) h2 (by simp [h1])
      have e : s - (ρ + s0 u) = z - ρ := by simp [z]; ring
      rw [e] at this; exact this
    rw [norm_div, Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (by positivity) hd hdz
  have hcount : ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℝ) ≤
      ∑ ρ ∈ Z (u - 1) (u + 1), mult ρ := by
    have hmap : ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℝ) =
        ∑ w ∈ F.map (addRightEmbedding (s0 u)), mult w := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl; intro ρ hρ
      simp only [addRightEmbedding_apply]
      apply analyticOrderNatAt_eq_mult
      intro h; have := (hF ρ hρ).2; rw [h] at this; exact riemannZeta_one_ne_zero this
    rw [hmap]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro w hw
      rw [Finset.mem_map] at hw
      obtain ⟨ρ, hρ, rfl⟩ := hw
      obtain ⟨h1, h2⟩ := hF ρ hρ
      exact (zero_near_s0 hRH u _ h2 (by simp [h1])).2
    · intro w hw _; exact mult_nonneg_of_mem hw
  have hc2 := count_two A hA u
  calc ‖deriv riemannZeta s / riemannZeta s‖
      ≤ ‖deriv riemannZeta s / riemannZeta s -
          ∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℂ) / (z - ρ)‖ +
        ‖∑ ρ ∈ F, (analyticOrderNatAt riemannZeta (ρ + s0 u) : ℂ) / (z - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ KL * Real.log (Bu u) + (∑ ρ ∈ Z (u - 1) (u + 1), mult ρ) / d := by
        gcongr
        exact hsum.trans (div_le_div_of_nonneg_right hcount hd.le)
    _ ≤ KL * Real.log (Bu u) + 2 * A * Real.log (|u| + 3) / d := by gcongr

end

end E4RH
