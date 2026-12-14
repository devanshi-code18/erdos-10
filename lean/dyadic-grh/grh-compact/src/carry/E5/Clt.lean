import E5.LDP4
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Corollary 6.16 (a tilted central limit theorem), from Theorem 6.14 for complex tilts
-/

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

/-- `Σ_{p<2^L} (log p) w^{s₂(p)}` for complex `w` -/
noncomputable def tiltSumC (L : ℕ) (w : ℂ) : ℂ :=
  ∑ p ∈ primesBelow L, ((Real.log p : ℝ) : ℂ) * w ^ s2 p

/-- `(2w/(1+w))(1+w)^L` -/
noncomputable def mainTC (L : ℕ) (w : ℂ) : ℂ := 2 * w / (1 + w) * (1 + w) ^ L

/-- **Theorem 6.14 for complex tilts** `z = ρ e^{iφ}`, `|φ| ≤ C₀/√L`, for all large `L` (named statement;
for small `L` the main term `(2z/(1+z))(1+z)^L` can vanish, e.g. `z = −1`). -/
def TiltPNTc (qlo qhi : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ ρ : ℝ, 0 < ρ →
    qlo ≤ ρ / (1 + ρ) → ρ / (1 + ρ) ≤ qhi → ∀ φ : ℝ, |φ| ≤ C₀ / √L →
      ‖tiltSumC L (ρ * cexp (φ * I)) - mainTC L (ρ * cexp (φ * I))‖ ≤
        C * (L : ℝ) ^ (-A) * ‖mainTC L (ρ * cexp (φ * I))‖

/-! ## The Gaussian limit of `(e^{−iqφ}(1 − q + q e^{iφ}))^L` -/

lemma exp3 (x : ℝ) (hx : |x| ≤ 1) : ‖cexp (x * I) - (1 + x * I - x ^ 2 / 2)‖ ≤ |x| ^ 3 := by
  have hxn : ‖(x : ℂ) * I‖ = |x| := by rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hxn]; exact hx) (n := 3) (by norm_num)
  have e : ∑ m ∈ range 3, ((x : ℂ) * I) ^ m / (m.factorial : ℂ) = 1 + x * I - x ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring_nf; rw [Complex.I_sq]; ring
  rw [e, hxn] at h
  refine h.trans ?_
  have : ((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹ ≤ 1 := by norm_num [Nat.factorial]
  have h0 : 0 ≤ |x| ^ 3 := by positivity
  calc |x| ^ 3 * (((Nat.succ 3 : ℕ) : ℝ) * ((Nat.factorial 3 : ℕ) * (3 : ℕ) : ℝ)⁻¹) ≤ |x| ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left this h0
    _ = |x| ^ 3 := mul_one _

/-- `γ(φ) = e^{−iqφ}(1 − q + q e^{iφ})` -/
noncomputable def gam (q φ : ℝ) : ℂ := (1 - q) * cexp (((-q * φ : ℝ) : ℂ) * I) + q * cexp ((((1 - q) * φ : ℝ) : ℂ) * I)

lemma gam_eq (q φ : ℝ) : cexp (((-q * φ : ℝ) : ℂ) * I) * (1 - q + q * cexp ((φ : ℂ) * I)) = gam q φ := by
  unfold gam
  rw [mul_add, mul_comm (cexp _) (1 - (q : ℂ)), ← mul_assoc, mul_comm (cexp _) (q : ℂ), mul_assoc, ← Complex.exp_add]
  push_cast; ring_nf

lemma gam_approx (q φ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hφ : |φ| ≤ 1) :
    ‖gam q φ - (1 - q * (1 - q) * φ ^ 2 / 2)‖ ≤ |φ| ^ 3 := by
  have h1 := exp3 (-q * φ) (by rw [abs_mul, abs_neg, abs_of_nonneg hq0]; nlinarith [abs_nonneg φ])
  have h2 := exp3 ((1 - q) * φ) (by rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q)]; nlinarith [abs_nonneg φ])
  have e : gam q φ - (1 - q * (1 - q) * φ ^ 2 / 2) =
      (1 - q) * (cexp (((-q * φ : ℝ) : ℂ) * I) - (1 + ((-q * φ : ℝ) : ℂ) * I - ((-q * φ : ℝ) : ℂ) ^ 2 / 2)) +
      q * (cexp ((((1 - q) * φ : ℝ) : ℂ) * I) - (1 + (((1 - q) * φ : ℝ) : ℂ) * I - (((1 - q) * φ : ℝ) : ℂ) ^ 2 / 2)) := by
    unfold gam; push_cast; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have n1 : ‖((1 : ℂ) - q)‖ = 1 - q := by
    rw [show ((1 : ℂ) - q) = ((1 - q : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
  have n2 : ‖(q : ℂ)‖ = q := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
  rw [n1, n2]
  have a1 : |-q * φ| ^ 3 = q ^ 3 * |φ| ^ 3 := by rw [abs_mul, abs_neg, abs_of_nonneg hq0, mul_pow]
  have a2 : |(1 - q) * φ| ^ 3 = (1 - q) ^ 3 * |φ| ^ 3 := by
    rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - q), mul_pow]
  rw [a1] at h1; rw [a2] at h2
  have hq1' : 0 ≤ 1 - q := by linarith
  calc (1 - q) * ‖cexp (((-q * φ : ℝ) : ℂ) * I) - (1 + ((-q * φ : ℝ) : ℂ) * I - ((-q * φ : ℝ) : ℂ) ^ 2 / 2)‖ +
        q * ‖cexp ((((1 - q) * φ : ℝ) : ℂ) * I) - (1 + (((1 - q) * φ : ℝ) : ℂ) * I - (((1 - q) * φ : ℝ) : ℂ) ^ 2 / 2)‖
      ≤ (1 - q) * (q ^ 3 * |φ| ^ 3) + q * ((1 - q) ^ 3 * |φ| ^ 3) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 hq1') (mul_le_mul_of_nonneg_left h2 hq0)
    _ = q * (1 - q) * (q ^ 2 + (1 - q) ^ 2) * |φ| ^ 3 := by ring
    _ ≤ |φ| ^ 3 := by
        have : q * (1 - q) * (q ^ 2 + (1 - q) ^ 2) ≤ 1 := by nlinarith [mul_nonneg hq0 hq1']
        nlinarith [pow_nonneg (abs_nonneg φ) 3]

/-- `φ_L = u/σ_L`, `σ_L = √(L q (1−q))` -/
noncomputable def phiL (q u : ℝ) (L : ℕ) : ℝ := u / √(L * q * (1 - q))

/-- **The Gaussian limit.** `γ(u/σ_L)^L → e^{−u²/2}`. -/
theorem tendsto_gam (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) :
    Tendsto (fun L : ℕ => gam q (phiL q u L) ^ L) atTop (𝓝 (cexp (((-(u ^ 2 / 2)) : ℝ) : ℂ))) := by
  suffices h : Tendsto (fun L : ℕ => (L : ℂ) * (gam q (phiL q u L) - 1)) atTop (𝓝 (((-(u ^ 2 / 2)) : ℝ) : ℂ)) by
    have := Complex.tendsto_one_add_pow_exp_of_tendsto h
    simpa using this
  set s := q * (1 - q)
  have hs : 0 < s := by simp only [s]; nlinarith
  -- `L (γ − 1) = −u²/2 + L · err`
  have hmain : ∀ L : ℕ, 1 ≤ L → (L : ℂ) * (gam q (phiL q u L) - 1) =
      ((-(u ^ 2 / 2) : ℝ) : ℂ) + (L : ℂ) * (gam q (phiL q u L) - (1 - q * (1 - q) * (phiL q u L) ^ 2 / 2)) := by
    intro L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    have hφ2 : (L : ℝ) * q * (1 - q) * (phiL q u L) ^ 2 = u ^ 2 := by
      unfold phiL
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp
    have : ((L : ℂ) * (q * (1 - q) * (phiL q u L : ℂ) ^ 2 / 2)) = ((u ^ 2 / 2 : ℝ) : ℂ) := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hφ2
      push_cast at this ⊢
      linear_combination this / 2
    push_cast at this ⊢
    linear_combination (-1 : ℂ) * this
  -- the error tends to zero
  have herr : Tendsto (fun L : ℕ => (L : ℂ) * (gam q (phiL q u L) - (1 - q * (1 - q) * (phiL q u L) ^ 2 / 2)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbound : ∀ᶠ L : ℕ in atTop, ‖(L : ℂ) * (gam q (phiL q u L) - (1 - q * (1 - q) * (phiL q u L) ^ 2 / 2))‖ ≤
        |u| ^ 3 / s ^ ((3 : ℝ) / 2) * (1 / √L) := by
      have hev : ∀ᶠ L : ℕ in atTop, |phiL q u L| ≤ 1 := by
        have ht : Tendsto (fun L : ℕ => phiL q u L) atTop (𝓝 0) := by
          unfold phiL
          have : Tendsto (fun L : ℕ => √((L : ℝ) * q * (1 - q))) atTop atTop := by
            apply tendsto_sqrt_atTop.comp
            have : Tendsto (fun L : ℕ => (L : ℝ) * s) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_mul_const hs
            refine this.congr (fun L => ?_); simp only [s]; ring
          exact (tendsto_const_nhds (x := u)).div_atTop this
        have := (ht.abs).eventually (gt_mem_nhds (show |(0 : ℝ)| < 1 by norm_num))
        exact this.mono fun L h => h.le
      filter_upwards [hev, eventually_ge_atTop 1] with L hL hL1
      have hL' : (0 : ℝ) < L := by exact_mod_cast hL1
      rw [norm_mul, Complex.norm_natCast]
      have ha := gam_approx q (phiL q u L) hq0.le hq1.le hL
      have hφ3 : |phiL q u L| ^ 3 = |u| ^ 3 / ((L : ℝ) * s) ^ ((3 : ℝ) / 2) := by
        unfold phiL
        rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_pow]
        congr 1
        rw [show (L : ℝ) * q * (1 - q) = (L : ℝ) * s by simp only [s]; ring, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      calc (L : ℝ) * ‖gam q (phiL q u L) - (1 - q * (1 - q) * (phiL q u L) ^ 2 / 2)‖ ≤
            (L : ℝ) * |phiL q u L| ^ 3 := mul_le_mul_of_nonneg_left ha hL'.le
        _ = |u| ^ 3 / s ^ ((3 : ℝ) / 2) * (1 / √L) := by
            rw [hφ3, Real.mul_rpow hL'.le hs.le, Real.sqrt_eq_rpow]
            have h32 : (L : ℝ) ^ ((3 : ℝ) / 2) = L * (L : ℝ) ^ ((1 : ℝ) / 2) := by
              rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hL', Real.rpow_one]
            rw [h32]
            have : 0 < (L : ℝ) ^ ((1 : ℝ) / 2) := by positivity
            have : 0 < s ^ ((3 : ℝ) / 2) := by positivity
            field_simp
    have hlim : Tendsto (fun L : ℕ => |u| ^ 3 / s ^ ((3 : ℝ) / 2) * (1 / √(L : ℝ))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = |u| ^ 3 / s ^ ((3 : ℝ) / 2) * 0 by ring]
      apply Tendsto.const_mul
      have : Tendsto (fun L : ℕ => √(L : ℝ)) atTop atTop := tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      exact (this.inv_tendsto_atTop).congr (fun L => by simp)
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim
  have : Tendsto (fun L : ℕ => ((-(u ^ 2 / 2) : ℝ) : ℂ) + (L : ℂ) * (gam q (phiL q u L) -
      (1 - q * (1 - q) * (phiL q u L) ^ 2 / 2))) atTop (𝓝 (((-(u ^ 2 / 2) : ℝ) : ℂ))) := by
    have := (tendsto_const_nhds (x := ((-(u ^ 2 / 2) : ℝ) : ℂ))).add herr
    rwa [add_zero] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  rw [hmain L hL]

end E5

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

section CLT

variable (q : ℝ)

noncomputable def zq : ℝ := q / (1 - q)
noncomputable def cw (L p : ℕ) : ℝ := Real.log p * zq q ^ s2 p
noncomputable def Zt (L : ℕ) : ℝ := tiltSum L (zq q)
noncomputable def sig (L : ℕ) : ℝ := √(L * q * (1 - q))
noncomputable def xp (L p : ℕ) : ℝ := ((s2 p : ℝ) - L * q) / sig q L

/-- the tilted probability measure on the normalized digit sums -/
noncomputable def nuM (L : ℕ) : Measure ℝ :=
  ∑ p ∈ primesBelow L, (Real.toNNReal (cw q L p / Zt q L)) • Measure.dirac (xp q L p)

variable {q}

lemma zq_pos (hq0 : 0 < q) (hq1 : q < 1) : 0 < zq q := div_pos hq0 (by linarith)

lemma cw_nonneg (hq0 : 0 < q) (hq1 : q < 1) (L p : ℕ) : 0 ≤ cw q L p := by
  unfold cw
  have := zq_pos hq0 hq1
  rcases Nat.eq_zero_or_pos p with h | h
  · subst h; simp
  · have : (1 : ℝ) ≤ p := by exact_mod_cast h
    have := Real.log_nonneg this
    positivity

lemma Zt_eq (L : ℕ) : Zt q L = ∑ p ∈ primesBelow L, cw q L p := rfl

lemma two_mem_primesBelow (L : ℕ) (hL : 2 ≤ L) : 2 ∈ primesBelow L := by
  simp only [primesBelow, mem_filter, mem_range]
  refine ⟨?_, Nat.prime_two⟩
  calc 2 < 2 ^ 2 := by norm_num
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL

lemma Zt_pos (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (hL : 2 ≤ L) : 0 < Zt q L := by
  rw [Zt_eq]
  have h2 := two_mem_primesBelow L hL
  have hc2 : 0 < cw q L 2 := by
    unfold cw
    have := zq_pos hq0 hq1
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  calc 0 < cw q L 2 := hc2
    _ ≤ ∑ p ∈ primesBelow L, cw q L p :=
        single_le_sum (fun p _ => cw_nonneg hq0 hq1 L p) h2

lemma nuM_univ (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (hL : 2 ≤ L) : nuM q L Set.univ = 1 := by
  have hZ := Zt_pos hq0 hq1 L hL
  unfold nuM
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), ENNReal.smul_def, smul_eq_mul,
    mul_one]
  rw [← ENNReal.coe_finsetSum, ← Real.toNNReal_sum_of_nonneg (fun p _ => div_nonneg (cw_nonneg hq0 hq1 L p) hZ.le),
    ← Finset.sum_div, ← Zt_eq, div_self hZ.ne']
  simp

/-- the probability measures (a Dirac mass for `L < 2`) -/
noncomputable def nuP' (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (h : 2 ≤ L) : ProbabilityMeasure ℝ :=
  (⟨nuM q L, ⟨nuM_univ hq0 hq1 L h⟩⟩ : ProbabilityMeasure ℝ)

/-- the shifted sequence `ν_{L+2}` -/
noncomputable def nuS (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) : ProbabilityMeasure ℝ :=
  nuP' hq0 hq1 (L + 2) (by omega)

lemma nuS_eq (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) :
    ((nuS hq0 hq1 L : ProbabilityMeasure ℝ) : Measure ℝ) = nuM q (L + 2) := rfl

lemma charFun_nuM (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (u : ℝ) :
    charFun (nuM q L) u = ∑ p ∈ primesBelow L, ((Real.toNNReal (cw q L p / Zt q L) : ℝ) : ℂ) *
      cexp (u * xp q L p * I) := by
  rw [charFun_apply_real]
  unfold nuM
  rw [integral_finsetSum_measure]
  · apply sum_congr rfl; intro p _
    rw [integral_smul_nnreal_measure, integral_dirac]
    rw [NNReal.smul_def, Complex.real_smul]
  · intro p _
    apply Integrable.smul_measure_nnreal
    exact integrable_dirac enorm_lt_top

end CLT

end E5

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

section CLT2

variable {q : ℝ}

lemma phiL_sig (q u : ℝ) (L : ℕ) : phiL q u L = u / sig q L := rfl

/-- `β = 1 − q + q e^{iφ}` -/
noncomputable def bet (q φ : ℝ) : ℂ := 1 - q + q * cexp (φ * I)

lemma one_add_w (hq1 : q < 1) (φ : ℝ) : 1 + (zq q : ℂ) * cexp (φ * I) = (1 + zq q) * bet q φ := by
  unfold zq bet
  have : (1 : ℂ) - q ≠ 0 := by
    rw [sub_ne_zero]; intro h; have := congrArg Complex.re h; simp at this; linarith
  push_cast
  field_simp
  ring

lemma charFun_eq (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (u : ℝ) :
    charFun (nuM q L) u = (1 / (Zt q L : ℂ)) * cexp (((-(phiL q u L * (L * q)) : ℝ) : ℂ) * I) *
      tiltSumC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I)) := by
  rw [charFun_nuM hq0 hq1, tiltSumC, mul_sum]
  apply sum_congr rfl; intro p _
  have hc := cw_nonneg hq0 hq1 L p
  have hZ0 : 0 ≤ Zt q L := by rw [Zt_eq]; exact sum_nonneg fun p _ => cw_nonneg hq0 hq1 L p
  rcases eq_or_lt_of_le hZ0 with hZ | hZ
  · rw [← hZ]; simp
  · rw [Real.coe_toNNReal _ (div_nonneg hc hZ.le)]
    have hx : (u : ℂ) * (xp q L p : ℂ) * I =
        ((-(phiL q u L * (L * q)) : ℝ) : ℂ) * I + (s2 p : ℂ) * ((phiL q u L : ℂ) * I) := by
      unfold xp phiL sig; push_cast; ring
    rw [hx, Complex.exp_add, Complex.exp_nat_mul, mul_pow]
    unfold cw
    push_cast
    ring

end CLT2

end E5

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

section CLT3

variable {q : ℝ}

lemma main_ratio (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (φ : ℝ) (hb : bet q φ ≠ 0) :
    cexp (((-(φ * (L * q))) : ℝ) * I) * mainTC L ((zq q : ℂ) * cexp ((φ : ℂ) * I)) =
      (mainT L (zq q) : ℂ) * (cexp ((φ : ℂ) * I) / bet q φ) * gam q φ ^ L := by
  rw [← gam_eq, mul_pow, ← Complex.exp_nat_mul]
  unfold mainTC mainT
  rw [one_add_w hq1]
  have h1 : (1 : ℂ) + zq q ≠ 0 := by
    have : (0 : ℝ) < 1 + zq q := by unfold zq; have : 0 < 1 - q := by linarith
                                    positivity
    exact_mod_cast this.ne'
  have hbet : bet q φ = 1 - q + q * cexp (φ * I) := rfl
  rw [← hbet]
  push_cast
  field_simp
  rw [mul_pow]
  ring

lemma phiL_tendsto (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) : Tendsto (fun L : ℕ => phiL q u L) atTop (𝓝 0) := by
  unfold phiL
  have hs : 0 < q * (1 - q) := by nlinarith
  have : Tendsto (fun L : ℕ => √((L : ℝ) * q * (1 - q))) atTop atTop := by
    apply tendsto_sqrt_atTop.comp
    have : Tendsto (fun L : ℕ => (L : ℝ) * (q * (1 - q))) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_const hs
    refine this.congr (fun L => ?_); ring
  exact (tendsto_const_nhds (x := u)).div_atTop this

lemma bet_tendsto (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) :
    Tendsto (fun L : ℕ => bet q (phiL q u L)) atTop (𝓝 1) := by
  have hc : Continuous (fun φ : ℝ => bet q φ) := by unfold bet; fun_prop
  have := (hc.tendsto 0).comp (phiL_tendsto hq0 hq1 u)
  have h0 : bet q 0 = 1 := by simp [bet]
  rw [h0] at this; exact this

lemma expI_tendsto (hq0 : 0 < q) (hq1 : q < 1) (u : ℝ) :
    Tendsto (fun L : ℕ => cexp ((phiL q u L : ℂ) * I)) atTop (𝓝 1) := by
  have hc : Continuous (fun φ : ℝ => cexp ((φ : ℂ) * I)) := by fun_prop
  have := (hc.tendsto 0).comp (phiL_tendsto hq0 hq1 u)
  have h0 : cexp (((0 : ℝ) : ℂ) * I) = 1 := by simp
  rw [h0] at this; exact this

/-- a ratio within `C/L` of `1` tends to `1` -/
lemma ratio_tendsto (f g : ℕ → ℂ) (C : ℝ) (hg : ∀ᶠ L in atTop, g L ≠ 0)
    (h : ∀ᶠ L : ℕ in atTop, ‖f L - g L‖ ≤ C * (L : ℝ) ^ (-(1 : ℝ)) * ‖g L‖) :
    Tendsto (fun L => f L / g L) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : ∀ᶠ L : ℕ in atTop, ‖f L / g L - 1‖ ≤ C * (L : ℝ) ^ (-(1 : ℝ)) := by
    filter_upwards [hg, h] with L hgL hL
    rw [div_sub_one hgL, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.2 hgL)]; exact hL
  have hlim : Tendsto (fun L : ℕ => C * (L : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = C * 0 by ring]
    apply Tendsto.const_mul
    exact (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hlim

end CLT3

end E5

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

section CLT4

variable {q : ℝ}

lemma zq_ratio (hq1 : q < 1) : zq q / (1 + zq q) = q := by
  unfold zq; have : 1 - q ≠ 0 := by linarith
  field_simp; ring

lemma mainT_pos' (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) : 0 < mainT L (zq q) := by
  unfold mainT; have := zq_pos hq0 hq1; positivity

lemma mainTC_ne (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (φ : ℝ) (hb : bet q φ ≠ 0) :
    mainTC L ((zq q : ℂ) * cexp ((φ : ℂ) * I)) ≠ 0 := by
  unfold mainTC
  rw [one_add_w hq1]
  have hz : (zq q : ℂ) ≠ 0 := by exact_mod_cast (zq_pos hq0 hq1).ne'
  have h1 : (1 : ℂ) + zq q ≠ 0 := by
    have : (0 : ℝ) < 1 + zq q := by have := zq_pos hq0 hq1; linarith
    exact_mod_cast this.ne'
  have := Complex.exp_ne_zero ((φ : ℂ) * I)
  apply mul_ne_zero
  · exact div_ne_zero (mul_ne_zero two_ne_zero (mul_ne_zero hz this)) (mul_ne_zero h1 hb)
  · exact pow_ne_zero _ (mul_ne_zero h1 hb)

/-- **The characteristic functions converge** to `e^{−u²/2}`, modulo Theorem 6.14 for complex tilts. -/
theorem charFun_tendsto {qlo qhi : ℝ} (hT : TiltPNTc qlo qhi) (hq0 : 0 < q) (hq1 : q < 1)
    (hlo : qlo ≤ q) (hhi : q ≤ qhi) (u : ℝ) :
    Tendsto (fun L : ℕ => charFun (nuM q L) u) atTop (𝓝 (cexp (((-(u ^ 2 / 2)) : ℝ) : ℂ))) := by
  have hs : 0 < q * (1 - q) := by nlinarith
  set C₀ := |u| / √(q * (1 - q)) + 1
  have hC₀ : 0 < C₀ := by positivity
  obtain ⟨C, L₀, hC⟩ := hT 1 one_pos C₀ hC₀
  have hzr := zq_ratio hq1
  have hzpos := zq_pos hq0 hq1
  -- `|φ_L| ≤ C₀/√L`
  have hφ : ∀ L : ℕ, 1 ≤ L → |phiL q u L| ≤ C₀ / √L := by
    intro L hL
    have hL' : (0 : ℝ) < L := by exact_mod_cast hL
    unfold phiL
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), show (L : ℝ) * q * (1 - q) = L * (q * (1 - q)) by ring,
      Real.sqrt_mul hL'.le, div_le_div_iff₀ (by positivity) (by positivity)]
    have : |u| ≤ C₀ * √(q * (1 - q)) := by
      simp only [C₀]; rw [add_mul, div_mul_cancel₀ _ (by positivity)]; have := Real.sqrt_nonneg (q * (1 - q))
      linarith
    nlinarith [Real.sqrt_nonneg (L : ℝ)]
  -- the two ratios
  have hb := bet_tendsto hq0 hq1 u
  have hbne : ∀ᶠ L : ℕ in atTop, bet q (phiL q u L) ≠ 0 :=
    hb.eventually (isOpen_ne.mem_nhds one_ne_zero)
  have hR1 : Tendsto (fun L : ℕ => tiltSumC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I)) /
      mainTC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I))) atTop (𝓝 1) := by
    apply ratio_tendsto _ _ C (hbne.mono fun L h => mainTC_ne hq0 hq1 L _ h)
    filter_upwards [eventually_ge_atTop (max 1 L₀)] with L hL
    have := hC L (le_of_max_le_right hL) (zq q) hzpos (by rw [hzr]; exact hlo) (by rw [hzr]; exact hhi)
      (phiL q u L) (hφ L (le_of_max_le_left hL))
    simpa [Real.rpow_neg_one] using this
  have hR0 : Tendsto (fun L : ℕ => (Zt q L : ℂ) / (mainT L (zq q) : ℂ)) atTop (𝓝 1) := by
    apply ratio_tendsto _ _ C (Eventually.of_forall fun L => by exact_mod_cast (mainT_pos' hq0 hq1 L).ne')
    filter_upwards [eventually_ge_atTop (max 1 L₀)] with L hL
    have := hC L (le_of_max_le_right hL) (zq q) hzpos (by rw [hzr]; exact hlo) (by rw [hzr]; exact hhi) 0
      (by simp; positivity)
    have e1 : tiltSumC L ((zq q : ℂ) * cexp (((0 : ℝ) : ℂ) * I)) = (Zt q L : ℂ) := by
      simp [tiltSumC, Zt, tiltSum, primesBelow]
    have e2 : mainTC L ((zq q : ℂ) * cexp (((0 : ℝ) : ℂ) * I)) = (mainT L (zq q) : ℂ) := by
      simp [mainTC, mainT]
    rw [e1, e2] at this
    simpa [Real.rpow_neg_one] using this
  have hlim : Tendsto (fun L : ℕ => ((Zt q L : ℂ) / (mainT L (zq q) : ℂ))⁻¹ *
      (cexp ((phiL q u L : ℂ) * I) / bet q (phiL q u L)) * gam q (phiL q u L) ^ L *
      (tiltSumC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I)) /
        mainTC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I)))) atTop
      (𝓝 ((1 : ℂ)⁻¹ * (1 / 1) * cexp (((-(u ^ 2 / 2)) : ℝ) : ℂ) * 1)) := by
    apply Tendsto.mul _ hR1
    apply Tendsto.mul _ (tendsto_gam q hq0 hq1 u)
    exact (hR0.inv₀ one_ne_zero).mul ((expI_tendsto hq0 hq1 u).div hb one_ne_zero)
  simp only [inv_one, div_one, one_mul, mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hbne, eventually_ge_atTop 2] with L hbL hL2
  have hZ := Zt_pos hq0 hq1 L hL2
  have hZc : (Zt q L : ℂ) ≠ 0 := by exact_mod_cast hZ.ne'
  have hM : (mainT L (zq q) : ℂ) ≠ 0 := by exact_mod_cast (mainT_pos' hq0 hq1 L).ne'
  have hMC := mainTC_ne hq0 hq1 L _ hbL
  rw [charFun_eq hq0 hq1 L u, inv_div]
  have hr := main_ratio hq0 hq1 L (phiL q u L) hbL
  set E := cexp (((-(phiL q u L * (L * q))) : ℝ) * I)
  set T := tiltSumC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I))
  set MC := mainTC L ((zq q : ℂ) * cexp ((phiL q u L : ℂ) * I))
  set M := (mainT L (zq q) : ℂ)
  set G := cexp ((phiL q u L : ℂ) * I) / bet q (phiL q u L) * gam q (phiL q u L) ^ L
  have e1 : M / (Zt q L : ℂ) * (cexp ((phiL q u L : ℂ) * I) / bet q (phiL q u L)) * gam q (phiL q u L) ^ L *
      (T / MC) = (1 / (Zt q L : ℂ)) * (M * (cexp ((phiL q u L : ℂ) * I) / bet q (phiL q u L)) *
        gam q (phiL q u L) ^ L) * T / MC := by ring
  rw [e1, ← hr]
  field_simp

end CLT4

end E5

namespace E5

open Real Finset Filter Topology Complex MeasureTheory ProbabilityTheory

section CLT5

variable {q : ℝ}

lemma sig_pos (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (hL : 1 ≤ L) : 0 < sig q L := by
  unfold sig; apply Real.sqrt_pos.2
  have : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have : 0 < 1 - q := by linarith
  positivity

open Classical in
lemma nuM_Icc (hq0 : 0 < q) (hq1 : q < 1) (L : ℕ) (hL : 2 ≤ L) (a b : ℝ) :
    (nuM q L (Set.Icc a b)).toReal =
      (∑ p ∈ (primesBelow L).filter (fun p => L * q + a * sig q L ≤ (s2 p : ℝ) ∧
        (s2 p : ℝ) ≤ L * q + b * sig q L), cw q L p) / Zt q L := by
  have hZ := Zt_pos hq0 hq1 L hL
  have hσ := sig_pos hq0 hq1 L (by omega)
  unfold nuM
  rw [Measure.finsetSum_apply]
  simp only [Measure.smul_apply, ENNReal.smul_def, smul_eq_mul]
  rw [ENNReal.toReal_sum (fun p _ => by
    apply ENNReal.mul_ne_top ENNReal.coe_ne_top; exact measure_ne_top _ _)]
  rw [sum_div, sum_filter]
  apply sum_congr rfl; intro p _
  rw [Measure.dirac_apply' _ measurableSet_Icc, ENNReal.toReal_mul, ENNReal.coe_toReal,
    Real.coe_toNNReal _ (div_nonneg (cw_nonneg hq0 hq1 L p) hZ.le)]
  have hiff : xp q L p ∈ Set.Icc a b ↔ (L * q + a * sig q L ≤ (s2 p : ℝ) ∧ (s2 p : ℝ) ≤ L * q + b * sig q L) := by
    unfold xp
    rw [Set.mem_Icc, le_div_iff₀ hσ, div_le_iff₀ hσ]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases h : xp q L p ∈ Set.Icc a b
  · rw [Set.indicator_of_mem h, if_pos (hiff.1 h)]; simp
  · rw [Set.indicator_of_notMem h, if_neg (fun h' => h (hiff.2 h'))]; simp

/-- **Corollary 6.16 (a tilted central limit theorem)**, modulo Theorem 6.14 for complex tilts on the
v24 window: for `q ∈ [0.416, 0.584]`, `z = q/(1−q)`, `μ_L = Lq`, `σ_L² = Lq(1−q)` and `a ≤ b`,
`Σ_{p<2^L, μ_L + aσ_L ≤ s₂(p) ≤ μ_L + bσ_L} (log p) z^{s₂(p)} = (2z/(1+z))(1+z)^L (Φ(b) − Φ(a) + o(1))`. -/
theorem cor_6_16 (hT : TiltPNTc (4159 / 10000) (5841 / 10000)) (q : ℝ) (hq1 : 416 / 1000 ≤ q)
    (hq2 : q ≤ 584 / 1000) (a b : ℝ) (hab : a ≤ b) :
    Tendsto (fun L : ℕ => (∑ p ∈ (primesBelow L).filter (fun p => L * q + a * √(L * q * (1 - q)) ≤ (s2 p : ℝ) ∧
        (s2 p : ℝ) ≤ L * q + b * √(L * q * (1 - q))), Real.log p * (q / (1 - q)) ^ s2 p) / mainT L (q / (1 - q)))
      atTop (𝓝 ((gaussianReal 0 1 (Set.Icc a b)).toReal)) := by
  classical
  have hq0 : 0 < q := by linarith
  have hq1' : q < 1 := by linarith
  -- Lévy's continuity theorem
  set γ : ProbabilityMeasure ℝ := ⟨gaussianReal 0 1, inferInstance⟩
  have hlev : Tendsto (fun L => nuS hq0 hq1' L) atTop (𝓝 γ) := by
    rw [ProbabilityMeasure.tendsto_iff_tendsto_charFun]
    intro t
    have h1 := (charFun_tendsto hT hq0 hq1' (by linarith) (by linarith) t).comp (tendsto_add_atTop_nat 2)
    have h2 : charFun ((γ : ProbabilityMeasure ℝ) : Measure ℝ) t = cexp (((-(t ^ 2 / 2)) : ℝ) : ℂ) := by
      show charFun (gaussianReal 0 1) t = _
      rw [charFun_gaussianReal]; push_cast; ring_nf
    rw [h2]
    exact h1
  -- portmanteau on `[a, b]`
  have hnull : (γ : Measure ℝ) (frontier (Set.Icc a b)) = 0 := by
    rw [frontier_Icc hab]
    haveI := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
    show gaussianReal 0 1 {a, b} = 0
    exact (Set.toFinite _).measure_zero _
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hlev hnull
  have hport' : Tendsto (fun L => (nuM q (L + 2) (Set.Icc a b)).toReal) atTop
      (𝓝 ((gaussianReal 0 1 (Set.Icc a b)).toReal)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hport
  -- the normalization `Z_L / mainT_L → 1`
  have hR0 : Tendsto (fun L : ℕ => Zt q L / mainT L (zq q)) atTop (𝓝 1) := by
    obtain ⟨C, L₀, hC⟩ := hT 1 one_pos 1 one_pos
    have hzr := zq_ratio hq1'
    have hzpos := zq_pos hq0 hq1'
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hb : ∀ᶠ L : ℕ in atTop, ‖Zt q L / mainT L (zq q) - 1‖ ≤ C * (L : ℝ) ^ (-(1 : ℝ)) := by
      filter_upwards [eventually_ge_atTop (max 1 L₀)] with L hL
      have := hC L (le_of_max_le_right hL) (zq q) hzpos (by rw [hzr]; linarith) (by rw [hzr]; linarith) 0
        (by simp)
      have e1 : tiltSumC L ((zq q : ℂ) * cexp (((0 : ℝ) : ℂ) * I)) = (Zt q L : ℂ) := by
        simp [tiltSumC, Zt, tiltSum, primesBelow]
      have e2 : mainTC L ((zq q : ℂ) * cexp (((0 : ℝ) : ℂ) * I)) = (mainT L (zq q) : ℂ) := by
        simp [mainTC, mainT]
      rw [e1, e2, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real] at this
      have hM := mainT_pos' hq0 hq1' L
      rw [div_sub_one hM.ne', norm_div, div_le_iff₀ (by rw [Real.norm_eq_abs, abs_of_pos hM]; exact hM)]
      exact this
    have hlim : Tendsto (fun L : ℕ => C * (L : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = C * 0 by ring]
      exact ((tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop).const_mul C
    exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hb hlim
  have hprod := (hR0.comp (tendsto_add_atTop_nat 2)).mul hport'
  rw [one_mul] at hprod
  rw [← tendsto_add_atTop_iff_nat 2]
  refine hprod.congr' (Eventually.of_forall fun L => ?_)
  simp only [Function.comp]
  rw [nuM_Icc hq0 hq1' (L + 2) (by omega)]
  have hZ := Zt_pos hq0 hq1' (L + 2) (by omega)
  have hM := mainT_pos' hq0 hq1' (L + 2)
  unfold cw zq sig
  field_simp

end CLT5

end E5
