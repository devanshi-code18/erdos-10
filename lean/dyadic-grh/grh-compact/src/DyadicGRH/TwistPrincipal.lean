import DyadicGRH.TwistPrincipalParts

/-!
# `PrincipalTwistBound` from RH

`principalTwistBound_of_RH : RiemannHypothesis → PrincipalTwistBound`; see
`DyadicGRH.TwistPrincipalParts` for the route.
-/

namespace DyadicGRH.TwistP

noncomputable section

open Finset MeasureTheory intervalIntegral

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `A(t) = Σ_{k ≤ t} (Λ(k) − 1_{k≥1}) = ψ(t) − ⌊t⌋` -/
def Acum (t : ℝ) : ℂ := ∑ k ∈ Icc 0 ⌊t⌋₊, ccoef k

/-- `W(t) = A(t) + Z(t)` -/
def Wfun (T t : ℝ) : ℂ := Acum t + zsum T t

lemma norm_Acum_le (t : ℝ) (ht : 0 ≤ t) : ‖Acum t‖ ≤ 7 * t := by
  unfold Acum
  rw [sum_ccoef]
  have hpsi := Chebyshev.psi_nonneg t
  have h6 : Chebyshev.psi t ≤ 6 * t := by
    rw [← sum_vonMangoldt_Icc_eq_psi]; exact sum_vonMangoldt_Icc_le t ht
  have hfl : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Complex.norm_natCast, Real.norm_of_nonneg hpsi]
  linarith

lemma intervalIntegrable_Acum (β a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t => deriv (phase β) t * Acum t) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact integrableOn_mul_sum_Icc ccoef ha (continuous_deriv_phase β).integrableOn_Icc

/-- `‖Σ_{m ≤ Y} Λ(m) e(mβ) − Σ_{m ≤ Y} e(mβ)‖ ≤ 7Y` (trivial bound). -/
lemma prefix_sub_V_trivial (Y β : ℝ) (hY : 0 ≤ Y) :
    ‖signedPrefixLambda Y β - signedPrefixV Y β‖ ≤ 7 * Y := by
  unfold signedPrefixLambda signedPrefixV
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖∑ m ∈ Icc 1 ⌊Y⌋₊, (Λ m : ℂ) * signedPhase ((m : ℝ) * β)‖ ≤ 6 * Y := by
    refine (norm_sum_le _ _).trans ?_
    refine le_trans (le_of_eq ?_) (sum_vonMangoldt_Icc_le Y hY)
    apply sum_congr rfl
    intro m _
    rw [norm_mul, norm_phase, mul_one, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  have h2 : ‖∑ m ∈ Icc 1 ⌊Y⌋₊, signedPhase ((m : ℝ) * β)‖ ≤ Y := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_phase, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
    exact Nat.floor_le hY
  linarith

set_option maxHeartbeats 4000000 in
/-- The zeta part: for `Y ≥ Y₀`,
`‖Σ_{m≤Y} Λ(m)e(mβ) − Σ_{m≤Y} e(mβ)‖ ≤ C (√Y √(1+|β|Y) log² Y + Y^{1/10} (1+|β|Y) log² Y)`. -/
theorem prefix_sub_V (hRH : RiemannHypothesis) :
    ∃ C Y₀ : ℝ, 0 < C ∧ 5 ≤ Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ β : ℝ,
      ‖signedPrefixLambda Y β - signedPrefixV Y β‖ ≤
        C * (Real.sqrt Y * Real.sqrt (1 + |β| * Y) * Real.log Y ^ 2 +
          Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * Real.log Y ^ 2) := by
  obtain ⟨CE, X₁, hE⟩ := E4RH.explicit_range hRH
  obtain ⟨A, hA⟩ := E4RH.localZeroCount_of_RH hRH
  have hA0 := E4RH.A_nonneg hA
  obtain ⟨C₀, hC₀, hI⟩ := zeroIntegral_bound
  set CE' := max CE 0 with hCE'
  have hCE0 : 0 ≤ CE' := le_max_right _ _
  refine ⟨8 * CE' + 100 + 240 * A + 160 * C₀ * A, max 5 X₁, by positivity, le_max_left _ _,
    fun Y hY β => ?_⟩
  have hY5 : 5 ≤ Y := (le_max_left _ _).trans hY
  have hY0 : 0 < Y := by linarith
  have hY2 : 2 ≤ Y := by linarith
  obtain ⟨T, hT1, hT2, hR⟩ := hE Y ((le_max_right _ _).trans hY)
  have hY3 : (125 : ℝ) ≤ Y ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hY5 3; norm_num at this; linarith
  have hT0 : 0 ≤ T := by linarith
  set L := Real.log Y with hL
  have hL1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hpi := Real.pi_pos
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  set E := CE' * Y ^ (1 / 10 : ℝ) * L ^ 2 with hEdef
  have hY10 : 1 ≤ Y ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hE0 : 0 ≤ E := by positivity
  -- the explicit formula on `[2, Y]`
  have hW : ∀ t ∈ Set.Icc (2 : ℝ) Y, ‖Wfun T t‖ ≤ E + 1 := by
    intro t ht
    have h1 := hR t ⟨ht.1, by linarith [ht.2]⟩
    have ht0 : 0 ≤ t := by linarith [ht.1]
    have e : Wfun T t = (((Chebyshev.psi t : ℝ) : ℂ) - t + zsum T t) +
        (((t - ⌊t⌋₊ : ℝ)) : ℂ) := by
      simp only [Wfun, Acum, sum_ccoef]; push_cast; ring
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine h1.trans ?_
      rw [hEdef]
      have : 0 ≤ Y ^ (1 / 10 : ℝ) * L ^ 2 := by positivity
      nlinarith [le_max_left CE 0]
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [Nat.floor_le ht0])]
      linarith [Nat.lt_floor_add_one t]
  -- the decomposition
  have habel : signedPrefixLambda Y β - signedPrefixV Y β =
      phase β Y * Acum Y - ∫ t in (0 : ℝ)..Y, deriv (phase β) t * Acum t :=
    abel_prefix Y β hY0.le
  have hsplit : ∫ t in (0 : ℝ)..Y, deriv (phase β) t * Acum t =
      (∫ t in (0 : ℝ)..2, deriv (phase β) t * Acum t) +
        ∫ t in (2 : ℝ)..Y, deriv (phase β) t * Acum t :=
    (integral_add_adjacent_intervals (intervalIntegrable_Acum β 0 2 le_rfl (by norm_num))
      (intervalIntegrable_Acum β 2 Y (by norm_num) hY2)).symm
  have hZint : IntervalIntegrable (fun t => deriv (phase β) t * zsum T t) volume 2 Y :=
    ((continuous_deriv_phase β).continuousOn.mul
      ((continuousOn_zsum T).mono (uIcc_two_sub hY2))).intervalIntegrable
  have hWsplit : ∫ t in (2 : ℝ)..Y, deriv (phase β) t * Wfun T t =
      (∫ t in (2 : ℝ)..Y, deriv (phase β) t * Acum t) +
        ∫ t in (2 : ℝ)..Y, deriv (phase β) t * zsum T t := by
    rw [← integral_add (intervalIntegrable_Acum β 2 Y (by norm_num) hY2) hZint]
    apply integral_congr
    intro t _
    simp only [Wfun]
    ring
  have hibp := ibp_zsum T Y β hY2
  have hzi := integral_zsum' hRH T Y β hY2
  set S := ∑ ρ ∈ E4RH.Z (-T) T, (riemannZeta.order ρ : ℂ) * zeroIntegral Y β ρ.im with hS
  have key : signedPrefixLambda Y β - signedPrefixV Y β =
      phase β Y * Wfun T Y - (∫ t in (0 : ℝ)..2, deriv (phase β) t * Acum t) -
        (∫ t in (2 : ℝ)..Y, deriv (phase β) t * Wfun T t) - zsum T 2 * phase β 2 - S := by
    rw [habel, hsplit, hWsplit, hibp, hzi]
    simp only [Wfun]
    ring
  -- the five bounds
  have hβ0 : 0 ≤ |β| := abs_nonneg β
  have b1 : ‖phase β Y * Wfun T Y‖ ≤ E + 1 := by
    rw [norm_mul, phase, norm_phase, one_mul]; exact hW Y ⟨hY2, le_rfl⟩
  have b2 : ‖∫ t in (0 : ℝ)..2, deriv (phase β) t * Acum t‖ ≤ 2 * Real.pi * |β| * 14 * 2 := by
    have := norm_integral_le_of_norm_le_const (a := 0) (b := 2)
      (f := fun t => deriv (phase β) t * Acum t) (C := 2 * Real.pi * |β| * 14) (by
        intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        rw [norm_mul]
        unfold phase
        rw [norm_deriv_phase]
        have := norm_Acum_le t ht.1.le
        have h14 : ‖Acum t‖ ≤ 14 := by linarith [ht.2]
        exact mul_le_mul_of_nonneg_left h14 (by positivity))
    simpa using this
  have b3 : ‖∫ t in (2 : ℝ)..Y, deriv (phase β) t * Wfun T t‖ ≤
      2 * Real.pi * |β| * (E + 1) * Y := by
    have := norm_integral_le_of_norm_le_const (a := 2) (b := Y)
      (f := fun t => deriv (phase β) t * Wfun T t) (C := 2 * Real.pi * |β| * (E + 1)) (by
        intro t ht
        rw [Set.uIoc_of_le hY2] at ht
        rw [norm_mul]
        unfold phase
        rw [norm_deriv_phase]
        exact mul_le_mul_of_nonneg_left (hW t ⟨ht.1.le, ht.2⟩) (by positivity))
    refine this.trans ?_
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ Y - 2)]
    have : 0 ≤ 2 * Real.pi * |β| * (E + 1) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) this
  set ZB := 2 * A * Real.log (T + 4) * (1 + Real.log (⌊T⌋₊ + 1 : ℕ)) with hZBdef
  have b4 : ‖zsum T 2 * phase β 2‖ ≤ 6 * ZB := by
    rw [norm_mul, phase, norm_phase, mul_one]; exact norm_zsum_two hRH hA T hT0
  have b5 : ‖S‖ ≤ C₀ * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) * ZB :=
    norm_zero_terms hRH hA hC₀ hI T Y β hT0 hY2
  -- `ZB ≤ 40 A L²`
  have hY4 : T + 4 ≤ Y ^ 4 := by
    have : Y ^ 4 = Y * Y ^ 3 := by ring
    nlinarith
  have hlT4 : Real.log (T + 4) ≤ 4 * L := by
    have := Real.log_le_log (by linarith) hY4
    rw [Real.log_pow] at this; push_cast at this; rw [hL]; linarith
  have hlT1 : Real.log (⌊T⌋₊ + 1 : ℕ) ≤ 4 * L := by
    have h1 : ((⌊T⌋₊ + 1 : ℕ) : ℝ) ≤ T + 4 := by push_cast; linarith [Nat.floor_le hT0]
    exact (Real.log_le_log (by positivity) h1).trans hlT4
  have hlT40 : 0 ≤ Real.log (T + 4) := Real.log_nonneg (by linarith)
  have hlT10 : 0 ≤ Real.log (⌊T⌋₊ + 1 : ℕ) := Real.log_nonneg (by
    have : (1 : ℝ) ≤ ((⌊T⌋₊ + 1 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg ⌊T⌋₊ : (0 : ℝ) ≤ _)]
    exact this)
  have hZB : ZB ≤ 40 * A * L ^ 2 := by
    rw [hZBdef]
    have h1 : 1 + Real.log (⌊T⌋₊ + 1 : ℕ) ≤ 5 * L := by linarith
    calc 2 * A * Real.log (T + 4) * (1 + Real.log (⌊T⌋₊ + 1 : ℕ)) ≤ 2 * A * (4 * L) * (5 * L) := by
          gcongr
      _ = 40 * A * L ^ 2 := by ring
  have hZB0 : 0 ≤ ZB := by rw [hZBdef]; positivity
  -- the target shapes
  set P := Real.sqrt Y * Real.sqrt (1 + |β| * Y) * L ^ 2 with hP
  set Q := Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * L ^ 2 with hQ
  have hL2 : 1 ≤ L ^ 2 := by nlinarith
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.2 (by linarith)
  have hsB : 1 ≤ Real.sqrt (1 + |β| * Y) := Real.one_le_sqrt.2 (by nlinarith)
  have hP1 : L ^ 2 ≤ P := by
    rw [hP]
    have : 1 ≤ Real.sqrt Y * Real.sqrt (1 + |β| * Y) := by nlinarith
    nlinarith
  have hb : 0 ≤ |β| * Y := by positivity
  have hx0 : 0 ≤ Y ^ (1 / 10 : ℝ) * L ^ 2 := by positivity
  have hx1 : 1 ≤ Y ^ (1 / 10 : ℝ) * L ^ 2 := one_le_mul_of_one_le_of_one_le hY10 hL2
  have hQe : Q = Y ^ (1 / 10 : ℝ) * L ^ 2 + |β| * Y * (Y ^ (1 / 10 : ℝ) * L ^ 2) := by
    rw [hQ]; ring
  have hQ1 : Y ^ (1 / 10 : ℝ) * L ^ 2 ≤ Q := by
    rw [hQe]; nlinarith [mul_nonneg hb hx0]
  have hQ2 : |β| * Y * (Y ^ (1 / 10 : ℝ) * L ^ 2) ≤ Q := by
    rw [hQe]; linarith
  have hQ3 : 1 ≤ Q := by linarith
  have hQ4 : |β| * Y ≤ Q := by
    have := mul_le_mul_of_nonneg_left hx1 hb
    linarith
  have hG : Real.sqrt (1 + 4 * Real.pi * |β| * Y) ≤ 4 * Real.sqrt (1 + |β| * Y) := by
    have h16 : 1 + 4 * Real.pi * |β| * Y ≤ 16 * (1 + |β| * Y) := by
      have := mul_le_mul_of_nonneg_right hpi4.le hb
      have e : 4 * Real.pi * |β| * Y = 4 * (Real.pi * (|β| * Y)) := by ring
      rw [e]; nlinarith
    calc Real.sqrt (1 + 4 * Real.pi * |β| * Y) ≤ Real.sqrt (16 * (1 + |β| * Y)) :=
          Real.sqrt_le_sqrt h16
      _ = 4 * Real.sqrt (1 + |β| * Y) := by
          rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
  -- term by term
  have t1 : E + 1 ≤ CE' * Q + Q := by
    rw [hEdef]
    have := mul_le_mul_of_nonneg_left hQ1 hCE0
    linarith
  have hpi35 : Real.pi < 3.15 := Real.pi_lt_d2
  have t2 : 2 * Real.pi * |β| * 14 * 2 ≤ 90 * Q := by
    have h1 : |β| * 2 ≤ |β| * Y := mul_le_mul_of_nonneg_left hY2 (abs_nonneg β)
    have h2 : 2 * |β| ≤ Q := by linarith
    have h3 : 0 ≤ 2 * |β| := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpi35.le h3]
  have t3 : 2 * Real.pi * |β| * (E + 1) * Y ≤ 7 * CE' * Q + 7 * Q := by
    have e : 2 * Real.pi * |β| * (E + 1) * Y =
        2 * Real.pi * (CE' * (|β| * Y * (Y ^ (1 / 10 : ℝ) * L ^ 2)) + |β| * Y) := by
      rw [hEdef]; ring
    rw [e]
    have h1 := mul_le_mul_of_nonneg_left hQ2 hCE0
    have h2 : CE' * (|β| * Y * (Y ^ (1 / 10 : ℝ) * L ^ 2)) + |β| * Y ≤ CE' * Q + Q := by linarith
    have h3 : 0 ≤ CE' * (|β| * Y * (Y ^ (1 / 10 : ℝ) * L ^ 2)) + |β| * Y := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hpi35.le h3]
  have t4 : 6 * ZB ≤ 240 * A * P := by nlinarith
  have t5 : C₀ * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) * ZB ≤ 160 * C₀ * A * P := by
    have hs0 : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
    calc C₀ * Real.sqrt Y * Real.sqrt (1 + 4 * Real.pi * |β| * Y) * ZB
        ≤ C₀ * Real.sqrt Y * (4 * Real.sqrt (1 + |β| * Y)) * (40 * A * L ^ 2) := by gcongr
      _ = 160 * C₀ * A * P := by rw [hP]; ring
  rw [key]
  have hnorm : ‖phase β Y * Wfun T Y - (∫ t in (0 : ℝ)..2, deriv (phase β) t * Acum t) -
      (∫ t in (2 : ℝ)..Y, deriv (phase β) t * Wfun T t) - zsum T 2 * phase β 2 - S‖ ≤
      ‖phase β Y * Wfun T Y‖ + ‖∫ t in (0 : ℝ)..2, deriv (phase β) t * Acum t‖ +
        ‖∫ t in (2 : ℝ)..Y, deriv (phase β) t * Wfun T t‖ + ‖zsum T 2 * phase β 2‖ + ‖S‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact norm_sub_le _ _
  refine hnorm.trans ?_
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hfin : (CE' * Q + Q) + 90 * Q + (7 * CE' * Q + 7 * Q) + 240 * A * P + 160 * C₀ * A * P ≤
      (8 * CE' + 100 + 240 * A + 160 * C₀ * A) * (P + Q) := by
    have : 0 ≤ (240 * A + 160 * C₀ * A) * Q := by positivity
    have : 0 ≤ (8 * CE' + 100) * P := by positivity
    nlinarith
  linarith

set_option maxHeartbeats 4000000 in
/-- **`PrincipalTwistBound` under RH.** -/
theorem _root_.DyadicGRH.principalTwistBound_of_RH (hRH : RiemannHypothesis) : PrincipalTwistBound := by
  obtain ⟨C, Y₀, hC, hY₀, hbd⟩ := prefix_sub_V hRH
  refine ⟨C + 12 + 14 * Y₀, by positivity, fun q hq Y hY β => ?_⟩
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hY0 : 0 < Y := by linarith
  set ℓ := Real.log ((q : ℝ) * Y) with hℓ
  have hℓL : Real.log Y ≤ ℓ := by
    rw [hℓ, Real.log_mul hq0.ne' hY0.ne']
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast hq)]
  have hL0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hℓ2 : Real.log 2 ≤ ℓ := by
    rw [hℓ]; apply Real.log_le_log (by norm_num)
    nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast hq]
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hsY : 1 ≤ Real.sqrt Y := Real.one_le_sqrt.2 (by linarith)
  have hsB : 1 ≤ Real.sqrt (1 + |β| * Y) := Real.one_le_sqrt.2 (by nlinarith [abs_nonneg β])
  have hY10 : 1 ≤ Y ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hB1 : 1 ≤ 1 + |β| * Y := by nlinarith [abs_nonneg β]
  have hℓsq : Real.log Y ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hL0 hℓL 2
  set env := twistEnvelope q Y β with henv
  have henv' : env = Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 +
      Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 := rfl
  have hℓ0 : 0 ≤ ℓ ^ 2 := sq_nonneg _
  have hT1 : Real.sqrt Y * ℓ ^ 2 ≤ Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 := by
    have : 0 ≤ Real.sqrt Y * ℓ ^ 2 := by positivity
    nlinarith
  have hT2 : ℓ ^ 2 ≤ Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 := by
    have : 1 ≤ Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) := by nlinarith
    nlinarith
  have hT3 : ℓ ^ 2 ≤ Real.sqrt Y * ℓ ^ 2 := by nlinarith
  have henv_half : 1 / 2 ≤ env := by
    rw [henv']
    have : (1 / 2 : ℝ) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
    nlinarith
  have hnu := (twisted_one_sub q Y β)
  have hnu2 := nonunitLambda_le_env q hq Y hY
  have htri : ‖twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β‖ ≤
      nonunitLambda q Y + ‖signedPrefixLambda Y β - signedPrefixV Y β‖ := by
    have e : twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β =
        (twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixLambda Y β) +
          (signedPrefixLambda Y β - signedPrefixV Y β) := by ring
    rw [e]
    exact (norm_add_le _ _).trans (add_le_add hnu le_rfl)
  have h12 : nonunitLambda q Y ≤ 12 * env := by
    rw [henv']
    have : 0 ≤ Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 := by positivity
    nlinarith
  have henv0 : 0 ≤ env := by linarith
  by_cases hbig : Y₀ ≤ Y
  · have h := hbd Y hbig β
    have hPQ : Real.sqrt Y * Real.sqrt (1 + |β| * Y) * Real.log Y ^ 2 +
        Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * Real.log Y ^ 2 ≤ env := by
      rw [henv']
      have h1 : 0 ≤ Real.sqrt Y * Real.sqrt (1 + |β| * Y) := by positivity
      have h2 : 0 ≤ Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) := by positivity
      nlinarith
    have : C * (Real.sqrt Y * Real.sqrt (1 + |β| * Y) * Real.log Y ^ 2 +
        Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * Real.log Y ^ 2) ≤ C * env :=
      mul_le_mul_of_nonneg_left hPQ hC.le
    have : 0 ≤ 14 * Y₀ * env := by positivity
    nlinarith
  · push_neg at hbig
    have h := prefix_sub_V_trivial Y β hY0.le
    have : 7 * Y ≤ 14 * Y₀ * env := by nlinarith
    have : 0 ≤ C * env := by positivity
    nlinarith

end

end DyadicGRH.TwistP
