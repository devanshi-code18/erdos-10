import E6.SignedPrimeWindow
import E6.GRH
import E6.Totient

/-!
# The minor-arc supremum from the prime-window estimate

`minorSup_of_primeAdditive`: `PrimeAdditiveEstimate w → MinorSupInput w`. On a minor arc, Dirichlet's
theorem at level `√X` gives `α = a/q + β` with `q ≤ √X`, `|β| ≤ 1/(q√X)`, and either `q > P` or
`|β| > P/(qX)`, `P = X^{1/3}/log⁴X`. The model term is `≤ φ(q)⁻¹ min(2X+1, 1/(2|β|))` with
`φ(q) ≥ c q^{3/4}`; both cases give `≪ X^{3/4} log³X`, and the error term is `≪ X^{3/4} log²X`.

Also exported: the geometric bound `norm_V_le_inv : ‖V w X β‖ ≤ 1/(2|β|)` for `0 < |β| ≤ 1/2`.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter
open scoped Classical Topology

noncomputable section

lemma phase_add' (a b : ℝ) : phase (a + b) = phase a * phase b := by
  unfold phase; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma phase_zero' : phase 0 = 1 := by unfold phase; simp

lemma phase_nat_mul (k : ℕ) (β : ℝ) : phase ((k : ℝ) * β) = phase β ^ k := by
  induction k with
  | zero => simp [phase_zero']
  | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, phase_add', ih, pow_succ]

lemma norm_phase_sub_one_ge {β : ℝ} (hβ : |β| ≤ 1 / 2) : 4 * |β| ≤ ‖phase β - 1‖ := by
  have e : phase β = Complex.exp (Complex.I * ((2 * Real.pi * β : ℝ) : ℂ)) := by
    unfold phase; congr 1; push_cast; ring
  rw [e, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_two, show 2 * Real.pi * β / 2 = Real.pi * β by ring]
  have hpi := Real.pi_pos
  have key : 2 * |β| ≤ Real.sin (Real.pi * |β|) := by
    have := Real.mul_le_sin (x := Real.pi * |β|) (by positivity) (by nlinarith [abs_nonneg β])
    rwa [show 2 / Real.pi * (Real.pi * |β|) = 2 * |β| by field_simp] at this
  have habs : Real.sin (Real.pi * |β|) ≤ |Real.sin (Real.pi * β)| := by
    rcases abs_cases β with ⟨h1, _⟩ | ⟨h1, _⟩
    · rw [h1]; exact le_abs_self _
    · rw [h1, mul_neg, Real.sin_neg]; exact neg_le_abs _
  linarith

/-- **Geometric sums.** -/
lemma norm_sum_Ioc_phase_le (M N : ℕ) {β : ℝ} (hβ0 : 0 < |β|) (hβ : |β| ≤ 1 / 2) :
    ‖∑ n ∈ Ioc M N, phase ((n : ℝ) * β)‖ ≤ 1 / (2 * |β|) := by
  set z := phase β with hz
  have hz1 : 4 * |β| ≤ ‖z - 1‖ := norm_phase_sub_one_ge hβ
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hz1; linarith
  have hznorm : ‖z‖ = 1 := norm_phase' β
  have hI : Ioc M N = Ico M.succ N.succ := by ext n; simp only [mem_Ioc, mem_Ico]; omega
  rw [hI, Finset.sum_Ico_eq_sum_range]
  have e : ∀ k : ℕ, phase (((M.succ + k : ℕ) : ℝ) * β) = phase (((M.succ : ℕ) : ℝ) * β) * z ^ k := by
    intro k; rw [Nat.cast_add, add_mul, phase_add', phase_nat_mul k β]
  simp only [e, ← Finset.mul_sum, geom_sum_eq hzne]
  rw [norm_mul, norm_phase', one_mul, norm_div]
  have hzk : ‖z ^ (N.succ - M.succ) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, hznorm, one_pow, norm_one]; norm_num
  have hpos : 0 < ‖z - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-- **`V` is a geometric sum.** -/
theorem norm_V_le_inv (w : Layout) (X : ℝ) {β : ℝ} (hβ0 : 0 < |β|) (hβ : |β| ≤ 1 / 2) :
    ‖V w X β‖ ≤ 1 / (2 * |β|) := by
  cases w
  · exact norm_sum_Ioc_phase_le _ _ hβ0 hβ
  · unfold V modelRange
    rw [Icc_one_eq_Ioc_zero]
    exact norm_sum_Ioc_phase_le _ _ hβ0 hβ

/-- the trivial bound -/
theorem norm_V_le_card (w : Layout) {X : ℝ} (hX : 0 ≤ X) (β : ℝ) : ‖V w X β‖ ≤ 2 * X + 1 := by
  have hc : ‖V w X β‖ ≤ (modelRange w X).card := by
    unfold V
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [norm_phase']
  refine hc.trans ?_
  cases w
  · simp only [modelRange, Nat.card_Ioc]
    have h1 : ((⌊2 * X⌋₊ - ⌊X - 10 * ((2 ^ bitLength X : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) := by
      exact_mod_cast Nat.sub_le _ _
    have h2 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    linarith
  · simp only [modelRange, Nat.card_Icc]
    have h2 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
    have : ((⌊X⌋₊ + 1 - 1 : ℕ) : ℝ) = ⌊X⌋₊ := by simp
    rw [this]; linarith

lemma norm_arcCoeff_le (q : ℕ) : ‖arcCoeff q‖ ≤ 1 / (Nat.totient q : ℝ) := by
  unfold arcCoeff
  rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ Nat.totient q)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have := ArithmeticFunction.abs_moebius_le_one (n := q)
  exact_mod_cast this

/-- a Dirichlet approximation with small `q` and small `β` lies on a major arc -/
lemma mem_major_of {X α : ℝ} (hX : 1 < X) (hα : α ∈ unitInterval) {q0 : ℕ} {a0 : ℤ}
    (hq0 : 1 ≤ q0) (hqP : q0 ≤ ⌊cutoff X⌋₊) (hgcd : Int.gcd a0 q0 = 1)
    (hd : |α - a0 / q0| ≤ 1 / (q0 * Real.sqrt X)) (hb : |α - a0 / q0| ≤ cutoff X / (q0 * X)) :
    α ∈ major X := by
  have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have hsX : 1 < Real.sqrt X := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hX
  obtain ⟨hα0, hα1⟩ := hα
  have hd' := abs_le.1 hd
  have hsmall : 1 / (q0 * Real.sqrt X) * q0 < 1 := by
    rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; nlinarith
  have hpos : 0 < 1 / (q0 * Real.sqrt X) * q0 := by positivity
  have ha0 : 0 ≤ a0 := by
    by_contra h; push_neg at h
    have h0 : (a0 : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    have h1 : -(1 / (q0 * Real.sqrt X)) ≤ (a0 : ℝ) / q0 := by linarith [hd'.2]
    have h2 : -(1 / (q0 * Real.sqrt X)) * q0 ≤ (a0 : ℝ) := by rwa [le_div_iff₀ hq0r] at h1
    linarith
  have ha1 : a0 ≤ q0 := by
    by_contra h; push_neg at h
    have h0 : (q0 : ℝ) + 1 ≤ a0 := by exact_mod_cast h
    have h1 : (a0 : ℝ) / q0 ≤ 1 + 1 / (q0 * Real.sqrt X) := by linarith [hd'.1]
    have h2 : (a0 : ℝ) ≤ (1 + 1 / (q0 * Real.sqrt X)) * q0 := by rwa [div_le_iff₀ hq0r] at h1
    have h3 : (1 + 1 / (q0 * Real.sqrt X)) * q0 = q0 + 1 / (q0 * Real.sqrt X) * q0 := by ring
    linarith
  have hab : a0 = ((a0.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg ha0).symm
  have hb' : (((a0.toNat : ℕ) : ℝ)) = (a0 : ℝ) := by
    conv_rhs => rw [hab]
    push_cast; rfl
  have hbq : a0.toNat ≤ q0 := by omega
  have hcop : Nat.Coprime a0.toNat q0 := by
    rw [hab, Int.gcd_natCast_natCast] at hgcd; exact hgcd
  refine ⟨⟨hα0, hα1⟩, ?_⟩
  simp only [Set.mem_iUnion]
  refine ⟨q0, mem_Icc.2 ⟨hq0, hqP⟩, a0.toNat, ?_, ?_⟩
  · simp only [mem_filter, mem_range]; exact ⟨by omega, hcop⟩
  · unfold arc; rw [hb']
    have := abs_le.1 hb
    constructor <;> linarith

set_option maxHeartbeats 1600000 in
/-- The logarithmic minor-arc bound, before replacing logarithms by a power loss. -/
theorem sharpMinorSup_of_primeAdditive (w : Layout) (h : PrimeAdditiveEstimate w) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ X : ℝ in atTop, ∀ α ∈ minor X,
      ‖S w X α‖ ≤ K * X ^ (3 / 4 : ℝ) * Real.log X ^ 4 := by
  obtain ⟨C, hC, hev⟩ := h
  obtain ⟨c, hc, htot⟩ := Erdos10.Totient.totient_ge (1 / 4) (by norm_num)
  set K : ℝ := C * Real.sqrt 2 + (3 / c + 1 / (2 * c)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨K, hK0, ?_⟩
  filter_upwards [hev, eventually_ge_atTop (16 : ℝ)] with X hX hX16 α hα
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hX0]; have := Real.exp_one_lt_d9; linarith
  have hL0 : 0 < L := by linarith
  set u := X ^ (1 / 12 : ℝ) with hu
  have hu0 : 0 < u := Real.rpow_pos_of_pos hX0 _
  have hXu : X = u ^ 12 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hsX : Real.sqrt X = u ^ 6 := by
    rw [hXu, show u ^ 12 = (u ^ 6) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hP : cutoff X = u ^ 4 / L ^ 4 := by
    unfold cutoff; rw [← hL]; congr 1
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hu6 : 4 ≤ u ^ 6 := by
    rw [← hsX, Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 4)] <;> linarith
  -- Dirichlet
  obtain ⟨q0, a0, hq0, hq0X, hgcd, hda⟩ := Erdos10.GRH.dirichlet_sqrt α X (by linarith)
  set β := α - a0 / q0 with hβdef
  have hq0r : (1 : ℝ) ≤ q0 := by exact_mod_cast hq0
  have hαe : α = (a0 : ℝ) / q0 + β := by rw [hβdef]; ring
  have hS := hX q0 hq0 hq0X a0 hgcd β hda
  rw [← hαe] at hS
  -- the error term
  have hT1 : C * Real.sqrt ((q0 : ℝ) * X) * Real.sqrt (1 + |β| * X) * L ^ 2 ≤
      C * Real.sqrt 2 * u ^ 9 * L ^ 2 := by
    have h1 : (q0 : ℝ) ≤ u ^ 6 := by rw [← hsX]; exact hq0X
    have h2 : (q0 : ℝ) * |β| ≤ 1 / u ^ 6 := by
      have h := hda
      rw [hsX, le_div_iff₀ (by positivity)] at h
      rw [le_div_iff₀ (by positivity)]; nlinarith
    have hprod : ((q0 : ℝ) * X) * (1 + |β| * X) ≤ 2 * u ^ 18 := by
      rw [hXu]
      have e : (q0 : ℝ) * u ^ 12 * (1 + |β| * u ^ 12) = q0 * u ^ 12 + (q0 * |β|) * u ^ 24 := by ring
      rw [e]
      have h3 : (q0 : ℝ) * u ^ 12 ≤ u ^ 18 := by
        have := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ u ^ 12)
        linarith [show u ^ 6 * u ^ 12 = u ^ 18 by ring]
      have h4 : ((q0 : ℝ) * |β|) * u ^ 24 ≤ u ^ 18 := by
        calc ((q0 : ℝ) * |β|) * u ^ 24 ≤ (1 / u ^ 6) * u ^ 24 :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = u ^ 18 := by field_simp
      linarith
    have hs : Real.sqrt ((q0 : ℝ) * X) * Real.sqrt (1 + |β| * X) ≤ Real.sqrt 2 * u ^ 9 := by
      rw [← Real.sqrt_mul (by positivity)]
      calc Real.sqrt (((q0 : ℝ) * X) * (1 + |β| * X)) ≤ Real.sqrt (2 * u ^ 18) := Real.sqrt_le_sqrt hprod
        _ = Real.sqrt 2 * u ^ 9 := by
          rw [Real.sqrt_mul (by norm_num), show u ^ 18 = (u ^ 9) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    have h5 := mul_le_mul_of_nonneg_left hs hC.le
    calc C * Real.sqrt ((q0 : ℝ) * X) * Real.sqrt (1 + |β| * X) * L ^ 2 =
          C * (Real.sqrt ((q0 : ℝ) * X) * Real.sqrt (1 + |β| * X)) * L ^ 2 := by ring
      _ ≤ C * (Real.sqrt 2 * u ^ 9) * L ^ 2 := mul_le_mul_of_nonneg_right h5 (sq_nonneg _)
      _ = C * Real.sqrt 2 * u ^ 9 * L ^ 2 := by ring
  -- the model term
  set r := (q0 : ℝ) ^ (1 / 4 : ℝ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by linarith) _
  have hq0r4 : (q0 : ℝ) = r ^ 4 := by
    rw [hr, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hphi : c * r ^ 3 ≤ Nat.totient q0 := by
    have := htot q0 hq0
    rwa [show (1 - 1 / 4 : ℝ) = (1 / 4) * ((3 : ℕ) : ℝ) by norm_num, Real.rpow_mul (by linarith),
      Real.rpow_natCast] at this
  have hA := norm_arcCoeff_le q0
  have hP0 : 0 < cutoff X := by rw [hP]; positivity
  have hT2 : ‖arcCoeff q0‖ * ‖V w X β‖ ≤ (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 3 := by
    by_cases hq : q0 ≤ ⌊cutoff X⌋₊
    · by_cases hb : |β| ≤ cutoff X / (q0 * X)
      · exact absurd (mem_major_of (by linarith) hα.1 hq0 hq hgcd hda hb) hα.2
      · push_neg at hb
        have hqP : (q0 : ℝ) ≤ u ^ 4 / L ^ 4 := by
          rw [← hP]; exact le_trans (by exact_mod_cast hq) (Nat.floor_le hP0.le)
        have hrP : r ≤ u / L := by
          have : r ^ 4 ≤ (u / L) ^ 4 := by rw [div_pow, ← hq0r4]; exact hqP
          exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) this
        have hβpos : 0 < |β| := lt_of_le_of_lt (by positivity) hb
        have hβhalf : |β| ≤ 1 / 2 := by
          have h1 : 1 / ((q0 : ℝ) * Real.sqrt X) ≤ 1 / u ^ 6 := by
            rw [hsX]; apply one_div_le_one_div_of_le (by positivity); nlinarith [pow_pos hu0 6]
          have h2 : (1 : ℝ) / u ^ 6 ≤ 1 / 2 := by
            apply one_div_le_one_div_of_le (by norm_num); linarith
          linarith
        have hV := norm_V_le_inv w X hβpos hβhalf
        have hb2 : cutoff X < |β| * (q0 * X) := by
          rwa [div_lt_iff₀ (by positivity)] at hb
        calc ‖arcCoeff q0‖ * ‖V w X β‖ ≤ 1 / (Nat.totient q0 : ℝ) * (1 / (2 * |β|)) :=
              mul_le_mul hA hV (norm_nonneg _) (by positivity)
          _ ≤ 1 / (c * r ^ 3) * ((q0 : ℝ) * X / (2 * cutoff X)) := by
              apply mul_le_mul (one_div_le_one_div_of_le (by positivity) hphi) _ (by positivity)
                (by positivity)
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
          _ = r * u ^ 8 * L ^ 4 / (2 * c) := by
              rw [hP, hq0r4, hXu]; field_simp <;> ring
          _ ≤ (u / L) * u ^ 8 * L ^ 4 / (2 * c) := by gcongr
          _ = 1 / (2 * c) * u ^ 9 * L ^ 3 := by field_simp <;> ring
          _ ≤ (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 3 := by
              have : 0 ≤ 3 / c * u ^ 9 * L ^ 3 := by positivity
              nlinarith
    · push_neg at hq
      have hqP : u ^ 4 / L ^ 4 < q0 := by
        rw [← hP]; exact lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hq)
      have hrP : u / L < r := by
        have : (u / L) ^ 4 < r ^ 4 := by rw [div_pow, ← hq0r4]; exact hqP
        exact lt_of_pow_lt_pow_left₀ 4 hr0.le this
      have hr3 : (u / L) ^ 3 ≤ r ^ 3 := pow_le_pow_left₀ (by positivity) hrP.le 3
      have hV := norm_V_le_card w hX0.le β
      have h3X : 2 * X + 1 ≤ 3 * u ^ 12 := by rw [← hXu]; linarith
      calc ‖arcCoeff q0‖ * ‖V w X β‖ ≤ 1 / (Nat.totient q0 : ℝ) * (2 * X + 1) :=
            mul_le_mul hA hV (norm_nonneg _) (by positivity)
        _ ≤ 1 / (c * (u / L) ^ 3) * (3 * u ^ 12) := by
            apply mul_le_mul _ h3X (by positivity) (by positivity)
            apply one_div_le_one_div_of_le (by positivity)
            exact (mul_le_mul_of_nonneg_left hr3 hc.le).trans hphi
        _ = 3 / c * u ^ 9 * L ^ 3 := by field_simp <;> ring
        _ ≤ (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 3 := by
            have : 0 ≤ 1 / (2 * c) * u ^ 9 * L ^ 3 := by positivity
            nlinarith
  -- `‖S‖ ≤ K u⁹ L⁴`
  have hSn : ‖S w X α‖ ≤ K * u ^ 9 * L ^ 4 := by
    have h1 := norm_add_le (S w X α - arcCoeff q0 * V w X β) (arcCoeff q0 * V w X β)
    rw [sub_add_cancel, norm_mul] at h1
    have hL24 : L ^ 2 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have hL34 : L ^ 3 ≤ L ^ 4 := pow_le_pow_right₀ hL1 (by norm_num)
    have g1 : C * Real.sqrt 2 * u ^ 9 * L ^ 2 ≤ C * Real.sqrt 2 * u ^ 9 * L ^ 4 :=
      mul_le_mul_of_nonneg_left hL24 (by positivity)
    have g2 : (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 3 ≤ (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 4 :=
      mul_le_mul_of_nonneg_left hL34 (by positivity)
    have e : K * u ^ 9 * L ^ 4 = C * Real.sqrt 2 * u ^ 9 * L ^ 4 + (3 / c + 1 / (2 * c)) * u ^ 9 * L ^ 4 := by
      rw [hK]; ring
    linarith
  have hu9 : u ^ 9 = X ^ (3 / 4 : ℝ) := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  simpa only [hu9,hL] using hSn

/-- The coarser, power-only envelope used by the two-term signed witness. -/
theorem minorSup_of_primeAdditive (w : Layout) (h : PrimeAdditiveEstimate w) : MinorSupInput w := by
  obtain ⟨K,hK,h⟩ := sharpMinorSup_of_primeAdditive w h
  refine ⟨K^2*80000^8,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℝ)] with X h hX α hα
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL0 : 0 ≤ L := by dsimp [L]; exact Real.log_nonneg (by linarith)
  have hLX : L ≤ 80000 * X ^ (1 / 80000 : ℝ) := by
    have := Real.log_le_rpow_div hX0.le (by norm_num : (0 : ℝ) < 1 / 80000)
    rw [← hL] at this
    linarith [show X ^ (1 / 80000 : ℝ) / (1 / 80000) = 80000 * X ^ (1 / 80000 : ℝ) by field_simp]
  have hL8 : L ^ 8 ≤ 80000 ^ 8 * X ^ (1 / 10000 : ℝ) := by
    calc L ^ 8 ≤ (80000 * X ^ (1 / 80000 : ℝ)) ^ 8 := pow_le_pow_left₀ hL0 hLX 8
      _ = 80000 ^ 8 * X ^ (1 / 10000 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 80000 : ℝ)), ← Real.rpow_mul hX0.le]; norm_num
  have hx : (X ^ (3 / 4 : ℝ)) ^ 2 = X ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  calc ‖S w X α‖ ^ 2 ≤ (K * X ^ (3 / 4 : ℝ) * L ^ 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (h α hα) 2
    _ = K ^ 2 * X ^ (3 / 2 : ℝ) * L ^ 8 := by rw [← hx]; ring
    _ ≤ K ^ 2 * X ^ (3 / 2 : ℝ) * (80000 ^ 8 * X ^ (1 / 10000 : ℝ)) :=
        mul_le_mul_of_nonneg_left hL8 (by positivity)
    _ = K ^ 2 * 80000 ^ 8 * (X ^ (3 / 2 : ℝ) * X ^ (1 / 10000 : ℝ)) := by ring
    _ = K ^ 2 * 80000 ^ 8 * X ^ (15001 / 10000 : ℝ) := by
        rw [← Real.rpow_add hX0]; norm_num

end

end Erdos10.Explicit.Signed
