import E5.WeightedMomentBarrierUpperCore

/-! # Upper direction of the actual-prime weighted moment barrier

The entropy and scale calculations are the ones in E4's block proof of
Theorem 6.6. The fixed-integer deduction uses weighted prime mass and does
not use prime powers, a pointwise estimate, or unweighted prime existence.
-/

namespace Erdos10.WeightedBarrier
open Real Finset Filter MeasureTheory E4
open scoped Classical Topology
noncomputable section

lemma two_pow_eq_exp (m : ℕ) : (2 : ℝ) ^ m = exp (m * log 2) := by
  rw [← exp_log (pow_pos two_pos m), log_pow]

/-- `A + B log L < δ L` for all large `L` -/
lemma eventually_log_lt (δ A B : ℝ) (hδ : 0 < δ) : ∀ᶠ L : ℝ in atTop, A + B * log L < δ * L := by
  have hc : 0 < δ / (2 * (|B| + 1)) := by positivity
  have h1 := isLittleO_log_id_atTop.bound hc
  have h2 : ∀ᶠ L : ℝ in atTop, 2 * |A| + 1 ≤ δ * L := by
    have := (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop (2 * |A| + 1)
    simpa using this
  filter_upwards [h1, h2, eventually_ge_atTop 1] with L hL hL2 hL1
  simp only [Real.norm_eq_abs, id] at hL
  have hLpos : 0 ≤ L := by linarith
  rw [abs_of_nonneg hLpos] at hL
  have hB : B * log L ≤ |B| * |log L| := by
    rw [← abs_mul]; exact le_abs_self _
  have hB2 : |B| * |log L| ≤ |B| * (δ / (2 * (|B| + 1)) * L) :=
    mul_le_mul_of_nonneg_left hL (abs_nonneg _)
  have hB3 : |B| * (δ / (2 * (|B| + 1)) * L) ≤ δ * L / 2 := by
    rw [show |B| * (δ / (2 * (|B| + 1)) * L) = (|B| / (|B| + 1)) * (δ * L / 2) by
      field_simp]
    have : |B| / (|B| + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : 0 ≤ δ * L / 2 := by positivity
    nlinarith
  have hA : A ≤ |A| := le_abs_self A
  linarith

set_option maxHeartbeats 1000000 in
/-- the hypotheses of the block argument hold at `n`, given inequalities in `L = log₂ n` -/
theorem fixed_n_weighted {w : Weights} (hw : BoundedWeights w) (C X₀ : ℝ)
    (hC : ∀ X h : ℝ, X₀ ≤ X → 1 ≤ h → h ≤ X →
      (∫ x in Set.Icc X (2 * X), (mass w x (x + h) - h) ^ 2) ≤ C * X * h * log X ^ 2)
    (ϑ α : ℝ) (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < 1 / 2) (hα1 : 1 / 2 < α) (hα2 : α < 1)
    (n : ℕ) (hn : 2 ≤ n)
    (F1 : 2 ≤ ϑ * logb 2 n)
    (F2 : 8 ≤ (1 - ϑ) * logb 2 n)
    (F3 : X₀ ≤ (n : ℝ) / 2)
    (F4 : 8 * logb 2 n * log 2 ≤ exp ((log 2 - binEntropy α) * (ϑ * logb 2 n - 1)))
    (F6 : 8 * max C 1 * log 2 ^ 2 * 2 * exp (logb 2 n * log 2) * logb 2 n ^ 3 <
      exp (((1 - ϑ) * logb 2 n - 4) * binEntropy uStar + 2 * (ϑ * logb 2 n - 1) * log 2)) :
    ∃ p : ℕ, p.Prime ∧ (7 * n : ℝ) / 8 < p ∧ p ≤ n ∧ 0 < w p ∧
      wt (n - p) ≤ ⌈uStar * ((⌊(1 - ϑ) * logb 2 n⌋₊ - 3 : ℕ) : ℝ)⌉₊ +
        ⌊α * (⌊ϑ * logb 2 n⌋₊ : ℝ)⌋₊ := by
  set L := logb 2 n with hLdef
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog2 := log_pos one_lt_two
  have hnexp : (n : ℝ) = exp (L * log 2) := by
    rw [hLdef, Real.logb, div_mul_cancel₀ _ hlog2.ne', exp_log hn0]
  have hL1 : 1 ≤ L := by
    rw [hLdef, Real.le_logb_iff_rpow_le one_lt_two hn0]; simpa using hnR
  have hlogn : log n = L * log 2 := by rw [hnexp, log_exp]
  set l := ⌊ϑ * L⌋₊ with hl
  set L' := ⌊(1 - ϑ) * L⌋₊ - 3 with hL'
  set k0 := ⌈uStar * (L' : ℝ)⌉₊ with hk0
  set T := ⌊α * (l : ℝ)⌋₊ with hT
  -- floors
  have hl1 : ϑ * L - 1 ≤ l := by have := Nat.lt_floor_add_one (ϑ * L); linarith
  have hl2 : (l : ℝ) ≤ ϑ * L := Nat.floor_le (by positivity)
  have hlge1 : 1 ≤ l := by
    have : (1 : ℝ) ≤ l := by linarith
    exact_mod_cast this
  have hfl3 : 3 ≤ ⌊(1 - ϑ) * L⌋₊ := by
    have : (3 : ℝ) ≤ ⌊(1 - ϑ) * L⌋₊ := by
      have := Nat.lt_floor_add_one ((1 - ϑ) * L); linarith
    exact_mod_cast this
  have hL'R : (L' : ℝ) = ⌊(1 - ϑ) * L⌋₊ - 3 := by rw [hL', Nat.cast_sub hfl3]; norm_num
  have hL'1 : (1 - ϑ) * L - 4 ≤ L' := by
    have := Nat.lt_floor_add_one ((1 - ϑ) * L); rw [hL'R]; linarith
  have hL'2 : (L' : ℝ) ≤ (1 - ϑ) * L - 3 := by
    have := Nat.floor_le (show 0 ≤ (1 - ϑ) * L by linarith); rw [hL'R]; linarith
  have hL'4 : (4 : ℝ) ≤ L' := by linarith
  -- block fit
  have hfit : 2 ^ l * 2 ^ L' * 8 ≤ n := by
    have h1 : ((2 ^ l * 2 ^ L' * 8 : ℕ) : ℝ) = exp (((l : ℝ) + L' + 3) * log 2) := by
      push_cast
      rw [two_pow_eq_exp, two_pow_eq_exp, show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, two_pow_eq_exp,
        ← exp_add, ← exp_add]; push_cast; ring_nf
    have h2 : exp (((l : ℝ) + L' + 3) * log 2) ≤ n := by
      rw [hnexp]; apply exp_le_exp.2; apply mul_le_mul_of_nonneg_right _ hlog2.le; linarith
    rw [← h1] at h2
    exact_mod_cast h2
  have hyR : (2 : ℝ) ^ l = exp (l * log 2) := two_pow_eq_exp l
  have hy2 : (2 : ℝ) ≤ 2 ^ l := by
    have : (2 : ℝ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hlge1
    simpa using this
  have hyn : (2 : ℝ) ^ l ≤ n := by
    have h' : 2 ^ l ≤ n := by
      have h1 := Nat.one_le_two_pow (n := L')
      have : 2 ^ l ≤ 2 ^ l * 2 ^ L' * 8 := by
        calc 2 ^ l = 2 ^ l * 1 * 1 := by ring
          _ ≤ 2 ^ l * 2 ^ L' * 8 := by gcongr <;> omega
      omega
    exact_mod_cast h'
  have hsel' := hC ((n : ℝ) / 2) ((2 : ℝ) ^ l / 2) F3 (by linarith) (by linarith)
  have hsel : (∫ x in Set.Icc ((n:ℝ)/2) (2*((n:ℝ)/2)),
      (mass w x (x+(2:ℝ)^l/2)-(2:ℝ)^l/2)^2)≤C*((2:ℝ)^l/2)*((n:ℝ)/2)*(log ((n:ℝ)/2))^2 := by
    convert hsel' using 1 <;> ring
  -- the tail term (there is no prime-power term for the exact prime mass)
  set R := ((range (2 ^ l)).filter (fun r => T < wt r)).card with hR
  have hRle : (R : ℝ) ≤ exp (l * binEntropy α) := by
    rw [hR, card_wt_gt]
    push_cast
    refine le_trans ?_ (sum_choose_gt_le l α hα1.le hα2)
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_filter, mem_range] at hj ⊢
      refine ⟨hj.1, ?_⟩
      have := Nat.lt_floor_add_one (α * l)
      have h2 : (T : ℝ) + 1 ≤ j := by exact_mod_cast hj.2
      rw [hT] at h2; linarith
    · intro j _ _; positivity
  set γ := log 2 - binEntropy α with hγdef
  have hγ : 0 < γ := by
    have : binEntropy α < log 2 := binEntropy_lt_log_two.2 (by
      intro h; rw [h] at hα1; norm_num at hα1)
    linarith
  -- tail estimate
  have hT1 : (R : ℝ) * log n ≤ (2 : ℝ) ^ l / 8 := by
    have e : exp (l * binEntropy α) = exp (l * log 2) * exp (-(γ * l)) := by
      rw [← exp_add]; congr 1; rw [hγdef]; ring
    have h4 : 8 * L * log 2 ≤ exp (γ * l) :=
      F4.trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hl1 hγ.le))
    have h5 : exp (-(γ * l)) * exp (γ * l) = 1 := by rw [← exp_add]; simp
    rw [hlogn, hyR]
    have hL0 : 0 ≤ L * log 2 := by positivity
    calc (R : ℝ) * (L * log 2) ≤ exp (l * binEntropy α) * (L * log 2) :=
          mul_le_mul_of_nonneg_right hRle hL0
      _ = exp (l * log 2) * (exp (-(γ * l)) * (8 * L * log 2)) / 8 := by rw [e]; ring
      _ ≤ exp (l * log 2) * (exp (-(γ * l)) * exp (γ * l)) / 8 := by
          gcongr
      _ = exp (l * log 2) / 8 := by rw [h5]; ring
  -- the count
  have hk0L : (k0 : ℝ) ≤ uStar * L' + 1 := (Nat.ceil_lt_add_one (by
    have := uStar_pos; positivity)).le
  have hk0L' : uStar * L' ≤ k0 := Nat.le_ceil _
  have hs3 : 1 ≤ (1 / 2 - uStar) * L' := by
    rw [half_sub_uStar]
    have : (1 : ℝ) ≤ √3 := one_lt_sqrt3.le
    nlinarith
  have hk0le : k0 ≤ L' := by
    have : (k0 : ℝ) ≤ L' := by nlinarith [uStar_pos]
    exact_mod_cast this
  have hL'pos : (0 : ℝ) < L' := by linarith
  have hratio1 : uStar ≤ (k0 : ℝ) / L' := by rw [le_div_iff₀ hL'pos]; linarith
  have hratio2 : (k0 : ℝ) / L' ≤ 2⁻¹ := by
    rw [div_le_iff₀ hL'pos]; nlinarith
  have hHmono : binEntropy uStar ≤ binEntropy ((k0 : ℝ) / L') :=
    binEntropy_strictMonoOn.monotoneOn ⟨uStar_pos.le, by linarith [uStar_lt_half]⟩
      ⟨by positivity, hratio2⟩ hratio1
  have hchoose : exp (L' * binEntropy uStar) / (L' + 1) ≤ (L'.choose k0 : ℝ) := by
    refine le_trans ?_ (choose_ge L' k0 hk0le)
    gcongr
  have hhstar : 0 ≤ binEntropy uStar :=
    binEntropy_nonneg uStar_pos.le (by linarith [uStar_lt_half])
  have hcount : C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ 2 <
      (L'.choose k0 : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 := by
    set C' := max C 1
    have hC' : C ≤ C' := le_max_left _ _
    have hC'1 : 1 ≤ C' := le_max_right _ _
    have hlogX0 : 0 ≤ log ((n : ℝ) / 2) := log_nonneg (by linarith)
    have hlogX : log ((n : ℝ) / 2) ≤ L * log 2 := by
      rw [← hlogn]; exact log_le_log (by positivity) (by linarith)
    have hX0 : (0 : ℝ) ≤ (n : ℝ) / 2 * log ((n : ℝ) / 2) ^ 2 := by positivity
    have hh0 : (0 : ℝ) < (2 : ℝ) ^ l / 2 := by positivity
    -- left side
    have hLHS : C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ 2 ≤
        ((2 : ℝ) ^ l / 2) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2) := by
      have : C * ((n : ℝ) / 2 * log ((n : ℝ) / 2) ^ 2) ≤ C' * ((n : ℝ) / 2 * (L * log 2) ^ 2) := by
        apply le_trans (mul_le_mul_of_nonneg_right hC' hX0)
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact pow_le_pow_left₀ hlogX0 hlogX 2
      nlinarith
    -- right side
    have hRHS : ((2 : ℝ) ^ l / 2) * (exp (L' * binEntropy uStar) / (L' + 1) *
        (exp (2 * (l * log 2)) / 16)) ≤
        (L'.choose k0 : ℝ) * ((2 : ℝ) ^ l / 2) * ((2 : ℝ) ^ l / 2 / 2) ^ 2 := by
      have e : ((2 : ℝ) ^ l / 2 / 2) ^ 2 = exp (2 * (l * log 2)) / 16 := by
        rw [hyR, show 2 * (l * log 2) = l * log 2 + l * log 2 by ring, exp_add]; ring
      rw [e]
      have : exp (L' * binEntropy uStar) / (L' + 1) * (exp (2 * (l * log 2)) / 16) ≤
          (L'.choose k0 : ℝ) * (exp (2 * (l * log 2)) / 16) :=
        mul_le_mul_of_nonneg_right hchoose (by positivity)
      nlinarith
    -- the middle inequality from F6
    have hmid : C' * ((n : ℝ) / 2) * (L * log 2) ^ 2 <
        exp (L' * binEntropy uStar) / (L' + 1) * (exp (2 * (l * log 2)) / 16) := by
      have hL'1' : (L' : ℝ) + 1 ≤ 2 * L := by linarith
      have hE1 : exp (((1 - ϑ) * L - 4) * binEntropy uStar + 2 * (ϑ * L - 1) * log 2) ≤
          exp (L' * binEntropy uStar) * exp (2 * (l * log 2)) := by
        rw [← exp_add]; apply exp_le_exp.2
        have := mul_le_mul_of_nonneg_right hL'1 hhstar
        have := mul_le_mul_of_nonneg_right hl1 hlog2.le
        nlinarith
      have hpos : (0 : ℝ) < L' + 1 := by linarith
      have hA0 : (0 : ℝ) ≤ C' * ((n : ℝ) / 2) * (L * log 2) ^ 2 := by positivity
      have key : 16 * (L' + 1) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2) <
          exp (L' * binEntropy uStar) * exp (2 * (l * log 2)) := by
        calc 16 * (L' + 1) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2)
            ≤ 16 * (2 * L) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2) := by gcongr
          _ = 8 * C' * log 2 ^ 2 * 2 * exp (L * log 2) * L ^ 3 := by rw [hnexp]; ring
          _ < _ := F6
          _ ≤ _ := hE1
      rw [div_mul_div_comm, lt_div_iff₀ (by positivity)]
      have e : C' * ((n : ℝ) / 2) * (L * log 2) ^ 2 * ((L' + 1) * 16) =
          16 * (L' + 1) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2) := by ring
      rw [e]; exact key
    calc C * ((2 : ℝ) ^ l / 2) * ((n : ℝ) / 2) * log ((n : ℝ) / 2) ^ 2
        ≤ ((2 : ℝ) ^ l / 2) * (C' * ((n : ℝ) / 2) * (L * log 2) ^ 2) := hLHS
      _ < ((2 : ℝ) ^ l / 2) * (exp (L' * binEntropy uStar) / (L' + 1) *
          (exp (2 * (l * log 2)) / 16)) := mul_lt_mul_of_pos_left hmid hh0
      _ ≤ _ := hRHS
  exact weighted_block_core hw C n l L' k0 T (by omega) hlge1 hfit hsel hT1 hcount

lemma tendsto_logb_nat : Tendsto (fun n : ℕ => logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop

/-- `8 L log 2 = exp (log (8 log 2) + log L)` style: `exp` of `A + B log L` -/
lemma le_exp_of_log {u v : ℝ} (hu : 0 < u) (h : log u ≤ v) : u ≤ exp v := by
  rw [← exp_log hu]; exact exp_le_exp.2 h

lemma lt_exp_of_log {u v : ℝ} (hu : 0 < u) (h : log u < v) : u < exp v := by
  rw [← exp_log hu]; exact exp_lt_exp.2 h

set_option maxHeartbeats 1000000 in
/-- The block upper direction at every positive slack. Only the prime-only
mean square and the bound `0 ≤ w(p) ≤ 2` on actual primes are used. -/
theorem budget_eventually_of_selberg {w : Weights} (hw : BoundedWeights w)
    (hS : Selberg2Input w) (ε : ℝ) (hε : 0 < ε) : BudgetEventually w (cRH + ε) := by
  obtain ⟨C, _, hC⟩ := hS
  obtain ⟨X₀, hC⟩ := eventually_atTop.mp hC
  set δ : ℝ := min (ε / 4) (1 / 20) with hδdef
  have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have hδ1 : δ ≤ ε / 4 := min_le_left _ _
  have hδ2 : δ < 0.1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  set η : ℝ := min (ε / 4) (1 / 4) with hηdef
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hη1 : η ≤ ε / 4 := min_le_left _ _
  have hη2 : η ≤ 1 / 4 := min_le_right _ _
  set ϑ := thetaStar + δ with hϑdef
  set α := 1 / 2 + η with hαdef
  obtain ⟨hϑ0, hϑ1, -, -, hadm⟩ := admissible_at δ hδ0 hδ2
  rw [← hϑdef] at hϑ0 hϑ1 hadm
  have hlog2 := log_pos one_lt_two
  set hs := binEntropy uStar with hsdef
  have hhs0 : 0 ≤ hs := binEntropy_nonneg uStar_pos.le (by linarith [uStar_lt_half])
  -- the leading coefficient of the count is positive
  set D := (1 - ϑ) * hs + 2 * ϑ * log 2 - log 2 with hDdef
  have hD : 0 < D := by
    have : (1 - ϑ) * H2 uStar * log 2 = (1 - ϑ) * hs := by
      rw [H2, ← hsdef]; field_simp
    have h2 := mul_lt_mul_of_pos_right hadm hlog2
    rw [this] at h2
    rw [hDdef]; nlinarith
  set γ := log 2 - binEntropy α with hγdef
  have hγ : 0 < γ := by
    have : binEntropy α < log 2 := binEntropy_lt_log_two.2 (by
      intro h; rw [hαdef] at h; linarith [show (2 : ℝ)⁻¹ = 1 / 2 by norm_num])
    linarith
  set C' := max C 1 with hC'def
  have hC'1 : 1 ≤ C' := le_max_right _ _
  -- eventual inequalities in `L`
  have E1 : ∀ᶠ L : ℝ in atTop, 2 ≤ ϑ * L := by
    filter_upwards [eventually_log_lt ϑ 2 0 hϑ0] with L hL; linarith
  have E2 : ∀ᶠ L : ℝ in atTop, 8 ≤ (1 - ϑ) * L := by
    filter_upwards [eventually_log_lt (1 - ϑ) 8 0 (by linarith)] with L hL; linarith
  have E4 : ∀ᶠ L : ℝ in atTop, 8 * L * log 2 ≤ exp (γ * (ϑ * L - 1)) := by
    filter_upwards [eventually_log_lt (γ * ϑ) (log (8 * log 2) + γ) 1 (by positivity),
      eventually_ge_atTop 1] with L hL hL1
    apply le_exp_of_log (by positivity)
    have e : log (8 * L * log 2) = log (8 * log 2) + log L := by
      rw [show 8 * L * log 2 = (8 * log 2) * L by ring, log_mul (by positivity) (by positivity)]
    have e2 : γ * (ϑ * L - 1) = γ * ϑ * L - γ := by ring
    rw [e, e2]; linarith
  have E6 : ∀ᶠ L : ℝ in atTop, 8 * C' * log 2 ^ 2 * 2 * exp (L * log 2) * L ^ 3 <
      exp (((1 - ϑ) * L - 4) * hs + 2 * (ϑ * L - 1) * log 2) := by
    filter_upwards [eventually_log_lt D (log (16 * C' * log 2 ^ 2) + 4 * hs + 2 * log 2)
      (3 : ℝ) hD, eventually_ge_atTop 1] with L hL hL1
    apply lt_exp_of_log (by positivity)
    have e : log (8 * C' * log 2 ^ 2 * 2 * exp (L * log 2) * L ^ 3) =
        log (16 * C' * log 2 ^ 2) + (3 : ℝ) * log L + L * log 2 := by
      rw [show 8 * C' * log 2 ^ 2 * 2 * exp (L * log 2) * L ^ 3 =
        (16 * C' * log 2 ^ 2) * L ^ 3 * exp (L * log 2) by ring,
        log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
        log_exp, log_pow]; push_cast; ring
    have e2 : ((1 - ϑ) * L - 4) * hs + 2 * (ϑ * L - 1) * log 2 =
        D * L + L * log 2 - 4 * hs - 2 * log 2 := by rw [hDdef]; ring
    rw [e, e2]; linarith
  have E7 : ∀ᶠ L : ℝ in atTop, 1 ≤ ε / 2 * L := by
    filter_upwards [eventually_log_lt (ε / 2) 1 0 (by positivity)] with L hL; linarith
  have EL := tendsto_logb_nat.eventually
    (E1.and (E2.and (E4.and (E6.and E7))))
  have EX : ∀ᶠ n : ℕ in atTop, X₀ ≤ (n : ℝ) / 2 ∧ 2 ≤ n := by
    have h1 := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2 * X₀)
    filter_upwards [h1, eventually_ge_atTop 2] with n hn hn2
    exact ⟨by linarith, hn2⟩
  filter_upwards [EL, EX] with n hEl hEx
  obtain ⟨F1, F2, F4, F6, F7⟩ := hEl
  obtain ⟨F3, hn2⟩ := hEx
  obtain ⟨p, hp, hp1, hp2, hpos, hp3⟩ := fixed_n_weighted hw C X₀ (fun X h hx => hC X hx h) ϑ α hϑ0 hϑ1 (by linarith) (by linarith)
    n hn2 F1 F2 F3 F4 F6
  refine ⟨p, hp, hp2, hpos, ?_⟩
  set L := logb 2 (n : ℝ) with hL
  have hL0 : 0 ≤ L := by nlinarith
  -- the bound
  have b1 : ((⌈uStar * ((⌊(1 - ϑ) * L⌋₊ - 3 : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) ≤ uStar * ((1 - ϑ) * L) + 1 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ uStar * ((⌊(1 - ϑ) * L⌋₊ - 3 : ℕ) : ℝ) by
      have := uStar_pos; positivity)
    have h2 : ((⌊(1 - ϑ) * L⌋₊ - 3 : ℕ) : ℝ) ≤ (1 - ϑ) * L := by
      have : ((⌊(1 - ϑ) * L⌋₊ - 3 : ℕ) : ℝ) ≤ (⌊(1 - ϑ) * L⌋₊ : ℝ) := by
        exact_mod_cast Nat.sub_le _ _
      exact this.trans (Nat.floor_le (by linarith))
    have := mul_le_mul_of_nonneg_left h2 uStar_pos.le
    linarith
  have b2 : ((⌊α * (⌊ϑ * L⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) ≤ α * (ϑ * L) := by
    have h1 := Nat.floor_le (show 0 ≤ α * (⌊ϑ * L⌋₊ : ℝ) by positivity)
    have h2 : (⌊ϑ * L⌋₊ : ℝ) ≤ ϑ * L := Nat.floor_le (by positivity)
    have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ α by positivity)
    linarith
  have hcost := cost_at δ
  rw [← hϑdef] at hcost
  have hwt : (wt (n - p) : ℝ) ≤ ((⌈uStar * ((⌊(1 - ϑ) * L⌋₊ - 3 : ℕ) : ℝ)⌉₊ : ℕ) : ℝ) +
      ((⌊α * (⌊ϑ * L⌋₊ : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hp3
  have hus : 0 < 1 / 2 - uStar := by linarith [uStar_lt_half]
  have hus1 : 1 / 2 - uStar ≤ 1 := by linarith [uStar_pos]
  have m1 : δ * (1 / 2 - uStar) ≤ ε / 4 := by nlinarith
  have m2 : η * ϑ ≤ ε / 4 := by nlinarith
  have hsum : δ * (1 / 2 - uStar) + η * ϑ ≤ ε / 2 := by linarith
  calc (wt (n - p) : ℝ)
      ≤ uStar * ((1 - ϑ) * L) + 1 + α * (ϑ * L) := by linarith
    _ = cRH * L + (δ * (1 / 2 - uStar) + η * ϑ) * L + 1 := by
        rw [hαdef]; linear_combination L * hcost
    _ ≤ cRH * L + ε / 2 * L + 1 := by gcongr
    _ ≤ cRH * L + ε / 2 * L + ε / 2 * L := by linarith
    _ = (cRH + ε) * L := by ring

end
end Erdos10.WeightedBarrier
