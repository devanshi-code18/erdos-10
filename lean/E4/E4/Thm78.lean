import E4.AlmostPrime

/-!
# Theorem 7.8(ii) from Hypothesis 7.7 and the four estimates

`thm78ii_of_inputs`: Theorem 7.8(i) (for `z = c log Y`, `0 < c < 1/2`), the second-moment,
cross-term, truncation and prime-diagonal estimates for every `h`, imply Theorem 7.8(ii):
under Hypothesis 7.7 for `h ≥ h₀`, `E_{h+1}(X) ≪ X/(log X)^{b'}` for `0 < b' < min(b, 1/2)`.
-/

namespace E4

open Real Finset

noncomputable section

open Classical

lemma wt_add_le : ∀ a b : ℕ, wt (a + b) ≤ wt a + wt b := by
  intro a b
  induction' hn : a + b using Nat.strong_induction_on with n ih generalizing a b
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha hb; rw [← hn]; simp [wt_zero]
  rw [← hn, wt_def (a + b), wt_def a, wt_def b]
  by_cases hab : a % 2 = 1 ∧ b % 2 = 1
  · have e1 : (a + b) % 2 = 0 := by omega
    have e2 : (a + b) / 2 = (a / 2 + b / 2) + 1 := by omega
    rw [e1, e2]
    have h1 := ih ((a / 2 + b / 2) + 1) (by omega) (a / 2 + b / 2) 1 rfl
    have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    have h3 : wt 1 = 1 := by rw [wt_def]; norm_num [wt_zero]
    omega
  · have e1 : (a + b) % 2 = a % 2 + b % 2 := by omega
    have e2 : (a + b) / 2 = a / 2 + b / 2 := by omega
    rw [e1, e2]
    have h2 := ih (a / 2 + b / 2) (by omega) (a / 2) (b / 2) rfl
    omega

lemma wt_two_pow (k : ℕ) : wt (2 ^ k) = 1 := by
  have := wt_two_pow_mul_add k 1 0 (by positivity)
  simp only [mul_one, add_zero] at this
  rw [this]
  have h3 : wt 1 = 1 := by rw [wt_def]; norm_num [wt_zero]
  simp [h3, wt_zero]

lemma wt_sum_two_pow {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    wt (∑ i ∈ s, 2 ^ f i) ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp [wt_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have := wt_add_le (2 ^ f a) (∑ i ∈ s, 2 ^ f i)
    rw [wt_two_pow] at this
    omega

lemma wt_shift_le {h L : ℕ} (e : Fin h → Fin L) : wt (shift e) ≤ h := by
  unfold shift
  have := wt_sum_two_pow Finset.univ (fun i => (e i : ℕ) + 1)
  simpa using this

lemma p1_nonneg (t : ℕ) : 0 ≤ p1 t := by
  unfold p1; split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

/-- an exception at budget `h` has `R(n) = 0` -/
lemma Rn_eq_zero_of_budget (Y : ℝ) (h n : ℕ) (hn : 2 ≤ n) (hb : h < budget n) : Rn Y h n = 0 := by
  unfold Rn lamAvg
  apply mul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro e _
  unfold p1
  split_ifs with hp
  · exfalso
    have hle : shift e ≤ n := by
      by_contra hc; push Not at hc
      have : n - shift e = 0 := by omega
      rw [this] at hp; exact Nat.not_prime_zero hp
    have := budget_le_of n (n - shift e) hp (Nat.sub_le _ _)
    rw [show n - (n - shift e) = shift e by omega] at this
    have := wt_shift_le e
    omega
  · rfl

lemma budget_le_pred (n : ℕ) (hn : 3 ≤ n) : budget n ≤ budget (n - 1) + 1 := by
  obtain ⟨p, hp, hpn, he⟩ := exists_of_budget (n - 1) (by omega)
  have h1 := budget_le_of n p hp (by omega)
  have h2 : n - p = (n - 1 - p) + 1 := by omega
  rw [h2] at h1
  have h3 := wt_add_le (n - 1 - p) 1
  have h4 : wt 1 = 1 := by rw [wt_def]; norm_num [wt_zero]
  omega

lemma Wz_le (z : ℝ) (hz : 0 ≤ z) : (Wz z : ℝ) ≤ 4 ^ z := by
  have h1 : Wz z ≤ primorial ⌊z⌋₊ := by
    unfold Wz primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      simp only [mem_filter, mem_Icc, mem_range] at hp ⊢
      exact ⟨by omega, hp.2⟩
    · intro p hp _
      simp only [mem_filter] at hp
      exact hp.2.one_lt.le
  have h2 := primorial_le_four_pow ⌊z⌋₊
  have h3 : ((4 : ℕ) : ℝ) ^ ⌊z⌋₊ ≤ (4 : ℝ) ^ z := by
    rw [← Real.rpow_natCast]; push_cast
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hz)
  calc (Wz z : ℝ) ≤ (primorial ⌊z⌋₊ : ℝ) := by exact_mod_cast h1
    _ ≤ ((4 ^ ⌊z⌋₊ : ℕ) : ℝ) := by exact_mod_cast h2
    _ ≤ _ := by push_cast at h3 ⊢; exact h3

lemma Lh_pow_ge (Y : ℝ) (h : ℕ) (hh : 2 ≤ h) (hY : 1 ≤ Y) (hl4 : 4 ≤ Real.log Y)
    (hlh : 2 * Real.log (4 * h) ≤ Real.log Y) :
    Real.log Y ^ 2 / 16 ≤ (Lh Y h : ℝ) ^ h := by
  have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl2p : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h4h : (0 : ℝ) < 4 * h := by positivity
  have hlog : logb 2 (Y / (4 * h)) ≥ Real.log Y / 2 := by
    rw [Real.logb, Real.log_div (by linarith) h4h.ne', ge_iff_le, le_div_iff₀ hl2p]
    have : 0 ≤ Real.log (4 * h) := Real.log_nonneg (by
      have : (2 : ℝ) ≤ h := by exact_mod_cast hh
      linarith)
    nlinarith
  have hL : Real.log Y / 4 ≤ (Lh Y h : ℝ) := by
    unfold Lh
    have := Nat.lt_floor_add_one (logb 2 (Y / (4 * h)))
    linarith
  have hL1 : 1 ≤ Real.log Y / 4 := by linarith
  calc Real.log Y ^ 2 / 16 = (Real.log Y / 4) ^ 2 := by ring
    _ ≤ (Real.log Y / 4) ^ h := pow_le_pow_right₀ hL1 hh
    _ ≤ (Lh Y h : ℝ) ^ h := pow_le_pow_left₀ (by linarith) hL h

lemma W_term_le (Y c : ℝ) (hY : 1 ≤ Y) (hc0 : 0 < c) (hc : c < 1 / 2) (hz : 1 ≤ c * Real.log Y) :
    (Wz (c * Real.log Y) : ℝ) * Real.log (c * Real.log Y) ^ 2 ≤ 1000 * Y / Real.log Y := by
  have hY0 : 0 < Y := by linarith
  set ℓ := Real.log Y with hℓ
  have hℓ1 : 1 ≤ ℓ := by nlinarith
  have hW := Wz_le (c * ℓ) (by linarith)
  have h4 : (4 : ℝ) ^ (c * ℓ) = Y ^ (c * Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hY0, hℓ]; ring_nf
  have hl4 : Real.log 4 < 1.3863 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_lt_d9; linarith
  have hY7 : Y ^ (c * Real.log 4) ≤ Y ^ (0.7 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hY (by
      have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      nlinarith)
  have hlz : 0 ≤ Real.log (c * ℓ) := Real.log_nonneg hz
  have hlz2 : Real.log (c * ℓ) ≤ ℓ := by
    have := Real.log_le_sub_one_of_pos (show 0 < c * ℓ by linarith)
    nlinarith
  have hsq : Real.log (c * ℓ) ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hlz hlz2 2
  have hℓY : ℓ ≤ 10 * Y ^ (0.1 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 0.1 by norm_num)
    rw [← hℓ] at this
    calc ℓ ≤ Y ^ (0.1 : ℝ) / 0.1 := this
      _ = 10 * Y ^ (0.1 : ℝ) := by norm_num; ring
  have hY1 : 0 ≤ Y ^ (0.1 : ℝ) := by positivity
  have hcube : ℓ ^ 3 ≤ 1000 * Y ^ (0.3 : ℝ) := by
    have e : (Y ^ (0.1 : ℝ)) ^ 3 = Y ^ (0.3 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hY0.le]; norm_num
    calc ℓ ^ 3 ≤ (10 * Y ^ (0.1 : ℝ)) ^ 3 := pow_le_pow_left₀ (by linarith) hℓY 3
      _ = 1000 * Y ^ (0.3 : ℝ) := by rw [mul_pow, e]; norm_num
  have e7 : Y ^ (0.7 : ℝ) * Y ^ (0.3 : ℝ) = Y := by
    rw [← Real.rpow_add hY0]; norm_num
  rw [le_div_iff₀ (by linarith)]
  calc (Wz (c * ℓ) : ℝ) * Real.log (c * ℓ) ^ 2 * ℓ ≤ Y ^ (0.7 : ℝ) * ℓ ^ 2 * ℓ := by
        gcongr
        exact hW.trans (h4 ▸ hY7)
    _ = Y ^ (0.7 : ℝ) * ℓ ^ 3 := by ring
    _ ≤ Y ^ (0.7 : ℝ) * (1000 * Y ^ (0.3 : ℝ)) := by gcongr
    _ = 1000 * (Y ^ (0.7 : ℝ) * Y ^ (0.3 : ℝ)) := by ring
    _ = 1000 * Y := by rw [e7]

/-- eventually `(log log Y)^a ≤ (log Y)^ε` -/
lemma loglog_pow_le (a ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in Filter.atTop, Real.log (Real.log Y) ^ a ≤ Real.log Y ^ ε := by
  have h1 := (isLittleO_log_rpow_rpow_atTop a hε).bound (show (0 : ℝ) < 1 by norm_num)
  have h2 := Real.tendsto_log_atTop.eventually h1
  filter_upwards [h2, Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with Y hY hY2
  have hl1 : 1 ≤ Real.log (Real.log Y) := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hY2
  have hpos : 0 < Real.log Y := lt_of_lt_of_le (Real.exp_pos 1) hY2
  simp only [Real.norm_eq_abs, one_mul] at hY
  rw [abs_of_nonneg (Real.rpow_nonneg (by linarith) _),
    abs_of_nonneg (Real.rpow_nonneg hpos.le _)] at hY
  exact hY

set_option maxHeartbeats 1000000 in
/-- one block `I = [Y, 2Y]`: odd exceptions at budget `h` -/
lemma odd_exc_block (h : ℕ) (hh : 2 ≤ h) (c b : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2)
    (C c' : ℝ) (hc' : 0 < c')
    (hi : ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
      (((Ib Y).filter (fun n => Odd n ∧
        Mn Y (c * Real.log Y) h n < c' * Real.log (Real.log Y) ^ (-C))).card : ℝ) ≤
        K * Y * Real.log (Real.log Y) ^ C / Real.log Y)
    (hB : ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ δ : ℝ, 0 < δ →
      (((Ib Y).filter (fun n => δ ≤ Mn Y (c * Real.log Y) h n ∧ Rn Y h n = 0)).card : ℝ) * δ ^ 2 ≤
        K * (Y / Real.log Y ^ b + Y / Real.log Y ^ (1 / 2 : ℝ) + Y / Real.log Y +
          Y * Real.log Y / (Lh Y h : ℝ) ^ h +
          (Wz (c * Real.log Y) : ℝ) * Real.log (c * Real.log Y) ^ 2))
    (b' : ℝ) (hb' : b' < min b (1 / 2)) :
    ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
      (((Ib Y).filter (fun n => Odd n ∧ h < budget n)).card : ℝ) ≤ K * Y / Real.log Y ^ b' := by
  obtain ⟨Ki, Yi, hi⟩ := hi
  obtain ⟨KB, YB, hB⟩ := hB
  set β := min b (1 / 2) with hβ
  set D := |C| with hD
  obtain ⟨Ye, hYev⟩ := Filter.eventually_atTop.1 (loglog_pow_le (2 * D) (β - b') (by linarith))
  set M := 4 + 2 * Real.log (4 * h) + 1 / c + Real.exp 1 with hM
  have h4h : 0 ≤ Real.log (4 * h) := Real.log_nonneg (by
    have : (2 : ℝ) ≤ h := by exact_mod_cast hh
    linarith)
  refine ⟨|Ki| + 1019 * |KB| / c' ^ 2, max (max Yi YB) (max Ye (Real.exp M)), fun Y hY => ?_⟩
  have hYi : Yi ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have hYB : YB ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have hYe : Ye ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have hYM : Real.exp M ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  have hY0 : 0 < Y := lt_of_lt_of_le (Real.exp_pos M) hYM
  set ℓ := Real.log Y with hℓ
  have hℓM : M ≤ ℓ := by rw [hℓ, ← Real.log_exp M]; exact Real.log_le_log (Real.exp_pos M) hYM
  have he1 : (2 : ℝ) < Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
  have hcinv : 0 < 1 / c := by positivity
  have hℓ4 : 4 ≤ ℓ := by linarith
  have hℓ1 : 1 ≤ ℓ := by linarith
  have hY1 : 1 ≤ Y := by
    have : Real.exp 0 ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
    rw [Real.exp_zero] at this; linarith
  have hY2 : (2 : ℝ) ≤ Y := by
    have : Real.exp 1 ≤ Real.exp M := Real.exp_le_exp.2 (by linarith)
    linarith
  have hcz : 1 ≤ c * ℓ := by
    have : 1 / c ≤ ℓ := by linarith
    rw [div_le_iff₀ hc0] at this; linarith
  set lam := Real.log ℓ with hlam
  have hlam1 : 1 ≤ lam := by
    rw [hlam, ← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlam0 : 0 < lam := by linarith
  set δ := c' * lam ^ (-C) with hδ
  have hδ0 : 0 < δ := by positivity
  -- the split
  have hsub : (Ib Y).filter (fun n => Odd n ∧ h < budget n) ⊆
      (Ib Y).filter (fun n => Odd n ∧ Mn Y (c * ℓ) h n < δ) ∪
      (Ib Y).filter (fun n => δ ≤ Mn Y (c * ℓ) h n ∧ Rn Y h n = 0) := by
    intro n hn
    simp only [mem_filter] at hn
    simp only [mem_union, mem_filter]
    by_cases hM' : Mn Y (c * ℓ) h n < δ
    · left; exact ⟨hn.1, hn.2.1, hM'⟩
    · right
      push Not at hM'
      refine ⟨hn.1, hM', Rn_eq_zero_of_budget Y h n ?_ hn.2.2⟩
      have h1 := (mem_Icc.1 hn.1).1
      have : (2 : ℕ) ≤ ⌈Y⌉₊ := by
        have := Nat.le_ceil Y
        have h2 : ((2 : ℕ) : ℝ) ≤ ⌈Y⌉₊ := by push_cast; linarith
        exact_mod_cast h2
      omega
  have hA := hi Y hYi
  have hBb := hB Y hYB δ hδ0
  -- powers of `lam`
  have hlamC : lam ^ C ≤ lam ^ (2 * D) :=
    Real.rpow_le_rpow_of_exponent_le hlam1 (by rw [hD]; linarith [le_abs_self C, abs_nonneg C])
  have hδsq : c' ^ 2 ≤ δ ^ 2 * lam ^ (2 * D) := by
    have e : δ ^ 2 * lam ^ (2 * D) = c' ^ 2 * lam ^ (2 * D - 2 * C) := by
      rw [hδ, mul_pow, ← Real.rpow_natCast (lam ^ (-C)) 2, ← Real.rpow_mul hlam0.le, mul_assoc,
        ← Real.rpow_add hlam0]
      congr 2; push_cast; ring
    rw [e]
    have : 1 ≤ lam ^ (2 * D - 2 * C) :=
      Real.one_le_rpow hlam1 (by rw [hD]; linarith [le_abs_self C])
    nlinarith [sq_nonneg c']
  -- the bracket
  have hβb : β ≤ b := min_le_left _ _
  have hβh : β ≤ 1 / 2 := min_le_right _ _
  have hℓβ : 0 < ℓ ^ β := by positivity
  have t1 : Y / ℓ ^ b ≤ Y / ℓ ^ β :=
    div_le_div_of_nonneg_left hY0.le hℓβ (Real.rpow_le_rpow_of_exponent_le hℓ1 hβb)
  have t2 : Y / ℓ ^ (1 / 2 : ℝ) ≤ Y / ℓ ^ β :=
    div_le_div_of_nonneg_left hY0.le hℓβ (Real.rpow_le_rpow_of_exponent_le hℓ1 hβh)
  have hℓβℓ : ℓ ^ β ≤ ℓ := by
    calc ℓ ^ β ≤ ℓ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hℓ1 (by linarith)
      _ = ℓ := Real.rpow_one ℓ
  have t3 : Y / ℓ ≤ Y / ℓ ^ β := div_le_div_of_nonneg_left hY0.le hℓβ hℓβℓ
  have t4 : Y * ℓ / (Lh Y h : ℝ) ^ h ≤ 16 * (Y / ℓ ^ β) := by
    have hL := Lh_pow_ge Y h hh hY1 hℓ4 (by linarith)
    have hL0 : 0 < ℓ ^ 2 / 16 := by positivity
    calc Y * ℓ / (Lh Y h : ℝ) ^ h ≤ Y * ℓ / (ℓ ^ 2 / 16) :=
          div_le_div_of_nonneg_left (by positivity) hL0 hL
      _ = 16 * (Y / ℓ) := by field_simp
      _ ≤ 16 * (Y / ℓ ^ β) := by linarith
  have t5 : (Wz (c * ℓ) : ℝ) * Real.log (c * ℓ) ^ 2 ≤ 1000 * (Y / ℓ ^ β) := by
    have := W_term_le Y c hY1 hc0 hc hcz
    rw [← hℓ] at this
    calc _ ≤ 1000 * Y / ℓ := this
      _ = 1000 * (Y / ℓ) := by ring
      _ ≤ 1000 * (Y / ℓ ^ β) := by linarith
  set S := Y / ℓ ^ b + Y / ℓ ^ (1 / 2 : ℝ) + Y / ℓ + Y * ℓ / (Lh Y h : ℝ) ^ h +
    (Wz (c * ℓ) : ℝ) * Real.log (c * ℓ) ^ 2 with hS
  have hS0 : 0 ≤ S := by positivity
  have hSb : S ≤ 1019 * (Y / ℓ ^ β) := by rw [hS]; linarith
  -- the two counts
  set Q := Y * lam ^ (2 * D) / ℓ ^ β with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have cA : (((Ib Y).filter (fun n => Odd n ∧ Mn Y (c * ℓ) h n < δ)).card : ℝ) ≤ |Ki| * Q := by
    refine hA.trans ?_
    have h1 : Ki * Y * lam ^ C / ℓ ≤ |Ki| * (Y * lam ^ C / ℓ) := by
      rw [show Ki * Y * lam ^ C / ℓ = Ki * (Y * lam ^ C / ℓ) by ring]
      exact mul_le_mul_of_nonneg_right (le_abs_self Ki) (by positivity)
    have h2 : Y * lam ^ C / ℓ ≤ Q := by
      rw [hQ]
      calc Y * lam ^ C / ℓ ≤ Y * lam ^ (2 * D) / ℓ := by gcongr
        _ ≤ Y * lam ^ (2 * D) / ℓ ^ β := div_le_div_of_nonneg_left (by positivity) hℓβ hℓβℓ
    calc Ki * Y * lam ^ C / ℓ ≤ |Ki| * (Y * lam ^ C / ℓ) := h1
      _ ≤ |Ki| * Q := mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
  have cB : (((Ib Y).filter (fun n => δ ≤ Mn Y (c * ℓ) h n ∧ Rn Y h n = 0)).card : ℝ) ≤
      1019 * |KB| / c' ^ 2 * Q := by
    set nB := (((Ib Y).filter (fun n => δ ≤ Mn Y (c * ℓ) h n ∧ Rn Y h n = 0)).card : ℝ)
    have hnB0 : 0 ≤ nB := Nat.cast_nonneg _
    have h1 : nB * δ ^ 2 ≤ |KB| * (1019 * (Y / ℓ ^ β)) := by
      refine hBb.trans ?_
      calc KB * S ≤ |KB| * S := mul_le_mul_of_nonneg_right (le_abs_self KB) hS0
        _ ≤ |KB| * (1019 * (Y / ℓ ^ β)) := mul_le_mul_of_nonneg_left hSb (abs_nonneg _)
    have h2 : nB * c' ^ 2 ≤ |KB| * (1019 * (Y / ℓ ^ β)) * lam ^ (2 * D) := by
      calc nB * c' ^ 2 ≤ nB * (δ ^ 2 * lam ^ (2 * D)) := mul_le_mul_of_nonneg_left hδsq hnB0
        _ = nB * δ ^ 2 * lam ^ (2 * D) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    calc nB * c' ^ 2 ≤ |KB| * (1019 * (Y / ℓ ^ β)) * lam ^ (2 * D) := h2
      _ = 1019 * |KB| * Q := by rw [hQ]; ring
      _ ≤ _ := le_refl _
  -- combine
  have hcard : (((Ib Y).filter (fun n => Odd n ∧ h < budget n)).card : ℝ) ≤
      (|Ki| + 1019 * |KB| / c' ^ 2) * Q := by
    calc (((Ib Y).filter (fun n => Odd n ∧ h < budget n)).card : ℝ)
        ≤ ((((Ib Y).filter (fun n => Odd n ∧ Mn Y (c * ℓ) h n < δ)) ∪
            ((Ib Y).filter (fun n => δ ≤ Mn Y (c * ℓ) h n ∧ Rn Y h n = 0))).card : ℝ) := by
          exact_mod_cast card_le_card hsub
      _ ≤ (((Ib Y).filter (fun n => Odd n ∧ Mn Y (c * ℓ) h n < δ)).card : ℝ) +
            (((Ib Y).filter (fun n => δ ≤ Mn Y (c * ℓ) h n ∧ Rn Y h n = 0)).card : ℝ) := by
          exact_mod_cast card_union_le _ _
      _ ≤ |Ki| * Q + 1019 * |KB| / c' ^ 2 * Q := add_le_add cA cB
      _ = _ := by ring
  refine hcard.trans ?_
  have hQb : Q ≤ Y / ℓ ^ b' := by
    have hev := hYev Y hYe
    rw [← hℓ, ← hlam] at hev
    have e : ℓ ^ β = ℓ ^ (β - b') * ℓ ^ b' := by
      rw [← Real.rpow_add (by linarith)]; congr 1; ring
    rw [hQ, e, div_mul_eq_div_div, div_le_div_iff_of_pos_right (by positivity)]
    calc Y * lam ^ (2 * D) / ℓ ^ (β - b') ≤ Y * ℓ ^ (β - b') / ℓ ^ (β - b') := by
          gcongr
      _ = Y := by field_simp
  have hK0 : 0 ≤ |Ki| + 1019 * |KB| / c' ^ 2 := by positivity
  calc (|Ki| + 1019 * |KB| / c' ^ 2) * Q ≤ (|Ki| + 1019 * |KB| / c' ^ 2) * (Y / ℓ ^ b') :=
        mul_le_mul_of_nonneg_left hQb hK0
    _ = _ := by ring

lemma budget_two : budget 2 = 0 := by
  have := budget_le_of 2 2 Nat.prime_two le_rfl
  simp [wt_zero] at this; omega

/-- parity: `E_{h+1}(X) ≤ 2 #{odd m ≤ X : f(m) > h}` -/
lemma Ek_le_two_odd (h : ℕ) (X : ℝ) :
    (Ek (h + 1) X : ℝ) ≤ 2 * (((Icc 3 ⌊X⌋₊).filter (fun m => Odd m ∧ h < budget m)).card : ℝ) := by
  unfold Ek
  set s := (Icc 2 ⌊X⌋₊).filter (fun n => h + 1 < budget n)
  set t := (Icc 3 ⌊X⌋₊).filter (fun m => Odd m ∧ h < budget m)
  set f : ℕ → ℕ := fun n => if Odd n then n else n - 1
  have hmaps : ∀ n ∈ s, f n ∈ t := by
    intro n hn
    simp only [s, mem_filter, mem_Icc] at hn
    have hn2 : n ≠ 2 := by rintro rfl; rw [budget_two] at hn; omega
    simp only [t, f, mem_filter, mem_Icc]
    split_ifs with ho
    · refine ⟨⟨?_, hn.1.2⟩, ho, by omega⟩
      rcases ho with ⟨r, hr⟩; omega
    · have he : Even n := Nat.not_odd_iff_even.1 ho
      have hn4 : 4 ≤ n := by rcases he with ⟨r, hr⟩; omega
      have hb := budget_le_pred n (by omega)
      refine ⟨⟨by omega, by omega⟩, ?_, by omega⟩
      rcases he with ⟨r, hr⟩; exact ⟨r - 1, by omega⟩
  have hfib : ∀ m ∈ t, (s.filter (fun n => f n = m)).card ≤ 2 := by
    intro m _
    have hsub : s.filter (fun n => f n = m) ⊆ {m, m + 1} := by
      intro n hn
      simp only [mem_filter, f] at hn
      simp only [mem_insert, mem_singleton]
      split_ifs at hn with ho
      · left; exact hn.2
      · right
        have : n ≠ 0 := by
          rintro rfl; simp only [s, mem_filter, mem_Icc] at hn; omega
        omega
    exact (card_le_card hsub).trans (card_le_two)
  have := card_le_mul_card_image_of_maps_to hmaps 2 hfib
  exact_mod_cast this

set_option maxHeartbeats 1000000 in
/-- dyadic summation: block bounds for odd exceptions give `E_{h+1}(X) ≪ X/(log X)^{b'}` -/
theorem Ek_of_odd_blocks (h : ℕ) (b' : ℝ) (hb'0 : 0 < b') (hb'1 : b' < 1 / 2)
    (hblk : ∃ K Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y →
      (((Ib Y).filter (fun n => Odd n ∧ h < budget n)).card : ℝ) ≤ K * Y / Real.log Y ^ b') :
    ∃ K X0 : ℝ, ∀ X : ℝ, X0 ≤ X → (Ek (h + 1) X : ℝ) ≤ K * X / Real.log X ^ b' := by
  obtain ⟨K, Y0, hK⟩ := hblk
  refine ⟨8 + 8 * |K|, max (Real.exp 4) (4 * Y0 ^ 2), fun X hX => ?_⟩
  have hXe : Real.exp 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXY : 4 * Y0 ^ 2 ≤ X := le_trans (le_max_right _ _) hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 4) hXe
  set L := Real.log X with hL
  have hL4 : 4 ≤ L := by rw [hL, ← Real.log_exp 4]; exact Real.log_le_log (Real.exp_pos 4) hXe
  have hX1 : 1 ≤ X := by
    have : Real.exp 0 ≤ Real.exp 4 := Real.exp_le_exp.2 (by norm_num)
    rw [Real.exp_zero] at this; linarith
  set r := Real.sqrt X with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg X
  have hrr : r * r = X := Real.mul_self_sqrt hX0.le
  have hr1 : 1 ≤ r := by rw [hr]; exact Real.one_le_sqrt.2 hX1
  have hrY : Y0 ≤ r / 2 := by
    by_cases hY : Y0 ≤ 0
    · linarith
    · push Not at hY
      have : 2 * Y0 ≤ r := by rw [hr]; apply Real.le_sqrt_of_sq_le; nlinarith
      linarith
  set J := ⌊logb 2 r⌋₊ + 1 with hJ
  set O := (Icc 3 ⌊X⌋₊).filter (fun m => Odd m ∧ h < budget m)
  set B : ℕ → Finset ℕ := fun j => (Ib (X / 2 ^ (j + 1))).filter (fun n => Odd n ∧ h < budget n)
  -- the cover
  have hcover : O ⊆ range (⌊r⌋₊ + 1) ∪ (range J).biUnion B := by
    intro m hm
    simp only [O, mem_filter, mem_Icc] at hm
    simp only [mem_union, mem_range, mem_biUnion]
    by_cases hmr : (m : ℝ) < r
    · left
      have : m ≤ ⌊r⌋₊ := Nat.le_floor hmr.le
      omega
    · right
      push Not at hmr
      have hm0 : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hmr
      have hmX : (m : ℝ) ≤ X := le_trans (by exact_mod_cast hm.1.2) (Nat.floor_le hX0.le)
      set u := logb 2 (X / m) with hu
      have hXm1 : 1 ≤ X / m := by rw [le_div_iff₀ hm0]; linarith
      have hu0 : 0 ≤ u := Real.logb_nonneg one_lt_two hXm1
      set j := ⌊u⌋₊ with hj
      have h2u : (2 : ℝ) ^ u = X / m := Real.rpow_logb (by norm_num) (by norm_num) (by positivity)
      have hlo : (2 : ℝ) ^ j ≤ X / m := by
        rw [← h2u, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hu0)
      have hhi : X / m < (2 : ℝ) ^ (j + 1) := by
        rw [← h2u, ← Real.rpow_natCast]
        apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
        push_cast; exact Nat.lt_floor_add_one u
      have hXmr : X / m ≤ r := by
        rw [div_le_iff₀ hm0]; nlinarith
      refine ⟨j, ?_, ?_⟩
      · have : u ≤ logb 2 r := Real.logb_le_logb_of_le one_lt_two (by linarith) hXmr
        have : j ≤ ⌊logb 2 r⌋₊ := Nat.floor_le_floor this
        omega
      · simp only [B, mem_filter, Ib, mem_Icc]
        refine ⟨?_, hm.2⟩
        have h2j : (0 : ℝ) < 2 ^ j := by positivity
        constructor
        · apply Nat.ceil_le.2
          have : X < m * 2 ^ (j + 1) := by rw [div_lt_iff₀ hm0] at hhi; linarith
          rw [div_le_iff₀ (by positivity)]; linarith
        · apply Nat.le_floor
          have : (m : ℝ) * 2 ^ j ≤ X := by rw [le_div_iff₀ hm0] at hlo; linarith
          rw [pow_succ]
          have e : 2 * (X / (2 ^ j * 2)) = X / 2 ^ j := by field_simp
          rw [e, le_div_iff₀ h2j]; exact this
  -- each block
  have hblock : ∀ j ∈ range J, ((B j).card : ℝ) ≤ |K| * (4 * (X / 2 ^ (j + 1)) / L ^ b') := by
    intro j hj
    simp only [mem_range] at hj
    set Yj := X / 2 ^ (j + 1) with hYj
    have h2j : (2 : ℝ) ^ j ≤ r := by
      have : j ≤ logb 2 r := le_trans (by exact_mod_cast (show j ≤ ⌊logb 2 r⌋₊ by omega))
        (Nat.floor_le (Real.logb_nonneg one_lt_two hr1))
      calc (2 : ℝ) ^ j = 2 ^ (j : ℝ) := (Real.rpow_natCast 2 j).symm
        _ ≤ 2 ^ (logb 2 r) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
        _ = r := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
    have hYjr : r / 2 ≤ Yj := by
      rw [hYj, pow_succ, le_div_iff₀ (by positivity)]
      nlinarith
    have hYj0 : 0 < Yj := by linarith
    have hb := hK Yj (le_trans hrY hYjr)
    have hlogYj : L / 4 ≤ Real.log Yj := by
      have h1 : Real.log (r / 2) ≤ Real.log Yj := Real.log_le_log (by linarith) hYjr
      have h2 : Real.log (r / 2) = L / 2 - Real.log 2 := by
        rw [Real.log_div (by linarith) (by norm_num), hr, Real.log_sqrt hX0.le, hL]
      have h3 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      linarith
    have hpow : L ^ b' / 4 ≤ Real.log Yj ^ b' := by
      have h1 : (L / 4) ^ b' ≤ Real.log Yj ^ b' :=
        Real.rpow_le_rpow (by linarith) hlogYj hb'0.le
      have h2 : (L / 4) ^ b' = L ^ b' / 4 ^ b' := Real.div_rpow (by linarith) (by norm_num) _
      have h3 : (4 : ℝ) ^ b' ≤ 4 := by
        calc (4 : ℝ) ^ b' ≤ 4 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          _ = 4 := Real.rpow_one 4
      have h4 : L ^ b' / 4 ≤ L ^ b' / 4 ^ b' :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) h3
      linarith
    have hLb : 0 < L ^ b' := by positivity
    have hlYj0 : 0 < Real.log Yj := by linarith
    have hlYjb : 0 < Real.log Yj ^ b' := Real.rpow_pos_of_pos hlYj0 _
    calc ((B j).card : ℝ) ≤ K * Yj / Real.log Yj ^ b' := hb
      _ ≤ |K| * (Yj / Real.log Yj ^ b') := by
          rw [mul_div_assoc]
          exact mul_le_mul_of_nonneg_right (le_abs_self K) (div_nonneg hYj0.le hlYjb.le)
      _ ≤ |K| * (4 * Yj / L ^ b') := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg K)
          rw [div_le_div_iff₀ hlYjb hLb]
          nlinarith
  -- sum of the blocks
  have hgeom : ∑ j ∈ range J, X / 2 ^ (j + 1) ≤ X := by
    have e : ∀ n : ℕ, ∑ j ∈ range n, X / 2 ^ (j + 1) = X - X / 2 ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; field_simp; ring
    rw [e J]
    have : 0 ≤ X / 2 ^ J := by positivity
    linarith
  have hsumB : ((range J).biUnion B).card ≤ ∑ j ∈ range J, (B j).card := card_biUnion_le
  have hsumB' : (((range J).biUnion B).card : ℝ) ≤ 4 * |K| * X / L ^ b' := by
    calc (((range J).biUnion B).card : ℝ) ≤ ∑ j ∈ range J, ((B j).card : ℝ) := by exact_mod_cast hsumB
      _ ≤ ∑ j ∈ range J, |K| * (4 * (X / 2 ^ (j + 1)) / L ^ b') := Finset.sum_le_sum hblock
      _ = 4 * |K| / L ^ b' * ∑ j ∈ range J, X / 2 ^ (j + 1) := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
      _ ≤ 4 * |K| / L ^ b' * X := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = 4 * |K| * X / L ^ b' := by ring
  -- the small part
  have hsmall : ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ 4 * X / L ^ b' := by
    have h1 : ((⌊r⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * r := by
      push_cast; have := Nat.floor_le hr0; linarith
    have hLb1 : L ^ b' ≤ L := by
      calc L ^ b' ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = L := Real.rpow_one L
    have hLr : L ≤ 2 * r := by
      have := Real.log_le_rpow_div hX0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [← hL, ← Real.sqrt_eq_rpow, ← hr] at this; linarith
    rw [le_div_iff₀ (by positivity)]
    calc ((⌊r⌋₊ + 1 : ℕ) : ℝ) * L ^ b' ≤ (2 * r) * (2 * r) := by
          apply mul_le_mul h1 (hLb1.trans hLr) (by positivity) (by positivity)
      _ = 4 * X := by rw [← hrr]; ring
  -- assemble
  have hO : (O.card : ℝ) ≤ 4 * X / L ^ b' + 4 * |K| * X / L ^ b' := by
    calc (O.card : ℝ) ≤ ((range (⌊r⌋₊ + 1) ∪ (range J).biUnion B).card : ℝ) := by
          exact_mod_cast card_le_card hcover
      _ ≤ ((range (⌊r⌋₊ + 1)).card : ℝ) + (((range J).biUnion B).card : ℝ) := by
          exact_mod_cast card_union_le _ _
      _ ≤ _ := by rw [card_range]; exact add_le_add hsmall hsumB'
  calc (Ek (h + 1) X : ℝ) ≤ 2 * (O.card : ℝ) := Ek_le_two_odd h X
    _ ≤ 2 * (4 * X / L ^ b' + 4 * |K| * X / L ^ b') := by linarith
    _ = (8 + 8 * |K|) * X / L ^ b' := by ring

/-- **Theorem 7.8(ii) from Hypothesis 7.7.** Theorem 7.8(i) for `z = c log Y` (`0 < c < 1/2`) and the
second-moment, cross-term, truncation and prime-diagonal estimates of the proof (for every `h`)
imply Theorem 7.8(ii): if Hypothesis 7.7 holds for `h ≥ h₀` and `b > 0`, then
`E_{h+1}(X) ≪ X/(log X)^{b'}` for every `0 < b' < min(b, 1/2)`. -/
theorem thm78ii_of_inputs (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) (hi : Thm78i c)
    (hSM : ∀ h, SecondMoment h c) (hCT : ∀ h, CrossTerm h c) (hST : ∀ h, SingTrunc h c)
    (hPD : ∀ h, PrimeDiag h) : Thm78ii := by
  obtain ⟨h0, C, c', hc', hi⟩ := hi
  refine ⟨max h0 2, fun h hh b _ hH b' hb'0 hb' => ?_⟩
  have hblk := odd_exc_block h (le_trans (le_max_right _ _) hh) c b hc0 hc C c' hc'
    (hi h (le_trans (le_max_left _ _) hh))
    (thm78ii_block h c b hH (hSM h) (hCT h) (hST h) (hPD h)) b' hb'
  exact Ek_of_odd_blocks h b' hb'0 (lt_of_lt_of_le hb' (min_le_right _ _)) hblk

end

end E4
