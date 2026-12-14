import E2.PPowerOdd
import E2.PPowerNum

/-!
# Theorem 9.7, odd base `q`: the union bound is `< 1`

* `order_count`: primes of one odd order `t` dividing `N` satisfy `Π_{i<n}(2t(i+1)+1) ≤ N`;
* `order_U`, `order_V`: the bad probabilities of one order sum to `≤ n/t`, resp.
  `≤ Σ_{i<n} 1/(2t(i+1)+1) + 4 n t^{2/3}/t²`;
* `U_real`, `V_real`: with `(2t+1)^n ≤ 2^t` these are `≤ log 2/log(2t+1)`, resp.
  `≤ Vf t = (1 + log t)/(2t) + 4 log 2/(t^{1/3} log(2t+1))`;
* `base_odd_sum`: for every odd prime `q` and every finite set of primes of orders `q^a`, `a ≥ 1`,
  the total is `< 1` (`q ≥ 5`: `7/24 + 2/11 + 0.0313 + 0.2472`; `q = 3`: `1/3 + 1/9 + 2/27 + 6/81 +
  0.0220 + 0.2350`, the first four from exact prime counts at orders `3, 9, 27, 81`).
Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

theorem two_tt_dvd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hodd : Odd (tt p)) : 2 * tt p ∣ p - 1 := by
  have h1 := tt_dvd_sub_one p hp hp2
  have h2 : 2 ∣ p - 1 := by
    have := hp.odd_of_ne_two hp2
    obtain ⟨k, hk⟩ := this
    exact ⟨k, by omega⟩
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.coprime_two_left.mpr hodd) h2 h1

theorem order_count (T : Finset ℕ) (t N : ℕ) (hN0 : N ≠ 0) (hodd : Odd t)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ tt p = t ∧ p ∣ N) :
    ∏ i ∈ range T.card, (2 * t * (i + 1) + 1) ≤ N := by
  have ht : 0 < t := hodd.pos
  have h1 := prod_ge (2 * t) (by omega) T (fun p hp => by
    obtain ⟨hpr, hp2, htt, _⟩ := hT p hp
    exact ⟨htt ▸ two_tt_dvd p hpr hp2 (htt ▸ hodd), hpr.one_lt⟩)
  have h2 : ∏ p ∈ T, p ∣ N :=
    Finset.prod_primes_dvd N (fun p hp => (hT p hp).1.prime) (fun p hp => (hT p hp).2.2.2)
  exact h1.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hN0) h2)

theorem order_U (T : Finset ℕ) (t : ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ tt p = t) (c : ℕ → ℕ) :
    ∑ p ∈ T, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 ≤ T.card / (t : ℝ) := by
  calc ∑ p ∈ T, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 ≤ ∑ p ∈ T, 1 / (t : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpr, hp2, htt⟩ := hT p hp
        rw [← htt]; exact bad_le_U p hpr hp2 _
    _ = T.card / (t : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring

theorem order_V (htd : TwoDraw) (T : Finset ℕ) (t : ℕ) (hodd : Odd t)
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ tt p = t) (c : ℕ → ℕ) :
    ∑ p ∈ T, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 ≤
      ∑ i ∈ range T.card, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ) +
        4 * T.card * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 := by
  have ht : 0 < t := hodd.pos
  calc ∑ p ∈ T, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2
      ≤ ∑ p ∈ T, (1 / (p : ℝ) + 4 * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpr, hp2, htt⟩ := hT p hp
        have := bad_le_V htd p hpr hp2 (htt ▸ hodd) (c p)
        rw [htt] at this ⊢; exact this
    _ = ∑ p ∈ T, 1 / (p : ℝ) + 4 * T.card * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ _ := by
        have := sum_inv_le (2 * t) (by omega) T (fun p hp => by
          obtain ⟨hpr, hp2, htt⟩ := hT p hp
          exact ⟨htt ▸ two_tt_dvd p hpr hp2 (htt ▸ hodd), hpr.one_lt⟩)
        linarith

theorem n_le_t (t n : ℕ) (ht : 1 ≤ t) (hn : (2 * t + 1) ^ n ≤ 2 ^ t) : n ≤ t := by
  by_contra h
  push Not at h
  have h1 : 2 ^ (t + 1) ≤ (2 * t + 1) ^ (t + 1) := Nat.pow_le_pow_left (by omega) _
  have h2 : (2 * t + 1) ^ (t + 1) ≤ (2 * t + 1) ^ n := Nat.pow_le_pow_right (by omega) h
  have h3 : 2 ^ t < 2 ^ (t + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  omega

theorem nlog_le (t n : ℕ) (hn : (2 * t + 1) ^ n ≤ 2 ^ t) :
    (n : ℝ) * log (2 * t + 1) ≤ t * log 2 := by
  have h : ((2 * t + 1 : ℕ) : ℝ) ^ n ≤ ((2 : ℕ) : ℝ) ^ t := by exact_mod_cast hn
  have := log_le_log (by positivity) h
  rw [log_pow, log_pow] at this
  push_cast at this
  exact this

theorem U_real (t n : ℕ) (ht : 1 ≤ t) (hn : (2 * t + 1) ^ n ≤ 2 ^ t) :
    (n : ℝ) / t ≤ log 2 / log (2 * t + 1) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hl : 0 < log (2 * (t : ℝ) + 1) := log_pos (by linarith)
  rw [div_le_div_iff₀ ht' hl]
  have := nlog_le t n hn
  linarith

/-- `V(x) = (1 + log x)/(2x) + 4 log 2/(x^{1/3} log(2x+1))`. -/
noncomputable def Vf (x : ℝ) : ℝ :=
  (1 + log x) / (2 * x) + 4 * log 2 * (1 / (x ^ ((1 : ℝ) / 3) * log (2 * x + 1)))

theorem Vf_anti (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : Vf y ≤ Vf x := by
  unfold Vf
  have h1 := g1_anti x y hx hxy
  have h2 := g2_anti x y hx hxy
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have e : ∀ z : ℝ, 0 < z → (1 + log z) / (2 * z) = (1 / 2) * ((1 + log z) / z) := by
    intro z hz; field_simp
  rw [e x hx0, e y hy0]
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  nlinarith

theorem V_real (t n : ℕ) (ht : 1 ≤ t) (hn : (2 * t + 1) ^ n ≤ 2 ^ t) :
    ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ) +
      4 * n * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 ≤ Vf t := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hnt := n_le_t t n ht hn
  unfold Vf
  have p1 : ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ) ≤ (1 + log t) / (2 * t) := by
    calc ∑ i ∈ range n, (1 : ℝ) / ((2 * t * (i + 1) + 1 : ℕ) : ℝ)
        ≤ ∑ i ∈ range n, (1 / (2 * (t : ℝ))) * (1 / ((i : ℝ) + 1)) := by
          apply Finset.sum_le_sum
          intro i _
          rw [one_div_mul_one_div]
          apply one_div_le_one_div_of_le (by positivity)
          push_cast; nlinarith
      _ = (1 / (2 * (t : ℝ))) * (harmonic n : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp [harmonic]
      _ ≤ (1 / (2 * (t : ℝ))) * (1 + log n) := by
          apply mul_le_mul_of_nonneg_left (harmonic_le_one_add_log n) (by positivity)
      _ ≤ (1 / (2 * (t : ℝ))) * (1 + log t) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · subst h0; simp [log_nonneg (show (1 : ℝ) ≤ t by exact_mod_cast ht)]
          · have : log (n : ℝ) ≤ log t := log_le_log (by exact_mod_cast h0) (by exact_mod_cast hnt)
            linarith
      _ = (1 + log t) / (2 * t) := by field_simp
  have p2 : 4 * n * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 ≤
      4 * log 2 * (1 / ((t : ℝ) ^ ((1 : ℝ) / 3) * log (2 * t + 1))) := by
    have hl : 0 < log (2 * (t : ℝ) + 1) := log_pos (by linarith)
    have hc := rpow_pos_of_pos ht' ((1 : ℝ) / 3)
    have hsplit : (t : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 3) = t := by
      rw [← rpow_add ht']; norm_num
    have hnl := nlog_le t n hn
    have e : 4 * (n : ℝ) * (t : ℝ) ^ ((2 : ℝ) / 3) / (t : ℝ) ^ 2 =
        4 * n / ((t : ℝ) ^ ((1 : ℝ) / 3) * t) := by
      rw [show (t : ℝ) ^ 2 = (t : ℝ) ^ ((2 : ℝ) / 3) * (t : ℝ) ^ ((1 : ℝ) / 3) * t by
        rw [hsplit]; ring]
      field_simp
    rw [e, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have := mul_le_mul_of_nonneg_left hnl hc.le
    nlinarith
  linarith

/-! ## Numeric tails -/

theorem cbrt_ge (b z : ℝ) (hz : 0 ≤ z) (h : z ^ 3 ≤ b) : z ≤ b ^ ((1 : ℝ) / 3) := by
  have h1 : (z ^ 3) ^ ((1 : ℝ) / 3) ≤ b ^ ((1 : ℝ) / 3) :=
    rpow_le_rpow (by positivity) h (by norm_num)
  have h2 : (z ^ 3) ^ ((1 : ℝ) / 3) = z := by
    rw [show ((1 : ℝ) / 3) = ((3 : ℕ) : ℝ)⁻¹ by norm_num]
    exact pow_rpow_inv_natCast hz (by norm_num)
  rwa [h2] at h1

theorem pow_cbrt (b : ℝ) (hb : 0 ≤ b) (a : ℕ) :
    (b ^ a) ^ ((1 : ℝ) / 3) = (b ^ ((1 : ℝ) / 3)) ^ a := by
  rw [← rpow_natCast, ← rpow_mul hb, mul_comm, rpow_mul hb, rpow_natCast]

/-- The tail of the two-draw terms for a base `b` from exponent `a₀`, in closed form. -/
theorem tail_gen (b : ℝ) (hb : 3 ≤ b) (a0 M : ℕ) (L : ℝ) (hL : 0 < L)
    (hlog : ∀ a ≥ a0, L ≤ log (2 * b ^ a + 1)) (y : ℝ) (hy : y = 1 / b ^ ((1 : ℝ) / 3))
    (hy1 : y < 1) :
    ∑ a ∈ Ico a0 M, Vf (b ^ a) ≤
      (1 / 2) * ((1 / b) ^ a0 / (1 - 1 / b)) +
        (log b / 2) * ((1 / b) / (1 - 1 / b) ^ 2 - ∑ a ∈ range a0, (a : ℝ) * (1 / b) ^ a) +
        4 * log 2 / L * (y ^ a0 / (1 - y)) := by
  have hb0 : 0 < b := by linarith
  have hy0 : 0 < y := by rw [hy]; exact one_div_pos.mpr (rpow_pos_of_pos hb0 _)
  have hx0 : (0 : ℝ) ≤ 1 / b := by positivity
  have hx1 : 1 / b < 1 := by rw [div_lt_one hb0]; linarith
  have hterm : ∀ a ∈ Ico a0 M, Vf (b ^ a) ≤
      ((1 / 2) * (1 / b) ^ a + (log b / 2) * ((a : ℝ) * (1 / b) ^ a)) + 4 * log 2 / L * y ^ a := by
    intro a ha
    have ha0 : a0 ≤ a := (Finset.mem_Ico.mp ha).1
    unfold Vf
    have hba : 0 < b ^ a := pow_pos hb0 a
    have e1 : (1 + log (b ^ a)) / (2 * b ^ a) = (1 / 2) * (1 / b) ^ a + (log b / 2) * ((a : ℝ) * (1 / b) ^ a) := by
      rw [log_pow, one_div_pow]; field_simp
    rw [e1]
    have hl : L ≤ log (2 * b ^ a + 1) := hlog a ha0
    have e2 : (b ^ a) ^ ((1 : ℝ) / 3) = (b ^ ((1 : ℝ) / 3)) ^ a := pow_cbrt b hb0.le a
    have hc : 0 < b ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hb0 _
    have e3 : y ^ a = 1 / (b ^ a) ^ ((1 : ℝ) / 3) := by rw [e2, hy, one_div_pow]
    have h4 : 4 * log 2 * (1 / ((b ^ a) ^ ((1 : ℝ) / 3) * log (2 * b ^ a + 1))) ≤ 4 * log 2 / L * y ^ a := by
      rw [e3]
      have hl2 : 0 < log 2 := log_pos (by norm_num)
      have hp : 0 < (b ^ a) ^ ((1 : ℝ) / 3) := rpow_pos_of_pos hba _
      rw [div_mul_div_comm, mul_one, mul_one_div]
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      rw [mul_comm L]; exact mul_le_mul_of_nonneg_left hl hp.le
    linarith
  calc ∑ a ∈ Ico a0 M, Vf (b ^ a)
      ≤ ∑ a ∈ Ico a0 M, (((1 / 2) * (1 / b) ^ a + (log b / 2) * ((a : ℝ) * (1 / b) ^ a)) +
          4 * log 2 / L * y ^ a) := Finset.sum_le_sum hterm
    _ = (1 / 2) * ∑ a ∈ Ico a0 M, (1 / b) ^ a + (log b / 2) * ∑ a ∈ Ico a0 M, (a : ℝ) * (1 / b) ^ a +
          4 * log 2 / L * ∑ a ∈ Ico a0 M, y ^ a := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by
        have g1 := geom_tail (1 / b) hx0 hx1 a0 M
        have g2 := arith_geom_tail (1 / b) hx0 hx1 a0 M
        have g3 := geom_tail y hy0.le hy1 a0 M
        have hlb : 0 ≤ log b := log_nonneg (by linarith)
        have hl2 : 0 ≤ 4 * log 2 / L := by have := log_pos (show (1:ℝ) < 2 by norm_num); positivity
        gcongr

theorem tail5 (M : ℕ) : ∑ a ∈ Ico 3 M, Vf ((5 : ℝ) ^ a) ≤ 0.279 := by
  set y : ℝ := 1 / (5 : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hc : (1.7095 : ℝ) ≤ (5 : ℝ) ^ ((1 : ℝ) / 3) := cbrt_ge 5 1.7095 (by norm_num) (by norm_num)
  have hy585 : y ≤ 0.585 := by
    rw [hy, div_le_iff₀ (by linarith)]; nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hlog251 : (78 : ℝ) / 10 * log 2 ≤ log 251 :=
    log_ge_of_pow 251 (by norm_num) 78 10 (by norm_num) (by norm_num)
  have hL : ∀ a ≥ 3, log 251 ≤ log (2 * (5 : ℝ) ^ a + 1) := by
    intro a ha
    apply log_le_log (by norm_num)
    have : (5 : ℝ) ^ 3 ≤ 5 ^ a := pow_le_pow_right₀ (by norm_num) ha
    linarith
  have hl2 := log_two_lt
  have hl2' := log_two_gt
  have hlog5 : log 5 ≤ (7 : ℝ) / 3 * log 2 := log_le_of_pow 5 (by norm_num) 7 3 (by norm_num) (by norm_num)
  have hLpos : 0 < log (251 : ℝ) := log_pos (by norm_num)
  have h := tail_gen 5 (by norm_num) 3 M (log 251) hLpos hL y hy (by linarith)
  refine h.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have hy3 : y ^ 3 ≤ 0.585 ^ 3 := pow_le_pow_left₀ hy0.le hy585 3
  have hfrac : y ^ 3 / (1 - y) ≤ 0.585 ^ 3 / (1 - 0.585) := by
    apply div_le_div₀ (by norm_num) hy3 (by norm_num) (by linarith)
  have hcoef : 4 * log 2 / log 251 ≤ 4 / 7.8 := by
    rw [div_le_div_iff₀ hLpos (by norm_num)]; nlinarith
  have hpos : 0 ≤ y ^ 3 / (1 - y) := div_nonneg (by positivity) (by linarith)
  have := mul_le_mul hcoef hfrac hpos (by norm_num)
  nlinarith

theorem tail3 (M : ℕ) : ∑ a ∈ Ico 5 M, Vf ((3 : ℝ) ^ a) ≤ 0.257 := by
  set y : ℝ := 1 / (3 : ℝ) ^ ((1 : ℝ) / 3) with hy
  have hc : (1.4422 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 3) := cbrt_ge 3 1.4422 (by norm_num) (by norm_num)
  have hy6934 : y ≤ 0.6934 := by
    rw [hy, div_le_iff₀ (by linarith)]; nlinarith
  have hy0 : 0 < y := by rw [hy]; positivity
  have hlog487 : (89 : ℝ) / 10 * log 2 ≤ log 487 :=
    log_ge_of_pow 487 (by norm_num) 89 10 (by norm_num) (by norm_num)
  have hL : ∀ a ≥ 5, log 487 ≤ log (2 * (3 : ℝ) ^ a + 1) := by
    intro a ha
    apply log_le_log (by norm_num)
    have : (3 : ℝ) ^ 5 ≤ 3 ^ a := pow_le_pow_right₀ (by norm_num) ha
    linarith
  have hl2 := log_two_lt
  have hl2' := log_two_gt
  have hlog3 : log 3 ≤ (8 : ℝ) / 5 * log 2 := log_le_of_pow 3 (by norm_num) 8 5 (by norm_num) (by norm_num)
  have hLpos : 0 < log (487 : ℝ) := log_pos (by norm_num)
  have h := tail_gen 3 (by norm_num) 5 M (log 487) hLpos hL y hy (by linarith)
  refine h.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num
  have hy5 : y ^ 5 ≤ 0.6934 ^ 5 := pow_le_pow_left₀ hy0.le hy6934 5
  have hfrac : y ^ 5 / (1 - y) ≤ 0.6934 ^ 5 / (1 - 0.6934) := by
    apply div_le_div₀ (by norm_num) hy5 (by norm_num) (by linarith)
  have hcoef : 4 * log 2 / log 487 ≤ 4 / 8.9 := by
    rw [div_le_div_iff₀ hLpos (by norm_num)]; nlinarith
  have hpos : 0 ≤ y ^ 5 / (1 - y) := div_nonneg (by positivity) (by linarith)
  have := mul_le_mul hcoef hfrac hpos (by norm_num)
  nlinarith

/-! ## The union bound for one odd base -/

theorem n_le_of_prod (t N n k : ℕ) (h : ∏ i ∈ range n, (2 * t * (i + 1) + 1) ≤ N)
    (hk : N < ∏ i ∈ range (k + 1), (2 * t * (i + 1) + 1)) : n ≤ k := by
  by_contra hn
  push Not at hn
  have : ∏ i ∈ range (k + 1), (2 * t * (i + 1) + 1) ≤ ∏ i ∈ range n, (2 * t * (i + 1) + 1) :=
    Finset.prod_le_prod_of_subset_of_one_le' (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => by omega)
  omega

theorem pow_le_of_prod (t N n : ℕ) (hN : N < 2 ^ t) (h : ∏ i ∈ range n, (2 * t * (i + 1) + 1) ≤ N) :
    (2 * t + 1) ^ n ≤ 2 ^ t := by
  have : (2 * t + 1) ^ (range n).card ≤ ∏ i ∈ range n, (2 * t * (i + 1) + 1) :=
    Finset.pow_card_le_prod _ _ _ (fun i _ => by nlinarith)
  rw [Finset.card_range] at this
  omega

/-- The fibre of a set of primes of orders `q^a` at exponent `a`. -/
noncomputable def fib (q : ℕ) (S : Finset ℕ) (a : ℕ) : Finset ℕ := S.filter (fun p => Nat.log q (tt p) = a)

theorem fib_tt (q : ℕ) (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (a : ℕ) :
    ∀ p ∈ fib q S a, p.Prime ∧ p ≠ 2 ∧ tt p = q ^ a := by
  intro p hp
  simp only [fib, mem_filter] at hp
  obtain ⟨hpr, hp2, b, _, hb⟩ := hS p hp.1
  refine ⟨hpr, hp2, ?_⟩
  rw [hb] at hp ⊢
  rw [Nat.log_pow hq.one_lt] at hp
  rw [hp.2]

theorem fib_zero (q : ℕ) (hq : q.Prime) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) : fib q S 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp
  simp only [fib, mem_filter] at hp
  obtain ⟨_, _, b, hb1, hb⟩ := hS p hp.1
  rw [hb, Nat.log_pow hq.one_lt] at hp
  omega

/-- Sum of the bad probabilities over one fibre. -/
noncomputable def fsum (q : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (a : ℕ) : ℝ :=
  ∑ p ∈ fib q S a, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2

theorem fsum_nonneg (q : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (a : ℕ) : 0 ≤ fsum q S c a :=
  Finset.sum_nonneg (fun p _ => by positivity)

theorem sum_eq_fsum (q : ℕ) (S : Finset ℕ) (c : ℕ → ℕ) (B : ℕ)
    (hB : ∀ p ∈ S, Nat.log q (tt p) < B) :
    ∑ p ∈ S, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 = ∑ a ∈ range B, fsum q S c a := by
  unfold fsum fib
  rw [Finset.sum_fiberwise_of_maps_to (fun p hp => Finset.mem_range.mpr (hB p hp))]

theorem two_pow_sub_one_eq (m : ℕ) : 2 ^ (3 * m) - 1 = (2 ^ m - 1) * (2 ^ (2 * m) + 2 ^ m + 1) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have h2 : 2 ^ (3 * m) = (2 ^ m) ^ 3 := by rw [← pow_mul, mul_comm]
  have h3 : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h2, h3]
  generalize 2 ^ m = x at h1 ⊢
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  ring_nf
  omega

/-- Primes of order `3^(a+1)` divide `2^{2m} + 2^m + 1`, `m = 3^a`. -/
theorem dvd_cyclo3 (p a : ℕ) (hp : p.Prime) (ht : tt p = 3 ^ (a + 1)) :
    p ∣ 2 ^ (2 * 3 ^ a) + 2 ^ (3 ^ a) + 1 := by
  have h1 := p_dvd p
  rw [ht, pow_succ, mul_comm, two_pow_sub_one_eq] at h1
  rcases (Nat.Prime.dvd_mul hp).mp h1 with h | h
  · exact absurd h (p_not_dvd p 3 a Nat.prime_three ht)
  · exact h

theorem fsum_U_bound (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (c : ℕ → ℕ) (a : ℕ) (N : ℕ)
    (hN0 : N ≠ 0) (hN : ∀ p ∈ fib q S a, p ∣ N) :
    fsum q S c a ≤ (fib q S a).card / ((q ^ a : ℕ) : ℝ) ∧
      ∏ i ∈ range (fib q S a).card, (2 * q ^ a * (i + 1) + 1) ≤ N := by
  have hodd : Odd (q ^ a) := (hq.odd_of_ne_two hq2).pow
  have hf := fib_tt q hq S hS a
  exact ⟨order_U _ _ hf c, order_count _ _ N hN0 hodd (fun p hp => ⟨(hf p hp).1, (hf p hp).2.1,
    (hf p hp).2.2, hN p hp⟩)⟩

theorem fsum_V_bound (htd : TwoDraw) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (c : ℕ → ℕ) (a : ℕ) (ha : 1 ≤ a) :
    fsum q S c a ≤ Vf ((q : ℝ) ^ a) := by
  have hodd : Odd (q ^ a) := (hq.odd_of_ne_two hq2).pow
  have hf := fib_tt q hq S hS a
  have ht1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq.pos
  have hcount := order_count (fib q S a) (q ^ a) (2 ^ (q ^ a) - 1)
    (by have := Nat.one_lt_two_pow (n := q ^ a) (by omega); omega) hodd
    (fun p hp => ⟨(hf p hp).1, (hf p hp).2.1, (hf p hp).2.2, (hf p hp).2.2 ▸ p_dvd p⟩)
  have hpow := pow_le_of_prod (q ^ a) _ _ (by have := Nat.one_le_two_pow (n := q ^ a); omega) hcount
  have h1 := order_V htd (fib q S a) (q ^ a) hodd hf c
  have h2 := V_real (q ^ a) (fib q S a).card ht1 hpow
  unfold fsum
  push_cast at h1 h2 ⊢
  linarith

theorem fsum_U_real (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (c : ℕ → ℕ) (a : ℕ) (ha : 1 ≤ a) :
    fsum q S c a ≤ log 2 / log (2 * ((q ^ a : ℕ) : ℝ) + 1) := by
  have ht1 : 1 ≤ q ^ a := Nat.one_le_pow _ _ hq.pos
  obtain ⟨hU, hc⟩ := fsum_U_bound q hq hq2 S hS c a (2 ^ (q ^ a) - 1)
    (by have := Nat.one_lt_two_pow (n := q ^ a) (by omega); omega)
    (fun p hp => (fib_tt q hq S hS a p hp).2.2 ▸ p_dvd p)
  have hpow := pow_le_of_prod (q ^ a) _ _ (by have := Nat.one_le_two_pow (n := q ^ a); omega) hc
  exact hU.trans (U_real _ _ ht1 hpow)

theorem fsum_three_small (q : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = 3 ^ a) (c : ℕ → ℕ) (a k : ℕ)
    (hk : 2 ^ (2 * 3 ^ a) + 2 ^ (3 ^ a) + 1 <
      ∏ i ∈ range (k + 1), (2 * 3 ^ (a + 1) * (i + 1) + 1)) :
    fsum 3 S c (a + 1) ≤ (k : ℝ) / ((3 ^ (a + 1) : ℕ) : ℝ) := by
  obtain ⟨hU, hc⟩ := fsum_U_bound 3 Nat.prime_three (by norm_num) S hS c (a + 1)
    (2 ^ (2 * 3 ^ a) + 2 ^ (3 ^ a) + 1) (by positivity)
    (fun p hp => dvd_cyclo3 p a (fib_tt 3 Nat.prime_three S hS _ p hp).1
      (fib_tt 3 Nat.prime_three S hS _ p hp).2.2)
  have hn := n_le_of_prod _ _ _ k hc hk
  refine hU.trans ?_
  apply div_le_div_of_nonneg_right (by exact_mod_cast hn) (by positivity)

/-- **The union bound for one odd base is `< 1`.** -/
theorem base_odd_sum (htd : TwoDraw) (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ ∃ a, 1 ≤ a ∧ tt p = q ^ a) (c : ℕ → ℕ) :
    ∑ p ∈ S, (N2 p (c p) : ℝ) / (tt p : ℝ) ^ 2 < 1 := by
  set B := S.sup (fun p => Nat.log q (tt p)) + 6 with hBdef
  have hB : ∀ p ∈ S, Nat.log q (tt p) < B := fun p hp => by
    have := Finset.le_sup (f := fun p => Nat.log q (tt p)) hp; omega
  rw [sum_eq_fsum q S c B hB]
  have hf0 : fsum q S c 0 = 0 := by unfold fsum; rw [fib_zero q hq S hS, Finset.sum_empty]
  by_cases hq3 : q = 3
  · subst hq3
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 5) (by omega : 5 ≤ B)]
    have hsmall : ∑ a ∈ Ico 0 5, fsum 3 S c a ≤ 1 / 3 + 1 / 9 + 2 / 27 + 6 / 81 := by
      rw [← Finset.range_eq_Ico]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0]
      have h1 := fsum_three_small 3 S hS c 0 1 (by norm_num)
      have h2 := fsum_three_small 3 S hS c 1 1 (by norm_num)
      have h3 := fsum_three_small 3 S hS c 2 2 (by norm_num [Finset.prod_range_succ])
      have h4 := fsum_three_small 3 S hS c 3 6 (by norm_num [Finset.prod_range_succ])
      norm_num at h1 h2 h3 h4 ⊢
      linarith
    have htail : ∑ a ∈ Ico 5 B, fsum 3 S c a ≤ 0.257 := by
      calc ∑ a ∈ Ico 5 B, fsum 3 S c a ≤ ∑ a ∈ Ico 5 B, Vf ((3 : ℝ) ^ a) := by
            apply Finset.sum_le_sum
            intro a ha
            have ha5 := (Finset.mem_Ico.mp ha).1
            have := fsum_V_bound htd 3 Nat.prime_three (by norm_num) S hS c a (by omega)
            simpa using this
        _ ≤ 0.257 := tail3 B
    linarith
  · have hq5 : 5 ≤ q := by
      have h2 := hq.two_le
      by_contra h
      push Not at h
      interval_cases q <;> simp_all <;> exact absurd hq (by norm_num)
    rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 3) (by omega : 3 ≤ B)]
    have hl2 := log_two_gt
    have hq' : (5 : ℝ) ≤ q := by exact_mod_cast hq5
    have hsmall : ∑ a ∈ Ico 0 3, fsum q S c a ≤ 7 / 24 + 2 / 11 := by
      rw [← Finset.range_eq_Ico]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hf0]
      have h1 := fsum_U_real q hq hq2 S hS c 1 le_rfl
      have h2 := fsum_U_real q hq hq2 S hS c 2 (by norm_num)
      push_cast at h1 h2
      have l11 : (24 : ℝ) / 7 * log 2 ≤ log 11 :=
        log_ge_of_pow 11 (by norm_num) 24 7 (by norm_num) (by norm_num)
      have l51 : (11 : ℝ) / 2 * log 2 ≤ log 51 :=
        log_ge_of_pow 51 (by norm_num) 11 2 (by norm_num) (by norm_num)
      have e1 : log 11 ≤ log (2 * (q : ℝ) ^ 1 + 1) := log_le_log (by norm_num) (by nlinarith)
      have e2 : log 51 ≤ log (2 * (q : ℝ) ^ 2 + 1) := log_le_log (by norm_num) (by nlinarith)
      have hl11 : 0 < log (11 : ℝ) := log_pos (by norm_num)
      have hl51 : 0 < log (51 : ℝ) := log_pos (by norm_num)
      have b1 : log 2 / log (2 * (q : ℝ) ^ 1 + 1) ≤ 7 / 24 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      have b2 : log 2 / log (2 * (q : ℝ) ^ 2 + 1) ≤ 2 / 11 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
      linarith
    have htail : ∑ a ∈ Ico 3 B, fsum q S c a ≤ 0.279 := by
      calc ∑ a ∈ Ico 3 B, fsum q S c a ≤ ∑ a ∈ Ico 3 B, Vf ((5 : ℝ) ^ a) := by
            apply Finset.sum_le_sum
            intro a ha
            have ha3 := (Finset.mem_Ico.mp ha).1
            refine (fsum_V_bound htd q hq hq2 S hS c a (by omega)).trans ?_
            apply Vf_anti _ _ (one_le_pow₀ (by norm_num)) (pow_le_pow_left₀ (by norm_num) hq' a)
        _ ≤ 0.279 := tail5 B
    linarith

end Erdos10.E2.PPower
