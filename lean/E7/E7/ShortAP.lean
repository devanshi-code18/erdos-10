import E7.Digits
import Mathlib.NumberTheory.Chebyshev

/-!
# E7 / Proposition 10.40 (`prop:barriers-ap`): short progressions

Paper v23, Proposition 10.40. Let `q = 2^m`, `j ≥ 0`, `H ≤ q2^j`, `I = (n−H, n]`. An odd prime
`p ∈ I` has `n − p = qu + t` with `0 ≤ t < q`, `0 ≤ u < 2^j` and `wt(n−p) = wt(u) + wt(t)`.
(i) If every reduced class modulo `q = 2^m` contains a prime `≤ C_ε q^{1+ε}` for every fixed
`ε > 0` (a Chowla-type bound restricted to powers of two), then `f(n) = o(log n)`.
(ii) (Method limits.) If all `φ(q)` classes contained a prime in every window `(n−H, n]`,
`2X < n ≤ 3X`, then `H/φ(q) ≫ log X`; and for every large dyadic `q` and every window
`(z−H, z]` with `z − H > ½ log q` there is an empty odd class whenever
`H ≤ c q log q log₂ q log₄ q / log₃ q`.

This file: the digit identity (`ap_decomp`), (i) from the named hypothesis `ChowlaDyadic`
(`chowla_implies`), and the first half of (ii) (`windows_need`, kernel; it uses Mathlib's
Chebyshev bound `θ(x) ≤ x log 4`). The empty-class half of (ii) is in `E7/ShortAPEmpty.lean`
(from the named input `FGKMT`). `f(n) = min_{p ≤ n prime} wt(n − p)`.
-/

open Finset Real Filter

namespace E7.ShortAP

open E7.Weight

/-- **digit identity**: `qu` and `t` occupy disjoint bits -/
lemma wt_add_shift (m : ℕ) : ∀ u t : ℕ, t < 2 ^ m → wt (2 ^ m * u + t) = wt u + wt t := by
  induction m with
  | zero => intro u t ht; simp at ht; subst ht; simp [wt]
  | succ m ih =>
    intro u t ht
    have h1 : 2 ^ (m + 1) * u + t = 2 * (2 ^ m * u + t / 2) + t % 2 := by
      have := Nat.div_add_mod t 2; rw [pow_succ]; ring_nf; omega
    have ht2 : t / 2 < 2 ^ m := by rw [pow_succ] at ht; omega
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · rw [h1, h, add_zero, wt_two_mul, ih u (t / 2) ht2]
      have : t = 2 * (t / 2) := by omega
      conv_rhs => rw [this, wt_two_mul]
    · rw [h1, h, wt_two_mul_add_one, ih u (t / 2) ht2]
      have : t = 2 * (t / 2) + 1 := by omega
      conv_rhs => rw [this, wt_two_mul_add_one]
      ring

/-- **Proposition 10.40, first statement.** -/
theorem ap_decomp (m j n H p : ℕ) (hH : H ≤ 2 ^ m * 2 ^ j) (hp1 : n - H < p) (hp2 : p ≤ n) :
    ∃ u t, t < 2 ^ m ∧ u < 2 ^ j ∧ n - p = 2 ^ m * u + t ∧ wt (n - p) = wt u + wt t := by
  refine ⟨(n - p) / 2 ^ m, (n - p) % 2 ^ m, Nat.mod_lt _ (by positivity), ?_, ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : n - p < H := by omega
    calc n - p < H := this
      _ ≤ 2 ^ m * 2 ^ j := hH
      _ = 2 ^ j * 2 ^ m := by ring
  · exact (Nat.div_add_mod _ _).symm
  · conv_lhs => rw [← Nat.div_add_mod (n - p) (2 ^ m)]
    exact wt_add_shift m _ _ (Nat.mod_lt _ (by positivity))

/-- **named hypothesis** (Chowla-type bound restricted to powers of two): every reduced class
modulo `2^m` contains a prime `≤ C_ε (2^m)^{1+ε}`. -/
def ChowlaDyadic : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ m a : ℕ, Odd a →
    ∃ p, p.Prime ∧ p % 2 ^ m = a % 2 ^ m ∧ (p : ℝ) ≤ C * ((2:ℝ) ^ m) ^ (1 + ε)

/-- **Proposition 10.40 (i).** Under `ChowlaDyadic`, `f(n) = o(log n)`: for every `δ > 0`,
eventually some prime `p ≤ n` has `wt(n − p) ≤ δ log n`. -/
theorem chowla_implies (h : ChowlaDyadic) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∃ p, p.Prime ∧ p ≤ n ∧ (wt (n - p) : ℝ) ≤ δ * Real.log n := by
  set ε := δ / 4 with hε_def
  have hε : 0 < ε := by positivity
  obtain ⟨C₀, hC₀, hC⟩ := h ε hε
  set C := max C₀ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2h : 1 / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set K := Real.log C / ((1 + ε) * Real.log 2) + 3
  have hlogC : 0 ≤ Real.log C := Real.log_nonneg hC1
  -- largeness conditions on log n
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧
      (1 + ε) * Real.log 2 + Real.log C ≤ Real.log n ∧ K ≤ δ / 2 * Real.log n := by
    have h1 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      ((1 + ε) * Real.log 2 + Real.log C)
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (2 * K / δ)
    filter_upwards [h1, h2, eventually_ge_atTop 2] with n hn1 hn2 hn3
    refine ⟨hn3, hn1, ?_⟩
    simp only [Function.comp] at hn2
    rw [div_le_iff₀ hδ] at hn2; linarith
  filter_upwards [hev] with n ⟨hn2, hnlog, hnK⟩
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  -- the modulus
  set m := ⌊(Real.log n - Real.log C) / ((1 + ε) * Real.log 2)⌋₊
  have hden : 0 < (1 + ε) * Real.log 2 := by positivity
  have hm_le : (m : ℝ) * ((1 + ε) * Real.log 2) ≤ Real.log n - Real.log C := by
    have := Nat.floor_le (show 0 ≤ (Real.log n - Real.log C) / ((1 + ε) * Real.log 2) by
      apply div_nonneg _ hden.le; nlinarith)
    rwa [le_div_iff₀ hden] at this
  have hm_ge : (Real.log n - Real.log C) / ((1 + ε) * Real.log 2) - 1 < m := by
    have := Nat.lt_floor_add_one ((Real.log n - Real.log C) / ((1 + ε) * Real.log 2)); linarith
  have hm1 : 1 ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ hden]; push_cast; linarith
  -- C·(2^m)^{1+ε} ≤ n
  have hpow : C * ((2:ℝ) ^ m) ^ (1 + ε) ≤ n := by
    have e : C * ((2:ℝ) ^ m) ^ (1 + ε) = Real.exp (Real.log C + m * ((1 + ε) * Real.log 2)) := by
      rw [Real.exp_add, Real.exp_log (by linarith), ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), Real.rpow_def_of_pos (by norm_num)]
      ring_nf
    rw [e, ← Real.exp_log hn0]
    exact Real.exp_le_exp.mpr (by linarith)
  have h2m : (2:ℝ) ^ m ≤ n := by
    refine le_trans ?_ hpow
    have h1 : (2:ℝ) ^ m ≤ ((2:ℝ) ^ m) ^ (1 + ε) := by
      conv_lhs => rw [← Real.rpow_one ((2:ℝ) ^ m)]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
    nlinarith [pow_pos (show (0:ℝ) < 2 by norm_num) m]
  -- the class of n (parity-corrected)
  set a := if n % 2 = 1 then n else n - 1
  have ha_odd : Odd a := by
    simp only [a]; split_ifs with h
    · exact Nat.odd_iff.mpr h
    · exact Nat.odd_iff.mpr (by omega)
  have ha_le : a ≤ n := by simp only [a]; split_ifs <;> omega
  have hna : n - a ≤ 1 := by simp only [a]; split_ifs <;> omega
  obtain ⟨p, hp, hpa, hpC⟩ := hC m a ha_odd
  have hpC' : (p : ℝ) ≤ n := by
    refine le_trans ?_ hpow
    refine hpC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hpn : p ≤ n := by exact_mod_cast hpC'
  refine ⟨p, hp, hpn, ?_⟩
  -- n − p = 2^m·u + (n − a)
  have hmod : (n - p) % 2 ^ m = n - a := by
    have h1 : (n - p) + p ≡ (n - a) + a [MOD 2 ^ m] := by
      rw [Nat.sub_add_cancel hpn, Nat.sub_add_cancel ha_le]
    have h2 : (n - p) ≡ (n - a) [MOD 2 ^ m] := Nat.ModEq.add_right_cancel hpa h1
    rw [h2]
    apply Nat.mod_eq_of_lt
    have : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm1
    omega
  set u := (n - p) / 2 ^ m
  have hdec : n - p = 2 ^ m * u + (n - a) := by rw [← hmod]; exact (Nat.div_add_mod _ _).symm
  have hwt : wt (n - p) ≤ wt u + 1 := by
    rw [hdec, wt_add_shift m u (n - a) (by rw [← hmod]; exact Nat.mod_lt _ (by positivity))]
    have : wt (n - a) ≤ 1 := by
      interval_cases h : (n - a) <;> simp [wt]
    omega
  -- wt u ≤ log(u+1)/log 2 ≤ 1 + log n/log 2 − m
  have hu : ((u + 1 : ℕ) : ℝ) ≤ 2 * n / 2 ^ m := by
    have h1 : (u : ℝ) * 2 ^ m ≤ n := by
      have : u * 2 ^ m ≤ n - p := Nat.div_mul_le_self _ _
      have : u * 2 ^ m ≤ n := le_trans this (Nat.sub_le n p)
      exact_mod_cast this
    rw [le_div_iff₀ (by positivity)]; push_cast; nlinarith
  have hwtu : (wt u : ℝ) * Real.log 2 ≤ Real.log 2 + Real.log n - m * Real.log 2 := by
    have h1 : (2:ℝ) ^ wt u ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast two_pow_wt_le u
    have h2 := Real.log_le_log (by positivity) (h1.trans hu)
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) hn0.ne',
      Real.log_pow] at h2
    linarith
  have hwtu' : (wt u : ℝ) ≤ 1 + Real.log n / Real.log 2 - m := by
    have := (le_div_iff₀ hlog2).mpr hwtu
    have e : (Real.log 2 + Real.log n - m * Real.log 2) / Real.log 2 = 1 + Real.log n / Real.log 2 - m := by
      field_simp
    linarith
  have hfinal : (wt (n - p) : ℝ) ≤ ε / (1 + ε) * (Real.log n / Real.log 2) + K := by
    have h1 : (wt (n - p) : ℝ) ≤ wt u + 1 := by exact_mod_cast hwt
    have h2 : (m : ℝ) > (Real.log n - Real.log C) / ((1 + ε) * Real.log 2) - 1 := hm_ge
    have e : Real.log n / Real.log 2 - (Real.log n - Real.log C) / ((1 + ε) * Real.log 2) =
        ε / (1 + ε) * (Real.log n / Real.log 2) + Real.log C / ((1 + ε) * Real.log 2) := by
      field_simp; ring
    simp only [K]
    linarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))
  have hcoef : ε / (1 + ε) * (Real.log n / Real.log 2) ≤ δ / 2 * Real.log n := by
    have h1 : ε / (1 + ε) ≤ ε := div_le_self hε.le (by linarith)
    have h2 : Real.log n / Real.log 2 ≤ 2 * Real.log n := by
      rw [div_le_iff₀ hlog2]; nlinarith
    calc ε / (1 + ε) * (Real.log n / Real.log 2) ≤ ε * (2 * Real.log n) :=
          mul_le_mul h1 h2 (div_nonneg hlogn0 hlog2.le) hε.le
      _ = δ / 2 * Real.log n := by simp only [ε]; ring
  linarith

/-- Chebyshev-type upper bound: `π(N) ≤ √N + 2 log 4 · N / log N` -/
lemma pi_le (N : ℕ) (hN : 2 ≤ N) :
    (((Icc 1 N).filter Nat.Prime).card : ℝ) ≤ Real.sqrt N + 2 * Real.log 4 * N / Real.log N := by
  have hNr : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hlogN : 0 < Real.log N := Real.log_pos (by linarith)
  set A := (Icc 1 N : Finset ℕ).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) ≤ Real.sqrt N)
  set B := (Icc 1 N : Finset ℕ).filter (fun p : ℕ => p.Prime ∧ Real.sqrt N < (p : ℝ))
  have hsplit : (Icc 1 N).filter Nat.Prime ⊆ A ∪ B := by
    intro p hp
    simp only [mem_filter] at hp
    simp only [A, B, mem_union, mem_filter]
    rcases le_or_gt (p : ℝ) (Real.sqrt N) with h | h
    · left; exact ⟨hp.1, hp.2, h⟩
    · right; exact ⟨hp.1, hp.2, h⟩
  have hA : (A.card : ℝ) ≤ Real.sqrt N := by
    have hsub : A ⊆ Icc 1 ⌊Real.sqrt N⌋₊ := by
      intro p hp
      simp only [A, mem_filter, mem_Icc] at hp
      simp only [mem_Icc]
      exact ⟨hp.1.1, Nat.le_floor hp.2.2⟩
    have := card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at this
    calc (A.card : ℝ) ≤ ⌊Real.sqrt N⌋₊ := by exact_mod_cast this
      _ ≤ Real.sqrt N := Nat.floor_le (Real.sqrt_nonneg _)
  have hB : (B.card : ℝ) * (Real.log N / 2) ≤ Real.log 4 * N := by
    have h1 : (B.card : ℝ) * (Real.log N / 2) ≤ ∑ p ∈ B, Real.log p := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply sum_le_sum
      intro p hp
      simp only [B, mem_filter] at hp
      have hsq : Real.log N / 2 = Real.log (Real.sqrt N) := by
        rw [Real.log_sqrt (by linarith)]
      rw [hsq]
      exact Real.log_le_log (Real.sqrt_pos.mpr (by linarith)) hp.2.2.le
    have h2 : ∑ p ∈ B, Real.log p ≤ Chebyshev.theta N := by
      unfold Chebyshev.theta
      rw [Nat.floor_natCast]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        simp only [B, mem_filter, mem_Icc] at hp
        simp only [mem_filter, mem_Ioc]
        exact ⟨⟨by omega, hp.1.2⟩, hp.2.1⟩
      · intro p hp _
        simp only [mem_filter, mem_Ioc] at hp
        exact Real.log_nonneg (by exact_mod_cast hp.1.1)
    have h3 := Chebyshev.theta_le_log4_mul_x (show (0:ℝ) ≤ N by linarith)
    linarith
  have hB' : (B.card : ℝ) ≤ 2 * Real.log 4 * N / Real.log N := by
    rw [le_div_iff₀ hlogN]; linarith
  have := card_le_card hsplit
  have h2 := card_union_le A B
  have : (((Icc 1 N).filter Nat.Prime).card : ℝ) ≤ A.card + B.card := by exact_mod_cast this.trans h2
  linarith

lemma card_odd_lt (m : ℕ) (hm : 1 ≤ m) : ((range (2 ^ m)).filter Odd).card = 2 ^ (m - 1) := by
  have h2 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ']; congr 1; omega
  rw [h2]
  have : (range (2 * 2 ^ (m - 1))).filter Odd = (range (2 ^ (m - 1))).image (fun i => 2 * i + 1) := by
    ext a
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨ha, ⟨i, rfl⟩⟩; exact ⟨i, by omega, rfl⟩
    · rintro ⟨i, hi, rfl⟩; exact ⟨by omega, ⟨i, rfl⟩⟩
  rw [this, card_image_of_injective _ (fun x y h => by omega), card_range]

/-- **Proposition 10.40 (ii), first half.** If every odd class modulo `q = 2^m` contains a prime
in every window `(n − H, n]`, `2X < n ≤ 3X`, then `H/φ(q) ≥ c log X` (`φ(2^m) = 2^{m−1}`). -/
theorem windows_need : ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X → ∀ m H : ℕ, 1 ≤ m →
    (∀ n ∈ Ioc (2 * X) (3 * X), ∀ a ∈ (range (2 ^ m)).filter Odd,
      ∃ p, p.Prime ∧ p % 2 ^ m = a ∧ n - H < p ∧ p ≤ n) →
    c * Real.log X ≤ (H : ℝ) / 2 ^ (m - 1) := by
  set c₁ := 6 * Real.log 4 + 1
  have hl4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨1 / c₁, by positivity, 2401, fun X hX m H hm hyp => ?_⟩
  have hXr : (2401:ℝ) ≤ X := by exact_mod_cast hX
  have hX0 : (0:ℝ) < X := by linarith
  have hlogX : 0 < Real.log X := Real.log_pos (by linarith)
  -- π(3X) ≤ c₁ X / log X
  have hpi : (((Icc 1 (3 * X)).filter Nat.Prime).card : ℝ) ≤ c₁ * X / Real.log X := by
    have h1 := pi_le (3 * X) (by omega)
    push_cast at h1
    have h2 : 2 * Real.log 4 * (3 * X) / Real.log (3 * X) ≤ 6 * Real.log 4 * X / Real.log X := by
      rw [div_le_div_iff₀ (Real.log_pos (by linarith)) hlogX]
      have : Real.log X ≤ Real.log (3 * X) := Real.log_le_log hX0 (by linarith)
      calc 2 * Real.log 4 * (3 * X) * Real.log X = 6 * Real.log 4 * X * Real.log X := by ring
        _ ≤ 6 * Real.log 4 * X * Real.log (3 * X) := mul_le_mul_of_nonneg_left this (by positivity)
    have h3 : Real.sqrt (3 * X) ≤ X / Real.log X := by
      rw [le_div_iff₀ hlogX]
      have hl := Real.log_le_rpow_div hX0.le (show (0:ℝ) < 1/4 by norm_num)
      have hq : (X : ℝ) ^ ((1:ℝ)/4) ≥ 4 * Real.sqrt 3 := by
        have h43 : 4 * Real.sqrt 3 ≤ 7 := by
          have : Real.sqrt 3 ≤ 7/4 := by
            rw [Real.sqrt_le_left (by norm_num)]; norm_num
          linarith
        have : (7:ℝ) ≤ (X : ℝ) ^ ((1:ℝ)/4) := by
          have : (2401:ℝ) ^ ((1:ℝ)/4) = 7 := by
            rw [show (2401:ℝ) = 7 ^ (4:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          rw [← this]; exact Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)
        linarith
      have hsq : Real.sqrt (3 * X) = Real.sqrt 3 * (X : ℝ) ^ ((1:ℝ)/4) * (X : ℝ) ^ ((1:ℝ)/4) := by
        rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X : ℝ), mul_assoc, ← Real.rpow_add hX0]
        norm_num
      have hX34 : (X : ℝ) = (X : ℝ) ^ ((1:ℝ)/4) * (X : ℝ) ^ ((1:ℝ)/4) * (X : ℝ) ^ ((1:ℝ)/4) * (X : ℝ) ^ ((1:ℝ)/4) := by
        rw [← Real.rpow_add hX0, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
      rw [hsq]
      have hq0 : 0 < (X : ℝ) ^ ((1:ℝ)/4) := by positivity
      have hs3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
      have hl' : Real.log X ≤ 4 * (X : ℝ) ^ ((1:ℝ)/4) := by
        have : (X : ℝ) ^ ((1:ℝ)/4) / (1/4) = 4 * (X : ℝ) ^ ((1:ℝ)/4) := by ring
        linarith
      set w := (X : ℝ) ^ ((1:ℝ)/4)
      calc Real.sqrt 3 * w * w * Real.log X ≤ Real.sqrt 3 * w * w * (4 * w) :=
            mul_le_mul_of_nonneg_left hl' (by positivity)
        _ = (4 * Real.sqrt 3) * w * w * w := by ring
        _ ≤ w * w * w * w := by
            have := mul_le_mul_of_nonneg_right hq (show 0 ≤ w * w * w by positivity)
            nlinarith
        _ = X := hX34.symm
    simp only [c₁]
    have : (6 * Real.log 4 + 1) * X / Real.log X = 6 * Real.log 4 * X / Real.log X + X / Real.log X := by
      ring
    linarith
  -- double counting
  set S := (Ioc (2 * X) (3 * X)) ×ˢ ((range (2 ^ m)).filter Odd)
  have hS : S.card = X * 2 ^ (m - 1) := by
    simp only [S, card_product, card_odd_lt m hm, Nat.card_Ioc]; congr 1; omega
  choose! P hP using hyp
  set T := ((Icc 1 (3 * X)).filter Nat.Prime) ×ˢ range H
  have hinj : S.card ≤ T.card := by
    apply card_le_card_of_injOn (fun x => (P x.1 x.2, x.1 - P x.1 x.2))
    · intro x hx
      rw [mem_coe, mem_product] at hx
      obtain ⟨hp, hpa, hp1, hp2⟩ := hP x.1 hx.1 x.2 hx.2
      rw [mem_coe, mem_product, mem_filter, mem_Icc, mem_range]
      simp only [mem_Ioc] at hx
      dsimp only
      exact ⟨⟨⟨hp.one_lt.le, by omega⟩, hp⟩, by omega⟩
    · intro x hx y hy hxy
      rw [mem_coe, mem_product] at hx hy
      obtain ⟨_, hpa, _, hp2⟩ := hP x.1 hx.1 x.2 hx.2
      obtain ⟨_, hpa', _, hp2'⟩ := hP y.1 hy.1 y.2 hy.2
      simp only [Prod.mk.injEq] at hxy
      have h1 : x.1 = y.1 := by omega
      have h2 : x.2 = y.2 := by rw [← hpa, ← hpa', hxy.1]
      exact Prod.ext h1 h2
  rw [hS, card_product, card_range] at hinj
  have hineq : (X : ℝ) * 2 ^ (m - 1) ≤ (((Icc 1 (3 * X)).filter Nat.Prime).card : ℝ) * H := by
    exact_mod_cast hinj
  have h2m : (0:ℝ) < 2 ^ (m - 1) := by positivity
  rw [le_div_iff₀ h2m]
  have hH0 : (0:ℝ) ≤ H := Nat.cast_nonneg H
  have : (X : ℝ) * 2 ^ (m - 1) ≤ c₁ * X / Real.log X * H :=
    hineq.trans (mul_le_mul_of_nonneg_right hpi hH0)
  rw [div_mul_eq_mul_div, le_div_iff₀ hlogX] at this
  have e : 1 / c₁ * Real.log X * 2 ^ (m - 1) = (X * 2 ^ (m - 1) * Real.log X) / (c₁ * X) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  nlinarith

end E7.ShortAP
