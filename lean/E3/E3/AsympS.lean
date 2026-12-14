import E3.MainS

/-!
# Theorem S: asymptotic estimates and the final statement
-/

namespace E3

open Finset Real

/-- Mertens' theorem on a prime interval `(y, H]`. -/
lemma msum_le (B Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x →
      |(∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p) - Real.log (Real.log x) - B|
        ≤ Cm / Real.log x)
    (H : ℕ) (y : ℝ) (hy : 2 ≤ y) (hyH : y ≤ H) :
    ∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ)), (1 : ℝ) / p
      ≤ Real.log (Real.log H) - Real.log (Real.log y) + Cm / Real.log H + Cm / Real.log y := by
  have hH2 : (2 : ℝ) ≤ H := le_trans hy hyH
  have h1 := hM H hH2
  have h2 := hM y hy
  rw [Nat.floor_natCast] at h1
  have hsplit : (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
      = (range (H + 1)).filter Nat.Prime \ (range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range, mem_sdiff, not_and]
    constructor
    · rintro ⟨hp, hpp, hpy⟩
      refine ⟨⟨hp, hpp⟩, fun h _ => ?_⟩
      have : (p : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast (Nat.lt_succ_iff.1 h)
      have := Nat.floor_le (show 0 ≤ y by linarith)
      linarith
    · rintro ⟨⟨hp, hpp⟩, hn⟩
      refine ⟨hp, hpp, ?_⟩
      by_contra hle
      push_neg at hle
      exact hn (Nat.lt_succ_iff.2 (Nat.le_floor hle)) hpp
  have hsub : (range (⌊y⌋₊ + 1)).filter Nat.Prime ⊆ (range (H + 1)).filter Nat.Prime := by
    intro p hp
    simp only [mem_filter, mem_range] at hp ⊢
    refine ⟨?_, hp.2⟩
    have : ⌊y⌋₊ ≤ H := Nat.floor_le_of_le hyH
    omega
  rw [hsplit, Finset.sum_sdiff_eq_sub hsub]
  have a1 := (abs_le.1 h1).2
  have a2 := (abs_le.1 h2).1
  linarith

/-- `x^a = exp(a log x)` for `x > 0`. -/
lemma rpow_eq_exp_log {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a = Real.exp (a * Real.log x) := by
  rw [Real.rpow_def_of_pos hx, mul_comm]

/-- If `log H ≥ 100` and `c ≤ 1/2` then `(log H)^c ≤ (log H)/10`. -/
lemma logpow_le (l c : ℝ) (hl : 100 ≤ l) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) : l ^ c ≤ l / 10 := by
  have hl1 : 1 ≤ l := by linarith
  have h1 : l ^ c ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hl1 hc
  have h2 : (10 : ℝ) ≤ l ^ (1 / 2 : ℝ) := by
    rw [show (10 : ℝ) = 100 ^ (1 / 2 : ℝ) by
      rw [show (100 : ℝ) = 10 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact Real.rpow_le_rpow (by norm_num) hl (by norm_num)
  have h3 : l ^ (1 / 2 : ℝ) * l ^ (1 / 2 : ℝ) = l := by
    rw [← Real.rpow_add (by linarith)]; norm_num
  have h4 : 0 < l ^ (1 / 2 : ℝ) := by positivity
  nlinarith

/-- `Q ≤ H^{1/10}` when `log Q ≤ (log H)^c`, `log H ≥ 100`, `c ≤ 1/2`. -/
lemma Q_le_rpow {H Q : ℝ} {c : ℝ} (hH : 0 < H) (hQ : 0 < Q) (hlog : Real.log Q ≤ Real.log H ^ c)
    (hl : 100 ≤ Real.log H) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 2) : Q ≤ H ^ (1 / 10 : ℝ) := by
  have := logpow_le (Real.log H) c hl hc0 hc
  rw [rpow_eq_exp_log hH, ← Real.exp_log hQ]
  apply Real.exp_le_exp.2
  linarith

lemma log_inv_095 : Real.log (1 / (1 - 1 / 20 : ℝ)) ≤ 1 / 19 := by
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 / (1 - 1 / 20) by norm_num)
  norm_num at this ⊢; linarith

end E3
