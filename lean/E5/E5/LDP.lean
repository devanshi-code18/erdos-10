import E5.LDPBase

/-!
# Corollary 6.15: large deviations of the binary digit sum of primes, from Theorem 6.14

Named hypothesis `TiltPNT qlo qhi` = Theorem 6.14 for real tilts on the window `[qlo, qhi]`:
for every `A > 0` there is `C` with
`|Σ_{p<2^L} (log p) z^{s₂(p)} − (2z/(1+z))(1+z)^L| ≤ C L^{−A} (2z/(1+z))(1+z)^L`
for all `L ≥ 1` and all real `z > 0` with `q = z/(1+z) ∈ [qlo, qhi]`.
-/

namespace E5

open Real Finset

/-- `Σ_{p<2^L} (log p) z^{s₂(p)}` -/
noncomputable def tiltSum (L : ℕ) (z : ℝ) : ℝ :=
  ∑ p ∈ (range (2 ^ L)).filter Nat.Prime, Real.log p * z ^ s2 p

/-- `(2z/(1+z))(1+z)^L` -/
noncomputable def mainT (L : ℕ) (z : ℝ) : ℝ := 2 * z / (1 + z) * (1 + z) ^ L

/-- **Theorem 6.14 for real tilts on `[qlo, qhi]`** (named hypothesis; uniform in `q`). -/
def TiltPNT (qlo qhi : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ C : ℝ, ∀ L : ℕ, 1 ≤ L → ∀ z : ℝ, 0 < z → qlo ≤ z / (1 + z) → z / (1 + z) ≤ qhi →
    |tiltSum L z - mainT L z| ≤ C * (L : ℝ) ^ (-A) * mainT L z

/-- the primes below `2^L` -/
def primesBelow (L : ℕ) : Finset ℕ := (range (2 ^ L)).filter Nat.Prime

/-- `#{p < 2^L : s₂(p) ≥ λL}` -/
noncomputable def countGe (L : ℕ) (lam : ℝ) : ℕ := ((primesBelow L).filter (fun p => lam * L ≤ (s2 p : ℝ))).card

/-- `#{p < 2^L : s₂(p) ≤ λL}` -/
noncomputable def countLe (L : ℕ) (lam : ℝ) : ℕ := ((primesBelow L).filter (fun p => (s2 p : ℝ) ≤ lam * L)).card

/-- binary entropy in bits -/
noncomputable def H2 (x : ℝ) : ℝ := binEntropy x / Real.log 2

/-! ## Entropy identity -/

lemma log_tilt_identity {l : ℝ} (h0 : 0 < l) (h1 : l < 1) :
    Real.log (1 + l / (1 - l)) - l * Real.log (l / (1 - l)) = binEntropy l := by
  have h1' : 0 < 1 - l := by linarith
  have e1 : 1 + l / (1 - l) = (1 - l)⁻¹ := by field_simp; ring
  rw [e1, Real.log_div h0.ne' h1'.ne', binEntropy]
  simp only [Real.log_inv]
  ring

/-! ## Chernoff upper bounds (all integers) -/

theorem chernoff_ge (L : ℕ) {l : ℝ} (hl : 1 / 2 ≤ l) (hl1 : l < 1) :
    (countGe L l : ℝ) ≤ Real.exp (L * binEntropy l) := by
  have h0 : 0 < l := by linarith
  have h1' : 0 < 1 - l := by linarith
  set z := l / (1 - l) with hz
  have hz1 : 1 ≤ z := by rw [hz, le_div_iff₀ h1']; linarith
  have hz0 : 0 < z := by linarith
  -- count ≤ Σ_n z^{s(n) − lL}
  have step : (countGe L l : ℝ) ≤ ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) := by
    unfold countGe primesBelow
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ x ∈ (filter (fun p => l * L ≤ (s2 p : ℝ)) (filter Nat.Prime (range (2 ^ L)))), ((1 : ℕ) : ℝ)
        ≤ ∑ x ∈ (filter (fun p => l * L ≤ (s2 p : ℝ)) (filter Nat.Prime (range (2 ^ L)))),
            z ^ ((s2 x : ℝ) - l * L) := by
          apply sum_le_sum; intro n hn
          simp only [mem_filter] at hn
          push_cast
          exact Real.one_le_rpow hz1 (by linarith [hn.2])
      _ ≤ ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_filter] at hn; exact hn.1.1
          · intro n _ _; positivity
  have heq : ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) = z ^ (-(l * L)) * (1 + z) ^ L := by
    rw [← sum_pow_s2, mul_sum]
    apply sum_congr rfl; intro n _
    rw [sub_eq_add_neg, Real.rpow_add hz0, Real.rpow_natCast, mul_comm]
  rw [heq] at step
  refine step.trans (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : 0 < z ^ (-(l * L)) * (1 + z) ^ L), Real.log_mul (by positivity)
    (by positivity), Real.log_rpow hz0, Real.log_pow]
  congr 1
  rw [← log_tilt_identity h0 hl1]
  ring

theorem chernoff_le (L : ℕ) {l : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) :
    (countLe L l : ℝ) ≤ Real.exp (L * binEntropy l) := by
  have hl1 : l < 1 := by linarith
  have h1' : 0 < 1 - l := by linarith
  set z := l / (1 - l) with hz
  have hz1 : z ≤ 1 := by rw [hz, div_le_one h1']; linarith
  have hz0 : 0 < z := by positivity
  have step : (countLe L l : ℝ) ≤ ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) := by
    unfold countLe primesBelow
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    calc ∑ x ∈ (filter (fun p => (s2 p : ℝ) ≤ l * L) (filter Nat.Prime (range (2 ^ L)))), ((1 : ℕ) : ℝ)
        ≤ ∑ x ∈ (filter (fun p => (s2 p : ℝ) ≤ l * L) (filter Nat.Prime (range (2 ^ L)))),
            z ^ ((s2 x : ℝ) - l * L) := by
          apply sum_le_sum; intro n hn
          simp only [mem_filter] at hn
          push_cast
          exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hz0 hz1 (by linarith [hn.2])
      _ ≤ ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro n hn; simp only [mem_filter] at hn; exact hn.1.1
          · intro n _ _; positivity
  have heq : ∑ n ∈ range (2 ^ L), z ^ ((s2 n : ℝ) - l * L) = z ^ (-(l * L)) * (1 + z) ^ L := by
    rw [← sum_pow_s2, mul_sum]
    apply sum_congr rfl; intro n _
    rw [sub_eq_add_neg, Real.rpow_add hz0, Real.rpow_natCast, mul_comm]
  rw [heq] at step
  refine step.trans (le_of_eq ?_)
  rw [← Real.exp_log (by positivity : 0 < z ^ (-(l * L)) * (1 + z) ^ L), Real.log_mul (by positivity)
    (by positivity), Real.log_rpow hz0, Real.log_pow]
  congr 1
  rw [← log_tilt_identity hl0 hl1]
  ring

end E5
