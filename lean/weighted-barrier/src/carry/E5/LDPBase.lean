import E5.Defs

/-!
# Corollary 6.15 (large deviations of the digit sum of primes): analytic and counting lemmas

* `hoeffding_bernoulli`: `log(1 − λ + λe^η) ≤ λη + η²/8` for `λ ∈ [0,1]`, all real `η`.
* `tilt_q_bound`: `λe^η/(1 − λ + λe^η) ≤ λ + η/4` for `η ≥ 0` (and `≥ λ + η/4` for `η ≤ 0`).
* `sum_pow_s2`: `Σ_{n<2^L} z^{s₂(n)} = (1+z)^L`.
-/

namespace E5

open Real Finset

/-! ## The Bernoulli log-MGF -/

/-- `u(η) = λe^η/(1−λ+λe^η)` -/
noncomputable def uq (l η : ℝ) : ℝ := l * exp η / (1 - l + l * exp η)

lemma uq_zero (l : ℝ) : uq l 0 = l := by simp [uq]

section bern

variable {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1)
include hl0 hl1

lemma bern_pos (η : ℝ) : 0 < 1 - l + l * exp η := by
  have := exp_pos η
  rcases eq_or_lt_of_le hl1 with h | h
  · subst h; simp [this]
  · nlinarith


/-- `φ(η) = λ + η/4 − u(η)` is monotone (its derivative `1/4 − λ(1−λ)e^η/(1−λ+λe^η)²` is `≥ 0`) -/
lemma phi_mono : Monotone (fun η => l + η / 4 - uq l η) := by
  have hpos := bern_pos hl0 hl1
  have hd : ∀ η, HasDerivAt (fun η => l + η / 4 - uq l η)
      (1 / 4 - l * (1 - l) * exp η / (1 - l + l * exp η) ^ 2) η := by
    intro η
    have h1 : HasDerivAt (fun η => l * exp η) (l * exp η) η := (hasDerivAt_exp η).const_mul l
    have h2 : HasDerivAt (fun η => 1 - l + l * exp η) (l * exp η) η := h1.const_add (1 - l)
    have h3 : HasDerivAt (fun x => uq l x) _ η := h1.div h2 (hpos η).ne'
    have h4 : HasDerivAt (fun η => l + η / 4) (1 / 4) η := by
      have := ((hasDerivAt_id η).div_const 4).const_add l
      simpa using this
    convert h4.sub h3 using 1
    have := (hpos η).ne'
    field_simp
    ring
  apply monotone_of_deriv_nonneg (fun η => (hd η).differentiableAt)
  intro η
  rw [(hd η).deriv]
  have hp := hpos η
  have he := exp_pos η
  rw [sub_nonneg, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg (1 - l - l * exp η), mul_nonneg hl0 (sub_nonneg.2 hl1)]


lemma tilt_q_bound (η : ℝ) (hη : 0 ≤ η) : uq l η ≤ l + η / 4 := by
  have := phi_mono hl0 hl1 hη
  simp only at this
  rw [uq_zero] at this
  linarith

lemma tilt_q_bound' (η : ℝ) (hη : η ≤ 0) : l + η / 4 ≤ uq l η := by
  have := phi_mono hl0 hl1 hη
  simp only at this
  rw [uq_zero] at this
  linarith

/-- **Hoeffding's lemma for a Bernoulli variable.** -/
theorem hoeffding_bernoulli (η : ℝ) : log (1 - l + l * exp η) ≤ l * η + η ^ 2 / 8 := by
  have hpos := bern_pos hl0 hl1
  let ψ : ℝ → ℝ := fun η => l * η + η ^ 2 / 8 - log (1 - l + l * exp η)
  have hd : ∀ η, HasDerivAt ψ (l + η / 4 - uq l η) η := by
    intro η
    have h1 : HasDerivAt (fun η => 1 - l + l * exp η) (l * exp η) η :=
      ((hasDerivAt_exp η).const_mul l).const_add (1 - l)
    have h2 := h1.log (hpos η).ne'
    have h3 : HasDerivAt (fun η => l * η + η ^ 2 / 8) (l + η / 4) η := by
      have := ((hasDerivAt_id η).const_mul l).add ((hasDerivAt_pow 2 η).div_const 8)
      convert this using 1
      · funext x; simp
      · simp; ring
    convert h3.sub h2 using 1
    simp [uq]
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  have hdiff : Differentiable ℝ ψ := fun η => (hd η).differentiableAt
  -- ψ' ≥ 0 on [0,∞) and ≤ 0 on (−∞,0]
  have key : 0 ≤ ψ η := by
    rcases le_total 0 η with h | h
    · have hm : MonotoneOn ψ (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0) hdiff.continuous.continuousOn
          hdiff.differentiableOn
        intro x hx
        rw [interior_Ici] at hx
        rw [(hd x).deriv]
        have := phi_mono hl0 hl1 (le_of_lt (Set.mem_Ioi.1 hx))
        simp only at this
        rw [uq_zero] at this
        linarith
      have := hm (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h) h
      linarith
    · have hm : AntitoneOn ψ (Set.Iic 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Iic 0) hdiff.continuous.continuousOn
          hdiff.differentiableOn
        intro x hx
        rw [interior_Iic] at hx
        rw [(hd x).deriv]
        have := phi_mono hl0 hl1 (le_of_lt (Set.mem_Iio.1 hx))
        simp only at this
        rw [uq_zero] at this
        linarith
      have := hm (Set.mem_Iic.2 h) (Set.mem_Iic.2 le_rfl) h
      linarith
  simp only [ψ] at key
  linarith

end bern

/-! ## Binary digit sums -/

/-- the number of ones in the binary expansion -/
def s2 (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma s2_two_mul_add (m d : ℕ) (hd : d < 2) : s2 (2 * m + d) = d + s2 m := by
  rcases Nat.eq_zero_or_pos (2 * m + d) with h | h
  · have hm : m = 0 := by omega
    have hd0 : d = 0 := by omega
    subst hm hd0; simp [s2]
  · unfold s2
    rw [Nat.digits_def' (by norm_num) h]
    simp only [List.sum_cons]
    have e1 : (2 * m + d) % 2 = d := by omega
    have e2 : (2 * m + d) / 2 = m := by omega
    rw [e1, e2]

lemma s2_le_log (n L : ℕ) (hn : n < 2 ^ L) : s2 n ≤ L := by
  induction L generalizing n with
  | zero => have : n = 0 := by simpa using hn
            subst this; simp [s2]
  | succ L ih =>
    have h := Nat.div_add_mod n 2
    have h1 : n / 2 < 2 ^ L := by rw [pow_succ] at hn; omega
    have := s2_two_mul_add (n / 2) (n % 2) (Nat.mod_lt _ (by norm_num))
    rw [h] at this
    have := ih (n / 2) h1
    have : n % 2 ≤ 1 := by omega
    omega

/-- `Σ_{n<2^L} z^{s₂(n)} = (1+z)^L` -/
theorem sum_pow_s2 (z : ℝ) (L : ℕ) : ∑ n ∈ range (2 ^ L), z ^ s2 n = (1 + z) ^ L := by
  induction L with
  | zero => simp [s2]
  | succ L ih =>
    rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring, sum_range_two_mul, ← sum_add_distrib, pow_succ, ← ih,
      sum_mul]
    apply sum_congr rfl; intro m _
    have e0 := s2_two_mul_add m 0 (by norm_num)
    have e1 := s2_two_mul_add m 1 (by norm_num)
    simp only [add_zero] at e0
    rw [e0, e1]; ring

end E5
