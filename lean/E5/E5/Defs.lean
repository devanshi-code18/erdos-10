import E5.Taylor

/-!
# The tilted digit factor `g_q` and the transfer sums `B_b`

Paper (Theorem 6.14, step (i)): `g(t) = (1−q) + q·e(t)`, `e(t) = exp(2πit)`, and
`B_b(v) = Σ_{k mod 2^b} Π_{i=1}^{b} |g((k+v)/2^i)|`. We allow a weight exponent `p > 0`
(`|g|^p`; the paper's Theorem A′ uses `p = 1`), so that the same machinery serves other variants.

* `normSq_g`: `|g(t)|² = 1 − 4q(1−q) sin²(πt)`.
* `Bsum_succ`: the transfer-operator recursion
  `B_{b+1}(v) = |g(v/2)|^p B_b(v/2) + |g((1+v)/2)|^p B_b((1+v)/2)`.
* `Bsum_mono_q`: as `|q − 1/2|` grows, `4q(1−q)` decreases, so `|g_q|` increases pointwise and
  `B_b` increases: a bound at the endpoint `q₁ ≥ 1/2` covers every `q ∈ [1 − q₁, q₁]`.
-/

namespace E5

open Real Complex Finset

/-- `g_q(t) = (1 − q) + q·e(t)` -/
noncomputable def g (q t : ℝ) : ℂ := ((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp (2 * π * Complex.I * t)

lemma exp_two_pi (t : ℝ) :
    Complex.exp (2 * π * Complex.I * t) = (Real.cos (2 * π * t) : ℂ) + (Real.sin (2 * π * t) : ℂ) * Complex.I := by
  rw [show (2 * π * Complex.I * t : ℂ) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- `|g(t)|² = 1 − 4q(1−q) sin²(πt)` -/
theorem normSq_g (q t : ℝ) : ‖g q t‖ ^ 2 = 1 - 4 * q * (1 - q) * Real.sin (π * t) ^ 2 := by
  rw [Complex.sq_norm, g, exp_two_pi, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im]
  have h2 : Real.cos (2 * π * t) = 1 - 2 * Real.sin (π * t) ^ 2 := by
    rw [show 2 * π * t = 2 * (π * t) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  have h4 := Real.sin_sq_add_cos_sq (2 * π * t)
  simp only [mul_zero, zero_mul, sub_zero, add_zero, zero_add, mul_one]
  linear_combination q ^ 2 * h4 + 2 * q * (1 - q) * h2

lemma g_add_nat (q t : ℝ) (k : ℕ) : g q (t + k) = g q t := by
  unfold g
  congr 2
  rw [show (2 * π * Complex.I * ((t + k : ℝ) : ℂ)) = 2 * π * Complex.I * t + k * (2 * π * Complex.I) by
    push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

/-- `B_b(v) = Σ_{k < 2^b} Π_{i=1}^{b} |g((k+v)/2^i)|^p` -/
noncomputable def Bsum (q p : ℝ) (b : ℕ) (v : ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ b), ∏ i ∈ range b, ‖g q ((k + v) / 2 ^ (i + 1))‖ ^ p

lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ∑ k ∈ range (2 * n), f k = ∑ k ∈ range n, f (2 * k) + ∑ k ∈ range n, f (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    abel

lemma arg_eq (k : ℕ) (c v : ℝ) (i : ℕ) :
    ((2 * k : ℝ) + c + v) / 2 ^ (i + 1 + 1) = ((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1) := by
  rw [pow_succ]; field_simp; ring

lemma prod_split (q p : ℝ) (b k : ℕ) (c v x : ℝ) (hx : x = 2 * k + c + v) :
    ∏ i ∈ range (b + 1), ‖g q (x / 2 ^ (i + 1))‖ ^ p =
      (∏ i ∈ range b, ‖g q (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1))‖ ^ p) * ‖g q ((c + v) / 2)‖ ^ p := by
  subst hx
  rw [prod_range_succ']
  have h0 : ((2 * k : ℝ) + c + v) / 2 ^ (0 + 1) = (c + v) / 2 + k := by ring
  rw [h0, g_add_nat q ((c + v) / 2) k]
  have hp : ∏ i ∈ range b, ‖g q ((2 * (k : ℝ) + c + v) / 2 ^ (i + 1 + 1))‖ ^ p =
      ∏ i ∈ range b, ‖g q (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1))‖ ^ p :=
    prod_congr rfl (fun i _ => by rw [arg_eq])
  rw [hp]

/-- **Transfer-operator recursion.** -/
theorem Bsum_succ (q p : ℝ) (b : ℕ) (v : ℝ) :
    Bsum q p (b + 1) v = ‖g q (v / 2)‖ ^ p * Bsum q p b (v / 2) +
      ‖g q ((1 + v) / 2)‖ ^ p * Bsum q p b ((1 + v) / 2) := by
  unfold Bsum
  rw [show 2 ^ (b + 1) = 2 * 2 ^ b by ring, sum_range_two_mul, mul_sum, mul_sum]
  congr 1
  · apply sum_congr rfl; intro k _
    rw [prod_split q p b k 0 v _ (by push_cast; ring), zero_add, mul_comm]
  · apply sum_congr rfl; intro k _
    rw [prod_split q p b k 1 v _ (by push_cast; ring), mul_comm]

/-- with `p = 1` the weight is `|g|` itself -/
lemma Bsum_one (q : ℝ) (b : ℕ) (v : ℝ) :
    Bsum q 1 b v = ∑ k ∈ Finset.range (2 ^ b), ∏ i ∈ Finset.range b, ‖g q ((k + v) / 2 ^ (i + 1))‖ := by
  simp [Bsum, Real.rpow_one]

lemma Bsum_zero (q p v : ℝ) : Bsum q p 0 v = 1 := by simp [Bsum]

lemma Bsum_nonneg (q p : ℝ) (b : ℕ) (v : ℝ) : 0 ≤ Bsum q p b v := by
  unfold Bsum
  apply sum_nonneg; intro k _; apply prod_nonneg; intro i _
  exact Real.rpow_nonneg (norm_nonneg _) _

/-- monotonicity of `|g_q|` in `4q(1−q)` -/
lemma norm_g_le (q q₁ t : ℝ) (h : q₁ * (1 - q₁) ≤ q * (1 - q)) : ‖g q t‖ ≤ ‖g q₁ t‖ := by
  have h1 := normSq_g q t
  have h2 := normSq_g q₁ t
  have hs : 0 ≤ Real.sin (π * t) ^ 2 := sq_nonneg _
  have : ‖g q t‖ ^ 2 ≤ ‖g q₁ t‖ ^ 2 := by rw [h1, h2]; nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

/-- **Monotonicity in `|q − 1/2|`.** For `q₁ ≥ 1/2` and `q ∈ [1 − q₁, q₁]`, `B_b` at `q` is at most
`B_b` at `q₁`. -/
theorem Bsum_mono_q {q q₁ p : ℝ} (hp : 0 ≤ p) (hq₁ : 1 / 2 ≤ q₁) (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁)
    (b : ℕ) (v : ℝ) : Bsum q p b v ≤ Bsum q₁ p b v := by
  have hc : q₁ * (1 - q₁) ≤ q * (1 - q) := by nlinarith
  unfold Bsum
  apply sum_le_sum; intro k _
  apply Finset.prod_le_prod₀
  · intro i _; exact Real.rpow_nonneg (norm_nonneg _) _
  · intro i _; exact Real.rpow_le_rpow (norm_nonneg _) (norm_g_le q q₁ _ hc) hp

end E5
