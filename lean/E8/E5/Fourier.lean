import E5.LDP4

/-!
# Theorem 6.14 (A′), Step 0 and the finite Fourier identities

* `wq q L n = (2q)^{s₂(n)} (2(1−q))^{L−s₂(n)}` (paper: `w_q(n) = Π_{j<L} (2q)^{n_j}(2(1−q))^{1−n_j}`).
* `what q L θ = Π_{j<L} g_q(2^j θ)` and `fourier_w`: `Σ_{n<2^L} w(n) e(nθ) = 2^L·ŵ(θ)`.
* `step0`: `Σ_{h<2^L} |ŵ(h/2^L)| = B_L(0)` (so `≤ C 2^{r* L}` by the certificates).
-/

namespace E5

open Real Complex Finset

/-- `e(t) = exp(2πit)` -/
noncomputable def ee (t : ℝ) : ℂ := Complex.exp (2 * π * Complex.I * t)

lemma ee_add (s t : ℝ) : ee (s + t) = ee s * ee t := by
  unfold ee; push_cast; rw [← Complex.exp_add]; ring_nf

lemma ee_zero : ee 0 = 1 := by simp [ee]

lemma ee_nat (k : ℕ) : ee k = 1 := by
  unfold ee
  rw [show (2 * π * Complex.I * ((k : ℝ) : ℂ)) = k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I]

lemma ee_int (k : ℤ) : ee k = 1 := by
  unfold ee
  rw [show (2 * π * Complex.I * ((k : ℝ) : ℂ)) = k * (2 * π * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

lemma norm_ee (t : ℝ) : ‖ee t‖ = 1 := by
  unfold ee
  rw [show (2 * π * Complex.I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma g_eq_ee (q t : ℝ) : g q t = ((1 - q : ℝ) : ℂ) + (q : ℂ) * ee t := rfl

/-- the digit weight -/
noncomputable def wq (q : ℝ) (L n : ℕ) : ℝ := (2 * q) ^ s2 n * (2 * (1 - q)) ^ (L - s2 n)

/-- `ŵ(θ) = Π_{j<L} g(2^j θ)` -/
noncomputable def what (q : ℝ) (L : ℕ) (θ : ℝ) : ℂ := ∏ j ∈ range L, g q (2 ^ j * θ)

lemma wq_succ (q : ℝ) (L m d : ℕ) (hd : d < 2) (hm : m < 2 ^ L) :
    wq q (L + 1) (2 * m + d) = (2 * q) ^ d * (2 * (1 - q)) ^ (1 - d) * wq q L m := by
  unfold wq
  rw [s2_two_mul_add m d hd]
  have hs := s2_le_log m L hm
  rw [show L + 1 - (d + s2 m) = (1 - d) + (L - s2 m) by omega, pow_add, pow_add]
  ring

/-- **Exact Fourier transform of the digit weight.** -/
theorem fourier_w (q : ℝ) (L : ℕ) (θ : ℝ) :
    ∑ n ∈ range (2 ^ L), (wq q L n : ℂ) * ee (n * θ) = (2 : ℂ) ^ L * what q L θ := by
  induction L generalizing θ with
  | zero => simp [wq, what, s2, ee_zero]
  | succ L ih =>
    rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring, sum_range_two_mul]
    have h0 : ∀ m ∈ range (2 ^ L), (wq q (L + 1) (2 * m) : ℂ) * ee ((2 * m : ℕ) * θ) =
        (2 * (1 - q) : ℝ) * ((wq q L m : ℂ) * ee (m * (2 * θ))) := by
      intro m hm
      have := wq_succ q L m 0 (by norm_num) (mem_range.1 hm)
      simp only [add_zero, pow_zero, one_mul, Nat.sub_zero, pow_one] at this
      rw [this]; push_cast; ring_nf
    have h1 : ∀ m ∈ range (2 ^ L), (wq q (L + 1) (2 * m + 1) : ℂ) * ee ((2 * m + 1 : ℕ) * θ) =
        (2 * q : ℝ) * ee θ * ((wq q L m : ℂ) * ee (m * (2 * θ))) := by
      intro m hm
      have := wq_succ q L m 1 (by norm_num) (mem_range.1 hm)
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at this
      rw [this]
      have e : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + m * (2 * θ) := by push_cast; ring
      rw [e, ee_add]; push_cast; ring
    rw [sum_congr rfl h0, sum_congr rfl h1, ← mul_sum, ← mul_sum, ih (2 * θ)]
    unfold what
    rw [prod_range_succ']
    simp only [pow_zero, one_mul]
    rw [show ∏ k ∈ range L, g q (2 ^ (k + 1) * θ) = ∏ k ∈ range L, g q (2 ^ k * (2 * θ)) by
      apply prod_congr rfl; intro k _; rw [pow_succ]; ring_nf]
    rw [g_eq_ee]
    push_cast
    ring

/-- **Step 0.** `Σ_{h<2^L} |ŵ(h/2^L)| = B_L(0)`. -/
theorem step0 (q : ℝ) (L : ℕ) :
    ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ = Bsum q 1 L 0 := by
  rw [Bsum_one]
  apply sum_congr rfl; intro h _
  unfold what
  rw [norm_prod, ← prod_range_reflect]
  apply prod_congr rfl; intro j hj
  have hj' : j < L := mem_range.1 hj
  congr 2
  rw [add_zero]
  have : (2 : ℝ) ^ (L - 1 - j) * (h / 2 ^ L) = h / 2 ^ (j + 1) := by
    have hL : (2 : ℝ) ^ L = 2 ^ (L - 1 - j) * 2 ^ (j + 1) := by
      rw [← pow_add]; congr 1; omega
    rw [hL]; field_simp
  rw [this]

end E5
