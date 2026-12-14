import E5.CertF

/-!
# Theorem 6.14 for complex tilts: twisted weights `w(n) e(ψ s₂(n))` and their Fourier transform
-/

namespace E5

open Real Finset ArithmeticFunction

/-- the twisted digit weight -/
noncomputable def wqT (q ψ : ℝ) (L n : ℕ) : ℂ := (wq q L n : ℂ) * ee (ψ * s2 n)

/-- its Fourier transform `Π_{j<L} g(2^j θ + ψ)` -/
noncomputable def whatT (q ψ : ℝ) (L : ℕ) (θ : ℝ) : ℂ := ∏ j ∈ range L, g q (2 ^ j * θ + ψ)

theorem fourier_wT (q ψ : ℝ) (L : ℕ) (θ : ℝ) :
    ∑ n ∈ range (2 ^ L), wqT q ψ L n * ee (n * θ) = (2 : ℂ) ^ L * whatT q ψ L θ := by
  induction L generalizing θ with
  | zero => simp [wqT, wq, whatT, s2, ee_zero]
  | succ L ih =>
    rw [show 2 ^ (L + 1) = 2 * 2 ^ L by ring, sum_range_two_mul]
    have h0 : ∀ m ∈ range (2 ^ L), wqT q ψ (L + 1) (2 * m) * ee ((2 * m : ℕ) * θ) =
        (2 * (1 - q) : ℝ) * (wqT q ψ L m * ee (m * (2 * θ))) := by
      intro m hm
      have := wq_succ q L m 0 (by norm_num) (mem_range.1 hm)
      simp only [add_zero, pow_zero, one_mul, Nat.sub_zero, pow_one] at this
      have hs := s2_two_mul_add m 0 (by norm_num)
      rw [add_zero, zero_add] at hs
      unfold wqT
      rw [this, hs]; push_cast; ring_nf
    have h1 : ∀ m ∈ range (2 ^ L), wqT q ψ (L + 1) (2 * m + 1) * ee ((2 * m + 1 : ℕ) * θ) =
        (2 * q : ℝ) * ee (θ + ψ) * (wqT q ψ L m * ee (m * (2 * θ))) := by
      intro m hm
      have := wq_succ q L m 1 (by norm_num) (mem_range.1 hm)
      simp only [pow_one, Nat.sub_self, pow_zero, mul_one] at this
      unfold wqT
      rw [this, s2_two_mul_add m 1 (by norm_num)]
      have e : ((2 * m + 1 : ℕ) : ℝ) * θ = θ + m * (2 * θ) := by push_cast; ring
      have e2 : ψ * ((1 + s2 m : ℕ) : ℝ) = ψ + ψ * s2 m := by push_cast; ring
      rw [e, e2, ee_add, ee_add, ee_add]; push_cast; ring
    rw [sum_congr rfl h0, sum_congr rfl h1, ← mul_sum, ← mul_sum, ih (2 * θ)]
    unfold whatT
    rw [prod_range_succ']
    simp only [pow_zero, one_mul]
    rw [show ∏ k ∈ range L, g q (2 ^ (k + 1) * θ + ψ) = ∏ k ∈ range L, g q (2 ^ k * (2 * θ) + ψ) by
      apply prod_congr rfl; intro k _; rw [pow_succ]; ring_nf]
    rw [g_eq_ee]
    push_cast
    ring

theorem parseval_wT (q ψ : ℝ) (L : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range (2 ^ L), f n * wqT q ψ L n =
      ∑ h ∈ range (2 ^ L), whatT q ψ L (h / 2 ^ L) * ∑ m ∈ range (2 ^ L), f m * ee (-(m * (h / 2 ^ L))) := by
  have hN : ((2 ^ L : ℕ) : ℂ) ≠ 0 := by simp
  have hw : ∀ h ∈ range (2 ^ L), whatT q ψ L (h / 2 ^ L) * ∑ m ∈ range (2 ^ L), f m * ee (-(m * (h / 2 ^ L))) =
      ((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (2 ^ L), ∑ m ∈ range (2 ^ L),
        wqT q ψ L n * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) := by
    intro h _
    have e := fourier_wT q ψ L (h / 2 ^ L)
    have hw' : whatT q ψ L (h / 2 ^ L) =
        ((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (2 ^ L), wqT q ψ L n * ee (n * (h / 2 ^ L)) := by
      rw [e, ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel₀ (by simp), one_mul]
    rw [hw', mul_assoc, sum_mul]
    refine congrArg (fun x => ((2 ^ L : ℕ) : ℂ)⁻¹ * x) ?_
    apply sum_congr rfl; intro n _
    rw [mul_sum]
    apply sum_congr rfl; intro m _
    have e1 : (n : ℝ) * (h / 2 ^ L) = n * h / ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
    have e2 : (m : ℝ) * (h / 2 ^ L) = m * h / ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2]; ring
  rw [sum_congr rfl hw, ← mul_sum]
  rw [sum_comm]
  have hx : ∀ n ∈ range (2 ^ L), ∑ h ∈ range (2 ^ L), ∑ m ∈ range (2 ^ L),
      wqT q ψ L n * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) =
      wqT q ψ L n * f n * ((2 ^ L : ℕ) : ℂ) := by
    intro n hn
    rw [sum_comm]
    have : ∀ m ∈ range (2 ^ L), ∑ h ∈ range (2 ^ L),
        wqT q ψ L n * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) =
        wqT q ψ L n * f m * (if n = m then ((2 ^ L : ℕ) : ℂ) else 0) := by
      intro m hm
      rw [← mul_sum, orth' (2 ^ L) n m (mem_range.1 hn) (mem_range.1 hm)]
    rw [sum_congr rfl this]
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range (2 ^ L)) n, if_pos hn]
  rw [sum_congr rfl hx, ← sum_mul, mul_comm]
  field_simp
  apply sum_congr rfl; intro n _; ring

theorem model_sumT (q ψ : ℝ) (L Q : ℕ) :
    ∑ n ∈ range (2 ^ L), LamQ Q n * wqT q ψ L n =
      (2 : ℂ) ^ L * ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r) := by
  have key : ∀ r ∈ Icc 1 Q, ∀ b ∈ (range r).filter (fun b => Nat.Coprime b r),
      ∑ n ∈ range (2 ^ L), ee (b * n / r) * wqT q ψ L n = (2 : ℂ) ^ L * whatT q ψ L (b / r) := by
    intro r _ b _
    rw [← fourier_wT q ψ L (b / r)]
    apply sum_congr rfl; intro n _; rw [mul_comm]; congr 2; ring
  unfold LamQ cR
  calc ∑ n ∈ range (2 ^ L), (∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ee (b * n / r)) * wqT q ψ L n
      = ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r),
            ∑ n ∈ range (2 ^ L), ee (b * n / r) * wqT q ψ L n := by
        simp_rw [sum_mul, mul_sum]
        rw [sum_comm]
        apply sum_congr rfl; intro r _
        rw [sum_comm]
        apply sum_congr rfl; intro b _
        rw [sum_mul]
        apply sum_congr rfl; intro n _
        ring
    _ = _ := by
        rw [mul_sum]
        apply sum_congr rfl; intro r hr
        rw [sum_congr rfl (key r hr), ← mul_sum]
        ring

lemma g_add_nat' (q t : ℝ) (k : ℕ) : g q (k + t) = g q t := by rw [add_comm, g_add_nat]

lemma whatT_zero (q ψ : ℝ) (L : ℕ) : whatT q ψ L 0 = g q ψ ^ L := by
  simp [whatT]

lemma whatT_half (q ψ : ℝ) (L : ℕ) (hL : 1 ≤ L) :
    whatT q ψ L (1 / 2) = g q (1 / 2 + ψ) * g q ψ ^ (L - 1) := by
  unfold whatT
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [prod_range_succ']
  simp only [pow_zero, one_mul, Nat.add_sub_cancel]
  rw [mul_comm]
  congr 1
  rw [prod_congr rfl (fun j _ => by
    rw [show (2 : ℝ) ^ (j + 1) * (1 / 2) + ψ = ((2 ^ j : ℕ) : ℝ) + ψ by push_cast; ring, g_add_nat']),
    prod_const, card_range]

lemma g_sub_half (q ψ : ℝ) : g q ψ - g q (1 / 2 + ψ) = (2 * q : ℝ) * ee ψ := by
  rw [g_eq_ee, g_eq_ee, ee_add]
  have : ee (1 / 2) = -1 := by
    unfold ee
    rw [show (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ)) = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [this]; push_cast; ring

/-- **Main term for twisted weights**: `2q e(ψ) g(ψ)^{L−1}`. -/
theorem model_mainT (q ψ : ℝ) (L Q : ℕ) (hL : 1 ≤ L) (hQ : 2 ≤ Q) :
    ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r) =
      (2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1) + ∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r) := by
  have hsplit : Icc 1 Q = insert 1 (insert 2 (Icc 3 Q)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  have f1 : (range 1).filter (fun b => Nat.Coprime b 1) = {0} := by decide
  have f2 : (range 2).filter (fun b => Nat.Coprime b 2) = {1} := by decide
  rw [f1, f2, sum_singleton, sum_singleton]
  simp only [Nat.cast_zero, zero_div, whatT_zero, Nat.cast_one, div_one]
  rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, whatT_half q ψ L hL]
  have m1 : moebius 1 = 1 := moebius_apply_one
  have m2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
  have hgL : g q ψ ^ L = g q ψ * g q ψ ^ (L - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hs := g_sub_half q ψ
  simp only [m1, m2, Int.cast_one, Int.cast_neg, Nat.totient_one, Nat.totient_prime Nat.prime_two,
    Nat.cast_one, div_one, one_mul]
  rw [hgL]
  have : g q ψ * g q ψ ^ (L - 1) + (-1 : ℂ) / ((2 - 1 : ℕ) : ℂ) * (g q (1 / 2 + ψ) * g q ψ ^ (L - 1)) =
      (g q ψ - g q (1 / 2 + ψ)) * g q ψ ^ (L - 1) := by norm_num; ring
  rw [← add_assoc, this, hs]

end E5
