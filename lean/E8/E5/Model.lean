import E5.Fourier

/-!
# Theorem 6.14 (A′): Step 2 (finite Fourier identity) and Step 3 (model term, main part)

* `orth`: `Σ_{h<N} e(kh/N) = 0` for `0 < |k| < N`.
* `parseval_w`: `Σ_{n<N} f(n) w(n) = Σ_{h<N} ŵ(h/N) · Σ_{m<N} f(m) e(−mh/N)`.
* Ramanujan sums `cR q n = Σ_{(b,q)=1} e(bn/q)`, the model `Λ_Q(n) = Σ_{q≤Q} μ(q)/φ(q) c_q(n)`, and
  `model_sum`: `Σ_{n<N} Λ_Q(n) w(n) = N Σ_{q≤Q} μ(q)/φ(q) Σ_{(b,q)=1} ŵ(b/q)`.
* `model_main`: the `q = 1, 2` terms give exactly `2qN`.
-/

namespace E5

open Real Complex Finset

lemma ee_mul_nat (t : ℝ) (h : ℕ) : ee (h * t) = ee t ^ h := by
  unfold ee
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma ee_eq_one_iff (t : ℝ) : ee t = 1 ↔ ∃ k : ℤ, t = k := by
  unfold ee
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (2 * π * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have : ((t : ℂ)) = (n : ℂ) := by
      apply mul_left_cancel₀ h2
      rw [mul_comm (n : ℂ)] at hn; linear_combination hn
    exact_mod_cast this
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩

/-- **Orthogonality.** -/
theorem orth (N : ℕ) (k : ℤ) (hk0 : k ≠ 0) (hk : |k| < N) :
    ∑ h ∈ range N, ee (k * h / N) = 0 := by
  have hN : (0 : ℝ) < N := by
    have : (0 : ℤ) < N := lt_of_le_of_lt (abs_nonneg k) hk
    exact_mod_cast this
  set r := ee (k / N)
  have hr : r ≠ 1 := by
    intro h1
    obtain ⟨j, hj⟩ := (ee_eq_one_iff _).1 h1
    have : (k : ℝ) = j * N := by field_simp at hj; linarith
    have hkj : k = j * N := by exact_mod_cast this
    rcases eq_or_ne j 0 with h | h
    · subst h; simp at hkj; exact hk0 hkj
    · have : |k| ≥ N := by
        rw [hkj, abs_mul]
        have : (1 : ℤ) ≤ |j| := Int.one_le_abs h
        have hN' : (0 : ℤ) ≤ N := by positivity
        rw [abs_of_nonneg hN']; nlinarith
      linarith
  have e : ∀ h ∈ range N, ee (k * h / N) = r ^ h := by
    intro h _
    rw [← ee_mul_nat]; congr 1; ring
  rw [sum_congr rfl e, geom_sum_eq hr]
  have : r ^ N = 1 := by
    rw [← ee_mul_nat, show (N : ℝ) * (k / N) = ((k : ℤ) : ℝ) by field_simp]
    exact ee_int k
  rw [this, sub_self, zero_div]

lemma orth' (N n m : ℕ) (hn : n < N) (hm : m < N) :
    ∑ h ∈ range N, ee (n * h / N) * ee (-(m * h / N)) = if n = m then (N : ℂ) else 0 := by
  have e : ∀ h ∈ range N, ee (n * h / N) * ee (-(m * h / N)) = ee (((n : ℤ) - m : ℤ) * h / N) := by
    intro h _; rw [← ee_add]; congr 1; push_cast; ring
  rw [sum_congr rfl e]
  split_ifs with h
  · subst h; simp [ee_zero]
  · apply orth
    · omega
    · rw [abs_lt]; constructor <;> omega

/-- **Step 2 identity.** -/
theorem parseval_w (q : ℝ) (L : ℕ) (f : ℕ → ℂ) :
    ∑ n ∈ range (2 ^ L), f n * (wq q L n : ℂ) =
      ∑ h ∈ range (2 ^ L), what q L (h / 2 ^ L) * ∑ m ∈ range (2 ^ L), f m * ee (-(m * (h / 2 ^ L))) := by
  have hN : ((2 ^ L : ℕ) : ℂ) ≠ 0 := by simp
  have hw : ∀ h ∈ range (2 ^ L), what q L (h / 2 ^ L) * ∑ m ∈ range (2 ^ L), f m * ee (-(m * (h / 2 ^ L))) =
      ((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (2 ^ L), ∑ m ∈ range (2 ^ L),
        (wq q L n : ℂ) * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) := by
    intro h _
    have e := fourier_w q L (h / 2 ^ L)
    have hw' : what q L (h / 2 ^ L) =
        ((2 ^ L : ℕ) : ℂ)⁻¹ * ∑ n ∈ range (2 ^ L), (wq q L n : ℂ) * ee (n * (h / 2 ^ L)) := by
      rw [e]; push_cast; field_simp
    rw [hw', mul_assoc, sum_mul]
    congr 1
    apply sum_congr rfl; intro n _
    rw [mul_sum]
    apply sum_congr rfl; intro m _
    have e1 : (n : ℝ) * (h / 2 ^ L) = n * h / ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
    have e2 : (m : ℝ) * (h / 2 ^ L) = m * h / ((2 ^ L : ℕ) : ℝ) := by push_cast; ring
    rw [e1, e2]; ring
  rw [sum_congr rfl hw, ← mul_sum]
  rw [sum_comm]
  have hx : ∀ n ∈ range (2 ^ L), ∑ h ∈ range (2 ^ L), ∑ m ∈ range (2 ^ L),
      (wq q L n : ℂ) * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) =
      (wq q L n : ℂ) * f n * ((2 ^ L : ℕ) : ℂ) := by
    intro n hn
    rw [sum_comm]
    have : ∀ m ∈ range (2 ^ L), ∑ h ∈ range (2 ^ L),
        (wq q L n : ℂ) * f m * (ee (n * h / (2 ^ L : ℕ)) * ee (-(m * h / (2 ^ L : ℕ)))) =
        (wq q L n : ℂ) * f m * (if n = m then ((2 ^ L : ℕ) : ℂ) else 0) := by
      intro m hm
      rw [← mul_sum, orth' (2 ^ L) n m (mem_range.1 hn) (mem_range.1 hm)]
    rw [sum_congr rfl this]
    simp only [mul_ite, mul_zero]
    rw [sum_ite_eq (range (2 ^ L)) n, if_pos hn]
  rw [sum_congr rfl hx, ← sum_mul, mul_comm]
  field_simp
  apply sum_congr rfl; intro n _; ring

/-! ## Ramanujan sums, the model `Λ_Q`, and the exponential sums -/

open ArithmeticFunction in
/-- Ramanujan's sum `c_q(n) = Σ_{b mod q, (b,q)=1} e(bn/q)` -/
noncomputable def cR (q n : ℕ) : ℂ :=
  ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), ee (b * n / q)

open ArithmeticFunction in
/-- the model `Λ_Q(n) = Σ_{q ≤ Q} μ(q)/φ(q) c_q(n)` -/
noncomputable def LamQ (Q n : ℕ) : ℂ :=
  ∑ q ∈ Icc 1 Q, ((moebius q : ℤ) : ℂ) / (Nat.totient q : ℂ) * cR q n

open ArithmeticFunction in
/-- `S(θ) = Σ_{n<N} Λ(n) e(nθ)` -/
noncomputable def SL (L : ℕ) (θ : ℝ) : ℂ := ∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)

/-- `S_Q(θ) = Σ_{n<N} Λ_Q(n) e(nθ)` -/
noncomputable def SQ (L Q : ℕ) (θ : ℝ) : ℂ := ∑ n ∈ range (2 ^ L), LamQ Q n * ee (n * θ)

open ArithmeticFunction in
/-- **Step 3 identity.** `Σ_{n<N} Λ_Q(n) w(n) = N Σ_{q≤Q} μ(q)/φ(q) Σ_{(b,q)=1} ŵ(b/q)`. -/
theorem model_sum (q : ℝ) (L Q : ℕ) :
    ∑ n ∈ range (2 ^ L), LamQ Q n * (wq q L n : ℂ) =
      (2 : ℂ) ^ L * ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r) := by
  have key : ∀ r ∈ Icc 1 Q, ∀ b ∈ (range r).filter (fun b => Nat.Coprime b r),
      ∑ n ∈ range (2 ^ L), ee (b * n / r) * (wq q L n : ℂ) = (2 : ℂ) ^ L * what q L (b / r) := by
    intro r _ b _
    rw [← fourier_w q L (b / r)]
    apply sum_congr rfl; intro n _; rw [mul_comm]; congr 2; ring
  unfold LamQ cR
  calc ∑ n ∈ range (2 ^ L), (∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ee (b * n / r)) * (wq q L n : ℂ)
      = ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r),
            ∑ n ∈ range (2 ^ L), ee (b * n / r) * (wq q L n : ℂ) := by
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

lemma g_zero (q : ℝ) : g q 0 = 1 := by simp [g]

lemma g_nat (q : ℝ) (k : ℕ) : g q k = 1 := by
  rw [g_eq_ee, ee_nat]; push_cast; ring

lemma g_half (q : ℝ) : g q (1 / 2) = ((1 - 2 * q : ℝ) : ℂ) := by
  rw [g_eq_ee]
  have : ee (1 / 2) = -1 := by
    unfold ee
    rw [show (2 * π * Complex.I * ((1 / 2 : ℝ) : ℂ)) = π * Complex.I by push_cast; ring,
      Complex.exp_pi_mul_I]
  rw [this]; push_cast; ring

lemma what_zero (q : ℝ) (L : ℕ) : what q L 0 = 1 := by simp [what, g_zero]

lemma what_half (q : ℝ) (L : ℕ) (hL : 1 ≤ L) : what q L (1 / 2) = ((1 - 2 * q : ℝ) : ℂ) := by
  unfold what
  obtain ⟨k, rfl⟩ : ∃ k, L = k + 1 := ⟨L - 1, by omega⟩
  rw [prod_range_succ']
  simp only [pow_zero, one_mul, g_half]
  rw [prod_eq_one]
  · ring
  · intro j _
    rw [show (2 : ℝ) ^ (j + 1) * (1 / 2) = ((2 ^ j : ℕ) : ℝ) by push_cast; ring, g_nat]

open ArithmeticFunction in
/-- **Main term.** The `q = 1, 2` terms of the model give `2q`: for `L ≥ 1`, `Q ≥ 2`,
`Σ_{r≤Q} μ(r)/φ(r) Σ_b ŵ(b/r) = 2q + Σ_{3≤r≤Q} μ(r)/φ(r) Σ_b ŵ(b/r)`. -/
theorem model_main (q : ℝ) (L Q : ℕ) (hL : 1 ≤ L) (hQ : 2 ≤ Q) :
    ∑ r ∈ Icc 1 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r) =
      ((2 * q : ℝ) : ℂ) + ∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r) := by
  have hsplit : Icc 1 Q = insert 1 (insert 2 (Icc 3 Q)) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  rw [hsplit, sum_insert (by simp), sum_insert (by simp)]
  have f1 : (range 1).filter (fun b => Nat.Coprime b 1) = {0} := by decide
  have f2 : (range 2).filter (fun b => Nat.Coprime b 2) = {1} := by decide
  rw [f1, f2, sum_singleton, sum_singleton]
  simp only [Nat.cast_zero, zero_div, what_zero, Nat.cast_one, div_one]
  rw [show (1 : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, what_half q L hL]
  have m1 : moebius 1 = 1 := moebius_apply_one
  have m2 : moebius 2 = -1 := moebius_apply_prime Nat.prime_two
  simp [m1, m2]
  push_cast; ring

open ArithmeticFunction in
/-- **Step 2 bound.** `|Σ_{n<N} Λ(n)w(n) − Σ_{n<N} Λ_Q(n)w(n)| ≤ (Σ_{h<N} |ŵ(h/N)|)·B` whenever
`|S − S_Q| ≤ B` everywhere. -/
theorem step2 (q : ℝ) (L Q : ℕ) (B : ℝ) (hB : ∀ θ : ℝ, ‖SL L θ - SQ L Q θ‖ ≤ B) :
    ‖∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * (wq q L n : ℂ) -
      ∑ n ∈ range (2 ^ L), LamQ Q n * (wq q L n : ℂ)‖ ≤
      (∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖) * B := by
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [parseval_w q L (fun n => ((vonMangoldt n : ℝ) : ℂ) - LamQ Q n), sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have e : ∑ m ∈ range (2 ^ L), (((vonMangoldt m : ℝ) : ℂ) - LamQ Q m) * ee (-(m * (h / 2 ^ L))) =
      SL L (-(h / 2 ^ L)) - SQ L Q (-(h / 2 ^ L)) := by
    unfold SL SQ; rw [← sum_sub_distrib]; apply sum_congr rfl; intro m _; rw [sub_mul]; ring_nf
  rw [e]; exact hB _

end E5
