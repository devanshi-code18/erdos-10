import ErdosE0.Numerics

/-!
# Theorem 9.4: the leak totals
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

theorem theta_le_self (hQ : 16 ≤ Q) {d : ℕ} (hd : d ≠ 0) : theta Q d ≤ d := by
  rw [theta_eq_prod]
  calc ∏ ℓ ∈ d.primeFactors, thetaP Q ℓ ≤ ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) := by
        apply Finset.prod_le_prod₀
        · intro ℓ _; exact thetaP_nonneg Q ℓ
        · intro ℓ hℓ
          have : (2 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primeFactors hℓ).two_le
          linarith [thetaP_le_two (ℓ := ℓ) hQ]
    _ ≤ d := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hd) (Nat.prod_primeFactors_dvd d)

theorem lt_of_not_smooth {n : ℕ} (hn : n ≠ 0) (h : ¬ Smooth Q n) : Q < n := by
  unfold Smooth at h
  push_neg at h
  obtain ⟨q, hq, hqn, hQq⟩ := h
  exact lt_of_lt_of_le hQq (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hqn)

/-- **Sparse total**: `∑_{sparse} c₀ θ(d) C₄ d^{-4} ≤ c₀ C₄ / Q`. -/
theorem sparse_total (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) {c0 C4 : ℝ} (hc0 : 0 ≤ c0)
    (hC4 : 0 ≤ C4) :
    ∑ p ∈ sparseSet Pc Q, c0 * theta Q (ordTwo p) * (C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) ≤ c0 * C4 / Q := by
  set T := sparseSet Pc Q
  have hT : ∀ p ∈ T, p.Prime ∧ 2 ≤ ordTwo p := by
    intro p hp
    have hpP := hPc (Finset.mem_filter.1 hp).1
    exact ⟨(hP p hpP).1, two_le_ordTwo hP hpP⟩
  have hg := group_by_order T hT (fun _ => 0) (fun d => c0 * theta Q d * (C4 * (d : ℝ) ^ (-(4 : ℝ))))
    (fun _ => le_rfl) (fun d => by have := theta_nonneg Q d; positivity)
  simp only [zero_div, zero_add, zero_mul] at hg
  refine hg.trans ?_
  set D := T.image ordTwo
  have hD : ∀ d ∈ D, Q < d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    exact lt_of_not_smooth (by have := (hT p hp).2; omega) (Finset.mem_filter.1 hp).2.2
  have hterm : ∀ d ∈ D, c0 * theta Q d * (C4 * (d : ℝ) ^ (-(4 : ℝ))) * d ≤ c0 * C4 * (1 / (d : ℝ) ^ 2) := by
    intro d hd
    have hQd := hD d hd
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hd0 : (0 : ℝ) < d := by linarith
    have hθ := theta_le_self hQ (show d ≠ 0 by omega)
    have hθ0 := theta_nonneg Q d
    have e : (d : ℝ) ^ (-(4 : ℝ)) = 1 / (d : ℝ) ^ 4 := by
      rw [Real.rpow_neg hd0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
    rw [e]
    calc c0 * theta Q d * (C4 * (1 / (d : ℝ) ^ 4)) * d ≤ c0 * d * (C4 * (1 / (d : ℝ) ^ 4)) * d := by
          gcongr
      _ = c0 * C4 * (1 / (d : ℝ) ^ 2) := by field_simp
  calc ∑ d ∈ D, c0 * theta Q d * (C4 * (d : ℝ) ^ (-(4 : ℝ))) * d ≤ ∑ d ∈ D, c0 * C4 * (1 / (d : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = c0 * C4 * ∑ d ∈ D, (1 / (d : ℝ) ^ 2) := by rw [Finset.mul_sum]
    _ ≤ c0 * C4 * (1 / Q) := by
        gcongr
        exact tail_inv_sq Q (by omega) D hD
    _ = c0 * C4 / Q := by ring

theorem layer_topP (hP : OddPrimes P) (hPc : Pc ⊆ P) {j p : ℕ} (hp : p ∈ layer P Pc Q j) :
    topP (ordTwo p) = qOf P Q j := by
  obtain ⟨hpPc, hd, hns, htop⟩ := Finset.mem_filter.1 hp
  have hpP := hPc hpPc
  obtain ⟨hq, hqd⟩ := topP_spec hP hpP
  have hQq : Q < topP (ordTwo p) := by
    by_contra hle; push_neg at hle
    exact hns ((smooth_iff_topP (two_le_ordTwo hP hpP)).2 hle)
  rw [← htop]; exact (qOf_blockOf hP hq (hqd.trans (ordTwo_dvd_bigM hpP)) hQq).symm

/-- **Dense total**. -/
theorem layer_total (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) {CW c0 B1 B2 C4 : ℝ}
    (hCW : 0 ≤ CW) (hc0 : 0 ≤ c0) (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hC4 : 0 ≤ C4)
    (hW : ∀ q : ℕ, q.Prime → Q < q → ∀ L : Finset ℕ,
      (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ topP (ordTwo p) = q) →
      ∑ p ∈ L, theta Q (ordTwo p) / p ≤ CW * (Real.log q) ^ 17 / q) :
    ∑ j ∈ Finset.Icc 1 (nb P Q), 1 / (δ P Q j * (1 - δ P Q j)) * c0 *
        (B2 * (∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) ^ 2 +
          B1 * ((∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) / (qOf P Q j : ℝ) +
            C4 * ((qOf P Q j : ℕ) : ℝ) ^ (-(4 : ℝ)) * ∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p)) ≤
      4 * c0 * (B2 * CW ^ 2 + B1 * CW + B1 * C4 * CW) * 136 ^ 34 / Real.sqrt Q := by
  set KA := B2 * CW ^ 2 + B1 * CW + B1 * C4 * CW
  have hKA : 0 ≤ KA := by positivity
  have hterm : ∀ j ∈ Finset.Icc 1 (nb P Q), 1 / (δ P Q j * (1 - δ P Q j)) * c0 *
        (B2 * (∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) ^ 2 +
          B1 * ((∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p) / (qOf P Q j : ℝ) +
            C4 * ((qOf P Q j : ℕ) : ℝ) ^ (-(4 : ℝ)) * ∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p)) ≤
      2 * c0 * KA * 136 ^ 34 * ((qOf P Q j : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro j hj
    obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
    have hqmem := qOf_mem (P := P) (Q := Q) hj1 hjn
    obtain ⟨hqp, -, -, hQq⟩ := mem_large.1 hqmem
    set q := qOf P Q j
    have hq16 : (16 : ℝ) < q := by exact_mod_cast (show 16 < q by omega)
    have hq0 : (0 : ℝ) < q := by linarith
    have hq1 : (1 : ℝ) ≤ q := by linarith
    set lq := Real.log q
    have hlq1 : 1 ≤ lq := by
      rw [Real.le_log_iff_exp_le hq0]; have := Real.exp_one_lt_d9; linarith
    have hδ : δ P Q j = (q : ℝ) ^ (-(1 / 4 : ℝ)) := by unfold δ; rw [if_pos ⟨hj1, hjn⟩]
    obtain ⟨hδ0, hδ1⟩ := δ_pos_lt (P := P) hQ j
    have hfac : 1 / (δ P Q j * (1 - δ P Q j)) ≤ 2 * (q : ℝ) ^ (1 / 4 : ℝ) := by
      rw [div_le_iff₀ (by nlinarith)]
      have h1 : δ P Q j * (q : ℝ) ^ (1 / 4 : ℝ) = 1 := by
        rw [hδ, ← Real.rpow_add hq0]; simp
      nlinarith
    set W := ∑ p ∈ layer P Pc Q j, theta Q (ordTwo p) / p
    have hW0 : 0 ≤ W := Finset.sum_nonneg fun p _ => div_nonneg (theta_nonneg Q _) (Nat.cast_nonneg _)
    have hWb : W ≤ CW * lq ^ 17 / q := by
      apply hW q hqp hQq
      intro p hp
      have hpP := hPc (Finset.mem_filter.1 hp).1
      exact ⟨(hP p hpP).1, (hP p hpP).2, layer_topP hP hPc hp⟩
    have hlq17 : lq ^ 17 ≤ lq ^ 34 := pow_le_pow_right₀ hlq1 (by norm_num)
    have hq4 : (q : ℝ) ^ (-(4 : ℝ)) ≤ 1 / q := by
      rw [Real.rpow_neg hq0.le, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← one_div]
      apply one_div_le_one_div_of_le hq0
      exact le_self_pow₀ hq1 (by norm_num)
    have hin : B2 * W ^ 2 + B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W) ≤ KA * lq ^ 34 / (q : ℝ) ^ 2 := by
      have e1 : W ^ 2 ≤ CW ^ 2 * lq ^ 34 / (q : ℝ) ^ 2 := by
        calc W ^ 2 ≤ (CW * lq ^ 17 / q) ^ 2 := pow_le_pow_left₀ hW0 hWb 2
          _ = CW ^ 2 * lq ^ 34 / (q : ℝ) ^ 2 := by ring
      have e2 : W / q ≤ CW * lq ^ 34 / (q : ℝ) ^ 2 := by
        calc W / q ≤ (CW * lq ^ 17 / q) / q := div_le_div_of_nonneg_right hWb hq0.le
          _ ≤ (CW * lq ^ 34 / q) / q := by gcongr
          _ = CW * lq ^ 34 / (q : ℝ) ^ 2 := by ring
      have e3 : C4 * (q : ℝ) ^ (-(4 : ℝ)) * W ≤ C4 * CW * lq ^ 34 / (q : ℝ) ^ 2 := by
        calc C4 * (q : ℝ) ^ (-(4 : ℝ)) * W ≤ C4 * (1 / q) * (CW * lq ^ 17 / q) := by gcongr
          _ ≤ C4 * (1 / q) * (CW * lq ^ 34 / q) := by gcongr
          _ = C4 * CW * lq ^ 34 / (q : ℝ) ^ 2 := by ring
      have : KA * lq ^ 34 / (q : ℝ) ^ 2 = B2 * (CW ^ 2 * lq ^ 34 / (q : ℝ) ^ 2) +
          B1 * (CW * lq ^ 34 / (q : ℝ) ^ 2 + C4 * CW * lq ^ 34 / (q : ℝ) ^ 2) := by simp only [KA]; ring
      rw [this]
      gcongr
    have hlog : lq ^ 34 ≤ 136 ^ 34 * (q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := log_le_rpow_div hq0 (show (0 : ℝ) < 1 / 136 by norm_num)
      have h2 : lq ≤ 136 * (q : ℝ) ^ (1 / 136 : ℝ) := by
        have : (q : ℝ) ^ (1 / 136 : ℝ) / (1 / 136) = 136 * (q : ℝ) ^ (1 / 136 : ℝ) := by ring
        linarith
      calc lq ^ 34 ≤ (136 * (q : ℝ) ^ (1 / 136 : ℝ)) ^ 34 := pow_le_pow_left₀ (by linarith) h2 34
        _ = 136 ^ 34 * (q : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_pow]; congr 1
            rw [← Real.rpow_natCast ((q : ℝ) ^ (1 / 136 : ℝ)) 34, ← Real.rpow_mul hq0.le]; norm_num
    have hq2 : (q : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ) ^ 2 = (q : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_add hq0, ← Real.rpow_natCast, ← Real.rpow_sub hq0]; norm_num
    calc 1 / (δ P Q j * (1 - δ P Q j)) * c0 * (B2 * W ^ 2 + B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W))
        ≤ (2 * (q : ℝ) ^ (1 / 4 : ℝ)) * c0 * (KA * lq ^ 34 / (q : ℝ) ^ 2) := by
          have hX : 0 ≤ B2 * W ^ 2 + B1 * (W / q + C4 * (q : ℝ) ^ (-(4 : ℝ)) * W) := by
            have : 0 ≤ C4 * (q : ℝ) ^ (-(4 : ℝ)) * W := by positivity
            have : 0 ≤ W / q := div_nonneg hW0 hq0.le
            positivity
          exact mul_le_mul (mul_le_mul_of_nonneg_right hfac hc0) hin hX (by positivity)
      _ ≤ (2 * (q : ℝ) ^ (1 / 4 : ℝ)) * c0 * (KA * (136 ^ 34 * (q : ℝ) ^ (1 / 4 : ℝ)) / (q : ℝ) ^ 2) := by
          gcongr
      _ = 2 * c0 * KA * 136 ^ 34 * ((q : ℝ) ^ (1 / 4 : ℝ) * (q : ℝ) ^ (1 / 4 : ℝ) / (q : ℝ) ^ 2) := by ring
      _ = 2 * c0 * KA * 136 ^ 34 * (q : ℝ) ^ (-(3 / 2 : ℝ)) := by rw [hq2]
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  have hinj : Set.InjOn (qOf P Q) (Finset.Icc 1 (nb P Q) : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_Icc, Set.mem_Icc] at hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact absurd hij (qOf_lt_qOf hi.1 h hj.2).ne
    · exact absurd hij (qOf_lt_qOf hj.1 h hi.2).ne'
  rw [← Finset.sum_image (f := fun q : ℕ => (q : ℝ) ^ (-(3 / 2 : ℝ))) hinj]
  have htail := tail_rpow_three_halves Q (by omega) ((Finset.Icc 1 (nb P Q)).image (qOf P Q))
    (fun q hq => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      exact (mem_large.1 (qOf_mem (P := P) (Q := Q) hj1 hjn)).2.2.2)
  calc 2 * c0 * KA * 136 ^ 34 * ∑ q ∈ (Finset.Icc 1 (nb P Q)).image (qOf P Q), (q : ℝ) ^ (-(3 / 2 : ℝ))
      ≤ 2 * c0 * KA * 136 ^ 34 * (2 / Real.sqrt Q) := by gcongr
    _ = 4 * c0 * KA * 136 ^ 34 / Real.sqrt Q := by ring

end Erdos10.E0.Avoid
