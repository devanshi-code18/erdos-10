import E7.ScaleInterface

/-!
# E7 / Theorem 8.6, piece P1: (eq:fixed-layer) in Parseval form

`p1_parseval : E7.Scale.P1Parseval`:
`Σ_{n∈(X,2X]} (Σ_a t(n − s(a)))² ≤ ∫_0^1 |T(α)|² |U(α)|^{2k} dα` for `t` supported on `I'`,
`T = Σ_{m∈I'} t(m)e(mα)`. Proof: `T·U^k = Σ_{(m,a)} t(m) e((m+s(a))α)`; orthogonality
`∫_0^1 e(jα)dα = [j = 0]`; regroup by `n = m + s(a)`.
-/

open Finset BigOperators MeasureTheory E7.Char

namespace E7.P1

lemma integral_ee_int (j : ℤ) : ∫ α in (0 : ℝ)..1, ee (j * α) = if j = 0 then 1 else 0 := by
  split_ifs with hj
  · subst hj; simp [ee_zero]
  · unfold ee
    have hc : (2 * (Real.pi : ℂ) * Complex.I * j) ≠ 0 := by
      have : (j : ℂ) ≠ 0 := by exact_mod_cast hj
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, this, Complex.I_ne_zero]
    have e : ∀ α : ℝ, Complex.exp (2 * Real.pi * Complex.I * (((j : ℝ) * α : ℝ) : ℂ)) =
        Complex.exp ((2 * Real.pi * Complex.I * j) * (α : ℂ)) := by
      intro α; congr 1; push_cast; ring
    simp_rw [e]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * j * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * j * ((1 : ℝ) : ℂ) = j * (2 * Real.pi * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I j
    rw [h1]; simp

lemma ee_cont (c : ℝ) : Continuous (fun α : ℝ => ee (c * α)) := by
  unfold ee; fun_prop

lemma Usum_pow (L k : ℕ) (α : ℝ) :
    E7.Level.Usum L α ^ k = ∑ a : Fin k → Fin L, ee ((Erdos10.E1.fixedShift k L a : ℕ) * α) := by
  unfold E7.Level.Usum
  rw [show Icc 1 L = Ico 1 (L + 1) by ext x; simp only [mem_Icc, mem_Ico]; omega]
  rw [← E7.LS.prod_split k L (fun e => ee (2 ^ e * α))]
  apply sum_congr rfl; intro a _
  rw [← E7.KorobovLevel.ee_sum]; congr 1
  unfold Erdos10.E1.fixedShift; push_cast; rw [sum_mul]

theorem p1_parseval : E7.Scale.P1Parseval := by
  intro k X t hX ht
  set L := Erdos10.E1.exponentBoxLength k X
  set P := E7.Scale.Ip X ×ˢ (univ : Finset (Fin k → Fin L))
  set pos : ℕ × (Fin k → Fin L) → ℕ := fun p => p.1 + Erdos10.E1.fixedShift k L p.2
  set W : ℝ → ℂ := fun α => ∑ p ∈ P, (t p.1 : ℂ) * ee ((pos p : ℕ) * α)
  -- T·U^k = W
  have hW : ∀ α, ‖∑ m ∈ E7.Scale.Ip X, (t m : ℂ) * ee (m * α)‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) = ‖W α‖ ^ 2 := by
    intro α
    have : (∑ m ∈ E7.Scale.Ip X, (t m : ℂ) * ee (m * α)) * E7.Level.Usum L α ^ k = W α := by
      rw [Usum_pow, sum_mul]
      simp only [W, P, sum_product]
      apply sum_congr rfl; intro m _
      rw [mul_sum]; apply sum_congr rfl; intro a _
      simp only [pos]; push_cast; rw [mul_assoc, ← ee_add]; congr 2; ring
    rw [← this, norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2]
  -- the integral
  have hint : ∫ α in (0 : ℝ)..1, ‖W α‖ ^ 2 =
      ∑ p ∈ P, ∑ q ∈ P, if pos p = pos q then t p.1 * t q.1 else 0 := by
    have hc : ∀ α, ((‖W α‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ P, ∑ q ∈ P,
        ((t p.1 * t q.1 : ℝ) : ℂ) * ee ((((pos p : ℤ) - (pos q : ℤ) : ℤ) : ℝ) * α) := by
      intro α
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
      apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
      rw [map_mul, Complex.conj_ofReal, ← ee_neg]
      push_cast
      rw [show ((t p.1 : ℂ) * ee ((pos p : ℝ) * α)) * ((t q.1 : ℂ) * ee (-((pos q : ℝ) * α))) =
          (t p.1 : ℂ) * t q.1 * (ee ((pos p : ℝ) * α) * ee (-((pos q : ℝ) * α))) by ring, ← ee_add]
      congr 2; ring
    have hR : ((∫ α in (0 : ℝ)..1, ‖W α‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ P, ∑ q ∈ P, if pos p = pos q then ((t p.1 * t q.1 : ℝ) : ℂ) else 0 := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hc]
      rw [intervalIntegral.integral_finsetSum (fun p _ => ?_)]
      · apply sum_congr rfl; intro p _
        rw [intervalIntegral.integral_finsetSum (fun q _ => ?_)]
        · apply sum_congr rfl; intro q _
          rw [intervalIntegral.integral_const_mul, integral_ee_int]
          by_cases h : pos p = pos q
          · rw [if_pos (by omega), if_pos h, mul_one]
          · rw [if_neg (by omega), if_neg h, mul_zero]
        · exact (continuous_const.mul (ee_cont _)).intervalIntegrable _ _
      · exact (continuous_finsetSum _ (fun q _ => continuous_const.mul (ee_cont _))).intervalIntegrable _ _
    have : ((∑ p ∈ P, ∑ q ∈ P, if pos p = pos q then t p.1 * t q.1 else 0 : ℝ) : ℂ) =
        ∑ p ∈ P, ∑ q ∈ P, if pos p = pos q then ((t p.1 * t q.1 : ℝ) : ℂ) else 0 := by
      push_cast; apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _; split_ifs <;> simp
    rw [← this] at hR
    exact_mod_cast hR
  -- regroup by position
  set c : ℕ → ℝ := fun n => ∑ p ∈ P.filter (fun p => pos p = n), t p.1
  have hgroup : ∑ p ∈ P, ∑ q ∈ P, (if pos p = pos q then t p.1 * t q.1 else 0) = ∑ n ∈ P.image pos, c n ^ 2 := by
    simp only [c, sq, sum_mul_sum]
    rw [← sum_fiberwise_of_maps_to (s := P) (t := P.image pos) (g := pos) (fun p hp => mem_image_of_mem pos hp)
      (fun p => ∑ q ∈ P, if pos p = pos q then t p.1 * t q.1 else 0)]
    apply sum_congr rfl; intro n _
    apply sum_congr rfl; intro p hp
    rw [mem_filter] at hp
    rw [sum_filter]; apply sum_congr rfl; intro q _
    by_cases h : pos q = n
    · rw [if_pos (by rw [hp.2, h]), if_pos h]
    · rw [if_neg (by rw [hp.2]; exact Ne.symm h), if_neg h]
  -- the coefficient on (X, 2X]
  have hshift : ∀ n ∈ Ioc X (2 * X), ∀ a : Fin k → Fin L, Erdos10.E1.fixedShift k L a ≤ n := by
    intro n hn a
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; unfold Erdos10.E1.fixedShift; simp
    · have := le_trans (Nat.mul_le_mul_left 4 (E7.FL2.fixedShift_le k L a)) (E7.FL2.box_le k X hk hX)
      have := (mem_Ioc.mp hn).1; omega
  have hcoef : ∀ n ∈ Ioc X (2 * X), c n = ∑ a : Fin k → Fin L, t (n - Erdos10.E1.fixedShift k L a) := by
    intro n hn
    simp only [c, P]
    rw [sum_filter, sum_product_right]
    apply sum_congr rfl; intro a _
    rw [← sum_filter]
    have hsa := hshift n hn a
    by_cases hm : n - Erdos10.E1.fixedShift k L a ∈ E7.Scale.Ip X
    · rw [show (E7.Scale.Ip X).filter (fun m => pos (m, a) = n) = {n - Erdos10.E1.fixedShift k L a} by
        ext m; simp only [mem_filter, mem_singleton, pos]; constructor
        · rintro ⟨_, h⟩; omega
        · rintro rfl; exact ⟨hm, by omega⟩]
      rw [sum_singleton]
    · rw [show (E7.Scale.Ip X).filter (fun m => pos (m, a) = n) = ∅ by
        ext m; simp only [mem_filter, notMem_empty, iff_false, not_and, pos]
        intro hm' h; apply hm; rw [show n - Erdos10.E1.fixedShift k L a = m by omega]; exact hm']
      rw [sum_empty]
      by_contra h0
      exact hm (ht _ (Ne.symm h0))
  -- assemble
  have hle : ∑ n ∈ Ioc X (2 * X), c n ^ 2 ≤ ∑ n ∈ P.image pos, c n ^ 2 := by
    calc ∑ n ∈ Ioc X (2 * X), c n ^ 2 ≤ ∑ n ∈ Ioc X (2 * X) ∪ P.image pos, c n ^ 2 :=
          sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ∑ n ∈ P.image pos, c n ^ 2 := by
          symm
          apply sum_subset subset_union_right
          intro n _ hn
          have : P.filter (fun p => pos p = n) = ∅ := by
            ext p; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hp h; exact hn (h ▸ mem_image_of_mem pos hp)
          simp only [c, this, sum_empty]; ring
  calc ∑ n ∈ Ioc X (2 * X), (∑ a : Fin k → Fin L, t (n - Erdos10.E1.fixedShift k L a)) ^ 2
      = ∑ n ∈ Ioc X (2 * X), c n ^ 2 := sum_congr rfl (fun n hn => by rw [hcoef n hn])
    _ ≤ ∑ n ∈ P.image pos, c n ^ 2 := hle
    _ = ∫ α in (0 : ℝ)..1, ‖W α‖ ^ 2 := by rw [hint, hgroup]
    _ = _ := by
        apply intervalIntegral.integral_congr; intro α _; simp only; rw [hW]

end E7.P1
