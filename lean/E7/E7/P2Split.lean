import E7.P1Parseval

/-!
# E7 / Theorem 8.6, piece P2 (part 1): Parseval for `T` and the level split

`parseval_T`: `∫_0^1 |Σ_{m∈S} t(m)e(mα)|² dα = Σ_{m∈S} t(m)²`.
`split_bound`: if `|T|² ≤ M` pointwise then
`∫_0^1 |T|²|U|^{2k} ≤ (λL)^{2k} ∫_0^1 |T|² + L^{2k} M · meas{α ∈ [0,1) : |U(α)| ≥ λL}`.
-/

open Finset BigOperators MeasureTheory E7.Char

namespace E7.P2

theorem parseval_T (S : Finset ℕ) (t : ℕ → ℝ) :
    ∫ α in (0 : ℝ)..1, ‖∑ m ∈ S, (t m : ℂ) * ee (m * α)‖ ^ 2 = ∑ m ∈ S, t m ^ 2 := by
  have hc : ∀ α : ℝ, ((‖∑ m ∈ S, (t m : ℂ) * ee (m * α)‖ ^ 2 : ℝ) : ℂ) = ∑ p ∈ S, ∑ q ∈ S,
      ((t p * t q : ℝ) : ℂ) * ee ((((p : ℤ) - (q : ℤ) : ℤ) : ℝ) * α) := by
    intro α
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    apply sum_congr rfl; intro p _; apply sum_congr rfl; intro q _
    rw [map_mul, Complex.conj_ofReal, ← ee_neg]
    push_cast
    rw [show ((t p : ℂ) * ee ((p : ℝ) * α)) * ((t q : ℂ) * ee (-((q : ℝ) * α))) =
        (t p : ℂ) * t q * (ee ((p : ℝ) * α) * ee (-((q : ℝ) * α))) by ring, ← ee_add]
    congr 2; ring
  have hR : ((∫ α in (0 : ℝ)..1, ‖∑ m ∈ S, (t m : ℂ) * ee (m * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ S, ∑ q ∈ S, if p = q then ((t p * t q : ℝ) : ℂ) else 0 := by
    rw [← intervalIntegral.integral_ofReal]
    simp_rw [hc]
    rw [intervalIntegral.integral_finsetSum (fun p _ => ?_)]
    · apply sum_congr rfl; intro p _
      rw [intervalIntegral.integral_finsetSum (fun q _ => ?_)]
      · apply sum_congr rfl; intro q _
        rw [intervalIntegral.integral_const_mul, E7.P1.integral_ee_int]
        by_cases h : p = q
        · rw [if_pos (by omega), if_pos h, mul_one]
        · rw [if_neg (by omega), if_neg h, mul_zero]
      · exact (continuous_const.mul (E7.P1.ee_cont _)).intervalIntegrable _ _
    · exact (continuous_finsetSum _ (fun q _ => continuous_const.mul (E7.P1.ee_cont _))).intervalIntegrable _ _
  have e : ∑ p ∈ S, ∑ q ∈ S, (if p = q then ((t p * t q : ℝ) : ℂ) else 0) = ((∑ m ∈ S, t m ^ 2 : ℝ) : ℂ) := by
    push_cast
    apply sum_congr rfl; intro p hp
    rw [sum_ite_eq S p (fun q => ((t p : ℂ) * t q)), if_pos hp]; ring
  rw [e] at hR
  exact_mod_cast hR

lemma Usum_cont (L : ℕ) : Continuous (E7.Level.Usum L) := by
  unfold E7.Level.Usum
  exact continuous_finsetSum _ (fun a _ => E7.P1.ee_cont _)

lemma norm_Usum_le (L : ℕ) (α : ℝ) : ‖E7.Level.Usum L α‖ ≤ L := by
  unfold E7.Level.Usum
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_ee, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one, le_refl]

theorem split_bound (L k : ℕ) (T : ℝ → ℂ) (hT : Continuous T) (lam M : ℝ) (hlam : 0 < lam)
    (hM : ∀ α, ‖T α‖ ^ 2 ≤ M) :
    ∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤
      (lam * L) ^ (2 * k) * (∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2) +
        (L : ℝ) ^ (2 * k) * M * (volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖}).toReal := by
  set E := {α : ℝ | lam * L ≤ ‖E7.Level.Usum L α‖}
  have hE : MeasurableSet E := (isClosed_le continuous_const (Usum_cont L).norm).measurableSet
  have hM0 : 0 ≤ M := le_trans (sq_nonneg _) (hM 0)
  set g : ℝ → ℝ := fun α => (lam * L) ^ (2 * k) * ‖T α‖ ^ 2 + E.indicator (fun _ => (L : ℝ) ^ (2 * k) * M) α
  have hpt : ∀ α, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ g α := by
    intro α
    simp only [g]
    by_cases hα : α ∈ E
    · rw [Set.indicator_of_mem hα]
      have h1 : ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ (L : ℝ) ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg _) (norm_Usum_le L α) _
      have h2 : 0 ≤ (lam * L) ^ (2 * k) * ‖T α‖ ^ 2 := by positivity
      have : ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ M * (L : ℝ) ^ (2 * k) :=
        mul_le_mul (hM α) h1 (by positivity) hM0
      linarith
    · rw [Set.indicator_of_notMem hα, add_zero]
      have hlt : ‖E7.Level.Usum L α‖ < lam * L := lt_of_not_ge hα
      have h1 : ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ (lam * L) ^ (2 * k) := pow_le_pow_left₀ (norm_nonneg _) hlt.le _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
  have hcont1 : Continuous (fun α => ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k)) :=
    (hT.norm.pow 2).mul ((Usum_cont L).norm.pow _)
  have hcont2 : Continuous (fun α => (lam * L) ^ (2 * k) * ‖T α‖ ^ 2) := continuous_const.mul (hT.norm.pow 2)
  have hind : IntervalIntegrable (E.indicator (fun _ => (L : ℝ) ^ (2 * k) * M)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (integrableOn_const (by simp)).indicator hE
  have hmono : ∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) ≤ ∫ α in (0 : ℝ)..1, g α :=
    intervalIntegral.integral_mono_on zero_le_one (hcont1.intervalIntegrable _ _)
      ((hcont2.intervalIntegrable _ _).add hind) (fun α _ => hpt α)
  refine hmono.trans (le_of_eq_of_le (intervalIntegral.integral_add (hcont2.intervalIntegrable _ _) hind) ?_)
  rw [intervalIntegral.integral_const_mul]
  apply add_le_add le_rfl
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  -- `Ioc 0 1 ∩ E ⊆ (Ico 0 1 ∩ E) ∪ {1}`
  have hsub : Set.Ioc (0 : ℝ) 1 ∩ E ⊆ {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖} ∪ {1} := by
    rintro α ⟨⟨h0, h1⟩, hE'⟩
    rcases lt_or_eq_of_le h1 with h | h
    · exact Or.inl ⟨⟨h0.le, h⟩, hE'⟩
    · exact Or.inr h
  have hfin : volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖} ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
      (measure_mono (fun α hα => hα.1))
  rw [measureReal_def]
  apply ENNReal.toReal_mono hfin
  calc volume (Set.Ioc (0 : ℝ) 1 ∩ E) ≤ volume ({α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖} ∪ {1}) :=
        measure_mono hsub
    _ ≤ volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖} + volume ({1} : Set ℝ) := measure_union_le _ _
    _ = _ := by rw [Real.volume_singleton, add_zero]

end E7.P2
