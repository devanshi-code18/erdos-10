import E5.PointT

/-!
# Theorem 6.14 for complex tilts: the model tail
-/

namespace E5

open Real Finset ArithmeticFunction

theorem model_tailT (ψ : ℝ) (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρ ^ t) (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1) (hq₁1 : (P.qn : ℝ) / P.qd ≤ 1) (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hrho : rho4 q + 2 * π * |ψ| ≤ 1) (L Q t₁ T₂ : ℕ) (ht₁ : 1 ≤ t₁) (hQ : Q ≤ 2 ^ (T₂ + 1))
    (hT₂ : 2 * T₂ + 2 ≤ L) :
    ‖∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r)‖ ≤
      2 ^ t₁ * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) +
      ∑ t ∈ Ico t₁ (T₂ + 1), A * ρ ^ t *
        ((2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD + 2 * (2 * π * |ψ|) * ((hHi : ℝ) / hLo)) ^ (2 * t + 2)) := by
  set a : ℕ → ℝ := fun r => (1 / (Nat.totient r : ℝ)) *
    ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ‖whatT q ψ L (b / r)‖ with ha
  set a' : ℕ → ℝ := fun r => if moebius r = 0 then 0 else a r
  have ha0 : ∀ r, 0 ≤ a r := fun r => mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  have ha'0 : ∀ r, 0 ≤ a' r := fun r => by simp only [a']; split_ifs <;> simp [ha0]
  have ha'le : ∀ r, a' r ≤ a r := fun r => by simp only [a']; split_ifs <;> simp [ha0]
  -- termwise
  have hterm : ‖∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
      ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r)‖ ≤ ∑ r ∈ Icc 3 Q, a' r := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    simp only [a']
    split_ifs with hm
    · simp [hm]
    · rw [norm_mul, norm_div]
      have h1 : ‖((moebius r : ℤ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_intCast]; exact moebius_abs_le r
      have h2 : ‖(Nat.totient r : ℂ)‖ = (Nat.totient r : ℝ) := by rw [Complex.norm_natCast]
      rw [h2]
      simp only [a]
      have hs := norm_sum_le ((range r).filter (fun b => Nat.Coprime b r)) (fun b => whatT q ψ L (b / r))
      exact mul_le_mul (div_le_div_of_nonneg_right h1 (by positivity)) hs (norm_nonneg _) (by positivity)
  refine hterm.trans ?_
  -- cover Icc 3 Q
  set blocks := (Ico t₁ (T₂ + 1)).biUnion (fun t => Ioc (2 ^ t) (2 ^ (t + 1)))
  have hcover : Icc 3 Q ⊆ Icc 3 (2 ^ t₁) ∪ blocks := by
    intro r hr
    simp only [mem_Icc] at hr
    rw [mem_union]
    by_cases hs : r ≤ 2 ^ t₁
    · left; simp only [mem_Icc]; omega
    · right
      push Not at hs
      simp only [blocks, mem_biUnion, mem_Ico, mem_Ioc]
      refine ⟨Nat.log 2 (r - 1), ⟨?_, ?_⟩, ?_, ?_⟩
      · apply Nat.le_log_of_pow_le (by norm_num); omega
      · have : r - 1 < 2 ^ (T₂ + 1) := by omega
        have := Nat.log_lt_of_lt_pow (by omega) this
        omega
      · have := Nat.pow_log_le_self 2 (show r - 1 ≠ 0 by omega); omega
      · have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (r - 1); omega
  have hsum : ∑ r ∈ Icc 3 Q, a' r ≤ ∑ r ∈ Icc 3 (2 ^ t₁), a' r + ∑ t ∈ Ico t₁ (T₂ + 1),
      ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r := by
    calc ∑ r ∈ Icc 3 Q, a' r ≤ ∑ r ∈ Icc 3 (2 ^ t₁) ∪ blocks, a' r :=
          sum_le_sum_of_subset_of_nonneg hcover (fun r _ _ => ha'0 r)
      _ ≤ ∑ r ∈ Icc 3 (2 ^ t₁), a' r + ∑ r ∈ blocks, a' r := by
          rw [← sum_union_inter]; linarith [sum_nonneg (fun r (_ : r ∈ Icc 3 (2 ^ t₁) ∩ blocks) => ha'0 r)]
      _ = ∑ r ∈ Icc 3 (2 ^ t₁), a' r + ∑ t ∈ Ico t₁ (T₂ + 1), ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a' r := by
          have hdisj : (↑(Ico t₁ (T₂ + 1)) : Set ℕ).PairwiseDisjoint (fun t => Ioc (2 ^ t) (2 ^ (t + 1))) := by
            intro t _ t' _ hne
            simp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro r h1 h2
            simp only [mem_Ioc] at h1 h2
            rcases lt_or_gt_of_ne hne with h | h
            · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show t + 1 ≤ t' by omega); omega
            · have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (show t' + 1 ≤ t by omega); omega
          rw [sum_biUnion hdisj]
      _ ≤ _ := add_le_add le_rfl (sum_le_sum fun t _ => sum_le_sum fun r _ => ha'le r)
  refine hsum.trans (add_le_add ?_ (sum_le_sum fun t ht => ?_))
  · -- small moduli: pointwise decay
    have hb : ∀ r ∈ Icc 3 (2 ^ t₁), a' r ≤ (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := by
      intro r hr
      simp only [mem_Icc] at hr
      simp only [a']
      split_ifs with hm
      · exact pow_nonneg (by have := Real.sqrt_nonneg (1 - 2 * q * (1 - q)); unfold rho4; positivity) _
      · have hsf : Squarefree r := moebius_ne_zero_iff_squarefree.1 hm
        have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 (by omega)
        simp only [a]
        have : ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ‖whatT q ψ L (b / r)‖ ≤
            (Nat.totient r : ℝ) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := by
          calc _ ≤ ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := by
                apply sum_le_sum; intro b hb
                simp only [mem_filter] at hb
                exact whatT_pointwise ψ hq0 hq1 hrho b r hr.1 hsf hb.2 t₁ ht₁ hr.2 L
            _ = _ := by rw [sum_const, card_coprime_eq_totient, nsmul_eq_mul]
        calc 1 / (Nat.totient r : ℝ) * _ ≤ 1 / (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by field_simp
    calc ∑ r ∈ Icc 3 (2 ^ t₁), a' r ≤ ∑ r ∈ Icc 3 (2 ^ t₁), (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := sum_le_sum hb
      _ = (Icc 3 (2 ^ t₁)).card * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ t₁ * (rho4 q + 2 * π * |ψ|) ^ ((L - 1) / t₁) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (by have := Real.sqrt_nonneg (1 - 2 * q * (1 - q)); unfold rho4; positivity) _)
          have : (Icc 3 (2 ^ t₁)).card ≤ 2 ^ t₁ := by simp
          exact_mod_cast this
  · -- a dyadic block
    simp only [mem_Ico] at ht
    have hL : 2 * t + 2 ≤ L := by omega
    have hw : ∀ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ A * ρ ^ t *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r) + ψ)‖ := by
      intro r hr
      simp only [mem_Ioc] at hr
      simp only [a]
      apply mul_le_mul (hinv r t hr.1) _ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact sum_le_sum fun b _ => norm_whatT_le ψ hq0 hq1 L _ hL _
    calc ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), A * ρ ^ t *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r) + ψ)‖ :=
          sum_le_sum hw
      _ = A * ρ ^ t * ∑ x ∈ fracBlock t, ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x + ψ)‖ := by
          rw [← mul_sum, fracBlock_sum t (fun x => ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x + ψ)‖)]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          obtain ⟨p1, p2⟩ := fracBlock_props t
          exact sum_separatedT P E h hLo hHi hc hp hq₁1 q ψ hqlo hqhi (2 * t + 2) (fracBlock t) p1 p2

end E5
