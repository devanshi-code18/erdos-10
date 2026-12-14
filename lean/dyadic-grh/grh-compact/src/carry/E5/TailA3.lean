import E5.A3main

/-!
# Theorem 6.14 (A‴): the model tail with `φ(n) ≥ c n^{1−ε}`, and the decay bookkeeping constants
-/

namespace E5

open Real Finset ArithmeticFunction

/-- **Step 3 tail, explicit form, with a general `1/φ` bound** (`1/φ(r) ≤ A ρ^t` on `(2^t, 2^{t+1}]`). -/
theorem model_tail_gen (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ)
    (hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρ ^ t) (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1) (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L Q t₁ T₂ : ℕ) (ht₁ : 1 ≤ t₁) (hQ : Q ≤ 2 ^ (T₂ + 1))
    (hT₂ : 2 * T₂ + 2 ≤ L) :
    ‖∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r)‖ ≤
      2 ^ t₁ * rho4 q ^ ((L - 1) / t₁) +
      ∑ t ∈ Ico t₁ (T₂ + 1), A * ρ ^ t *
        ((2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD) ^ (2 * t + 2)) := by
  set a : ℕ → ℝ := fun r => (1 / (Nat.totient r : ℝ)) *
    ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ‖what q L (b / r)‖ with ha
  set a' : ℕ → ℝ := fun r => if moebius r = 0 then 0 else a r
  have ha0 : ∀ r, 0 ≤ a r := fun r => mul_nonneg (by positivity) (sum_nonneg fun _ _ => norm_nonneg _)
  have ha'0 : ∀ r, 0 ≤ a' r := fun r => by simp only [a']; split_ifs <;> simp [ha0]
  have ha'le : ∀ r, a' r ≤ a r := fun r => by simp only [a']; split_ifs <;> simp [ha0]
  -- termwise
  have hterm : ‖∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
      ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r)‖ ≤ ∑ r ∈ Icc 3 Q, a' r := by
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
      have hs := norm_sum_le ((range r).filter (fun b => Nat.Coprime b r)) (fun b => what q L (b / r))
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
    have hb : ∀ r ∈ Icc 3 (2 ^ t₁), a' r ≤ rho4 q ^ ((L - 1) / t₁) := by
      intro r hr
      simp only [mem_Icc] at hr
      simp only [a']
      split_ifs with hm
      · exact pow_nonneg (Real.sqrt_nonneg _) _
      · have hsf : Squarefree r := moebius_ne_zero_iff_squarefree.1 hm
        have hφ : (0 : ℝ) < Nat.totient r := by exact_mod_cast Nat.totient_pos.2 (by omega)
        simp only [a]
        have : ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ‖what q L (b / r)‖ ≤
            (Nat.totient r : ℝ) * rho4 q ^ ((L - 1) / t₁) := by
          calc _ ≤ ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), rho4 q ^ ((L - 1) / t₁) := by
                apply sum_le_sum; intro b hb
                simp only [mem_filter] at hb
                exact what_pointwise hq0 hq1 b r hr.1 hsf hb.2 t₁ ht₁ hr.2 L
            _ = _ := by rw [sum_const, card_coprime_eq_totient, nsmul_eq_mul]
        calc 1 / (Nat.totient r : ℝ) * _ ≤ 1 / (Nat.totient r : ℝ) * ((Nat.totient r : ℝ) * rho4 q ^ ((L - 1) / t₁)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by field_simp
    calc ∑ r ∈ Icc 3 (2 ^ t₁), a' r ≤ ∑ r ∈ Icc 3 (2 ^ t₁), rho4 q ^ ((L - 1) / t₁) := sum_le_sum hb
      _ = (Icc 3 (2 ^ t₁)).card * rho4 q ^ ((L - 1) / t₁) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ t₁ * rho4 q ^ ((L - 1) / t₁) := by
          apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Real.sqrt_nonneg _) _)
          have : (Icc 3 (2 ^ t₁)).card ≤ 2 ^ t₁ := by simp
          exact_mod_cast this
  · -- a dyadic block
    simp only [mem_Ico] at ht
    have hL : 2 * t + 2 ≤ L := by omega
    have hw : ∀ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ A * ρ ^ t *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r))‖ := by
      intro r hr
      simp only [mem_Ioc] at hr
      simp only [a]
      apply mul_le_mul (hinv r t hr.1) _ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact sum_le_sum fun b _ => norm_what_le hq0 hq1 L _ hL _
    calc ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), A * ρ ^ t *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r))‖ :=
          sum_le_sum hw
      _ = A * ρ ^ t * ∑ x ∈ fracBlock t, ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x)‖ := by
          rw [← mul_sum, fracBlock_sum t (fun x => ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x)‖)]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          obtain ⟨p1, p2⟩ := fracBlock_props t
          exact sum_separated P E h hLo hHi hc hp q hqlo hqhi (2 * t + 2) (fracBlock t) p1 p2

/-! ## The pointwise piece for a general endpoint `Q1` -/

noncomputable def r4m (Q1 : ℝ) : ℝ := √(1 - 2 * Q1 * (1 - Q1))

lemma rho4_le_r4m (Q1 : ℝ) (hQ : 1 / 2 ≤ Q1) (hQ1 : Q1 ≤ 1) {q : ℝ} (hlo : 1 - Q1 ≤ q) (hhi : q ≤ Q1) :
    rho4 q ≤ r4m Q1 := by
  unfold rho4 r4m; apply Real.sqrt_le_sqrt; nlinarith

lemma r4m_pos (Q1 : ℝ) : 0 < r4m Q1 := by
  unfold r4m; apply Real.sqrt_pos.2; nlinarith [sq_nonneg (Q1 - 1 / 2)]

lemma r4m_le_one (Q1 : ℝ) (hQ : 1 / 2 ≤ Q1) (hQ1 : Q1 ≤ 1) : r4m Q1 ≤ 1 := by
  unfold r4m; rw [Real.sqrt_le_one]; nlinarith

lemma r4m_sq (Q1 : ℝ) : r4m Q1 ^ 2 = 1 - 2 * Q1 * (1 - Q1) := by
  unfold r4m; rw [Real.sq_sqrt]; nlinarith [sq_nonneg (Q1 - 1 / 2)]

/-- the pointwise piece -/
lemma decay_point_gen (Q1 : ℝ) (hQ : 1 / 2 ≤ Q1) (hQ1 : Q1 ≤ 1) {q : ℝ} (hlo : 1 - Q1 ≤ q) (hhi : q ≤ Q1) (L : ℕ) (hL : 16 ≤ L) :
    (2 : ℝ) ^ (Nat.sqrt L / 2) * rho4 q ^ ((L - 1) / (Nat.sqrt L / 2)) ≤
      (√2 * r4m Q1 ^ 2) ^ Nat.sqrt L / r4m Q1 ^ 2 := by
  set s := Nat.sqrt L
  set t := s / 2
  have hs4 : 4 ≤ s := by
    have : 4 ≤ Nat.sqrt 16 := by norm_num [Nat.sqrt]
    exact this.trans (Nat.sqrt_le_sqrt hL)
  have ht1 : 1 ≤ t := by omega
  have hss : s * s ≤ L := Nat.sqrt_le L
  have hdiv : 2 * s - 2 ≤ (L - 1) / t := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have : (2 * s - 2) * t ≤ s * (s - 1) := by
      have h2t : 2 * t ≤ s := Nat.mul_div_le s 2
      calc (2 * s - 2) * t = 2 * t * (s - 1) := by
            rw [show 2 * s - 2 = 2 * (s - 1) by omega]; ring
        _ ≤ s * (s - 1) := Nat.mul_le_mul_right _ h2t
    have : s * (s - 1) ≤ L - 1 := by
      have : s * (s - 1) + s = s * s := by
        cases s with
        | zero => omega
        | succ k => simp [Nat.succ_sub_one]; ring
      omega
    omega
  have hr0 : 0 ≤ rho4 q := Real.sqrt_nonneg _
  have hrm := rho4_le_r4m Q1 hQ hQ1 hlo hhi
  have hm0 := r4m_pos Q1
  have hrm1 : r4m Q1 ≤ 1 := r4m_le_one Q1 hQ hQ1
  have h1 : rho4 q ^ ((L - 1) / t) ≤ r4m Q1 ^ (2 * s - 2) := by
    calc rho4 q ^ ((L - 1) / t) ≤ r4m Q1 ^ ((L - 1) / t) := pow_le_pow_left₀ hr0 hrm _
      _ ≤ r4m Q1 ^ (2 * s - 2) := pow_le_pow_of_le_one hm0.le hrm1 hdiv
  have h2 : (2 : ℝ) ^ t ≤ (√2) ^ s := by
    calc (2 : ℝ) ^ t = (√2) ^ (2 * t) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
      _ ≤ (√2) ^ s := pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (Nat.mul_div_le s 2)
  have h3 : r4m Q1 ^ (2 * s - 2) = (r4m Q1 ^ 2) ^ s / r4m Q1 ^ 2 := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_mul, show 2 * s - 2 + 2 = 2 * s by omega]
  calc (2 : ℝ) ^ t * rho4 q ^ ((L - 1) / t) ≤ (√2) ^ s * r4m Q1 ^ (2 * s - 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = (√2 * r4m Q1 ^ 2) ^ s / r4m Q1 ^ 2 := by rw [h3, mul_pow]; ring


end E5
