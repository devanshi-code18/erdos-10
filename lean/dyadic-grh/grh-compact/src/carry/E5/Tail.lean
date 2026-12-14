import E5.Point

/-!
# Step 3: the model tail `Σ_{3 ≤ r ≤ Q} μ(r)/φ(r) Σ_{(b,r)=1} ŵ(b/r)`

Split at `2^{t₁}`: pointwise decay below (`what_pointwise`), dyadic blocks `(2^t, 2^{t+1}]` above, each
bounded by the certificate over the `2^{−2t−2}`-separated reduced fractions (`sum_separated`) and
`1/φ(r) ≤ √2·2^{−t/2}` (`totient_lower`).
-/

namespace E5

open Real Finset ArithmeticFunction

lemma card_coprime_eq_totient (r : ℕ) : ((range r).filter (fun b => Nat.Coprime b r)).card = Nat.totient r := by
  rw [Nat.totient]; congr 1; apply filter_congr; intro b _; exact Nat.coprime_comm

lemma moebius_abs_le (r : ℕ) : |((moebius r : ℤ) : ℝ)| ≤ 1 := by
  have := abs_moebius_le_one (n := r)
  exact_mod_cast this

/-- reduced fractions are determined by their value -/
lemma frac_inj {b r b' r' : ℕ} (hr : 0 < r) (hr' : 0 < r') (h1 : Nat.Coprime b r) (h2 : Nat.Coprime b' r')
    (he : (b : ℝ) / r = b' / r') : b = b' ∧ r = r' := by
  have hc : b * r' = b' * r := by
    have : (b : ℝ) * r' = b' * r := by field_simp at he; linarith
    exact_mod_cast this
  have d1 : r ∣ r' := by
    have : r ∣ b * r' := ⟨b', by rw [hc]; ring⟩
    exact (Nat.Coprime.symm h1).dvd_of_dvd_mul_left this
  have d2 : r' ∣ r := by
    have : r' ∣ b' * r := ⟨b, by rw [← hc]; ring⟩
    exact (Nat.Coprime.symm h2).dvd_of_dvd_mul_left this
  have hrr : r = r' := Nat.dvd_antisymm d1 d2
  subst hrr
  refine ⟨?_, rfl⟩
  exact Nat.eq_of_mul_eq_mul_right hr (by linarith [hc])

/-- the dyadic block of reduced fractions -/
noncomputable def fracBlock (t : ℕ) : Finset ℝ :=
  ((Ioc (2 ^ t) (2 ^ (t + 1))).sigma (fun r => (range r).filter (fun b => Nat.Coprime b r))).image
    (fun x => (x.2 : ℝ) / x.1)

lemma fracBlock_sum (t : ℕ) (F : ℝ → ℝ) :
    ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), F (b / r) =
      ∑ x ∈ fracBlock t, F x := by
  unfold fracBlock
  rw [sum_image, sum_sigma]
  rintro ⟨r, b⟩ hx ⟨r', b'⟩ hx' he
  simp only [mem_coe, mem_sigma, mem_Ioc, mem_filter, mem_range] at hx hx'
  simp only at he
  obtain ⟨h1, h2⟩ := frac_inj (lt_of_le_of_lt (Nat.zero_le _) hx.1.1)
    (lt_of_le_of_lt (Nat.zero_le _) hx'.1.1) hx.2.2 hx'.2.2 he
  subst h1 h2; rfl

lemma fracBlock_props (t : ℕ) :
    (∀ x ∈ fracBlock t, 0 ≤ x ∧ x < 1) ∧
    (∀ x ∈ fracBlock t, ∀ y ∈ fracBlock t, x ≠ y → (2 : ℝ)⁻¹ ^ (2 * t + 2) ≤ |x - y|) := by
  constructor
  · intro x hx
    unfold fracBlock at hx
    obtain ⟨⟨r, b⟩, hm, rfl⟩ := mem_image.1 hx
    simp only [mem_sigma, mem_Ioc, mem_filter, mem_range] at hm
    have hr : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm.1.1
    refine ⟨by positivity, ?_⟩
    rw [div_lt_one hr]; exact_mod_cast hm.2.1
  · intro x hx y hy hne
    unfold fracBlock at hx hy
    obtain ⟨⟨r, b⟩, hm, rfl⟩ := mem_image.1 hx
    obtain ⟨⟨r', b'⟩, hm', rfl⟩ := mem_image.1 hy
    simp only [mem_sigma, mem_Ioc, mem_filter, mem_range] at hm hm'
    simp only at hne ⊢
    have hr : (0 : ℝ) < r := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm.1.1
    have hr' : (0 : ℝ) < r' := by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hm'.1.1
    have hnum : (b : ℤ) * r' - b' * r ≠ 0 := by
      intro h0; apply hne
      have : (b : ℝ) * r' = b' * r := by
        have : ((b * r' : ℤ) : ℝ) = ((b' * r : ℤ) : ℝ) := by rw [show (b : ℤ) * r' = b' * r by linarith]
        push_cast at this; exact this
      field_simp; linarith
    have e : (b : ℝ) / r - b' / r' = (((b : ℤ) * r' - b' * r : ℤ) : ℝ) / (r * r') := by
      push_cast; field_simp
    rw [e, abs_div, abs_of_pos (show (0 : ℝ) < r * r' by positivity)]
    have h1 : (1 : ℝ) ≤ |(((b : ℤ) * r' - b' * r : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hnum
    have hrr : (r : ℝ) * r' ≤ 2 ^ (2 * t + 2) := by
      have a : (r : ℝ) ≤ 2 ^ (t + 1) := by exact_mod_cast hm.1.2
      have b2 : (r' : ℝ) ≤ 2 ^ (t + 1) := by exact_mod_cast hm'.1.2
      calc (r : ℝ) * r' ≤ 2 ^ (t + 1) * 2 ^ (t + 1) := mul_le_mul a b2 hr'.le (by positivity)
        _ = 2 ^ (2 * t + 2) := by rw [← pow_add]; congr 1; ring
    rw [le_div_iff₀ (by positivity), inv_pow]
    calc (2 ^ (2 * t + 2) : ℝ)⁻¹ * (r * r') ≤ (2 ^ (2 * t + 2) : ℝ)⁻¹ * 2 ^ (2 * t + 2) :=
          mul_le_mul_of_nonneg_left hrr (by positivity)
      _ = 1 := by field_simp
      _ ≤ _ := h1

end E5

namespace E5

open Real Finset ArithmeticFunction

lemma inv_totient_le (r t : ℕ) (hr : 2 ^ t < r) : 1 / (Nat.totient r : ℝ) ≤ √2 * (√2)⁻¹ ^ t := by
  have hr1 : 1 ≤ r := by have := Nat.one_le_two_pow (n := t); omega
  have hφ : 0 < Nat.totient r := Nat.totient_pos.2 (by omega)
  have hφ' : (0 : ℝ) < Nat.totient r := by exact_mod_cast hφ
  have hlow := totient_lower r
  have hrt : (2 : ℝ) ^ t < r := by exact_mod_cast hr
  -- φ² ≥ r/2 > 2^t/2, so φ ≥ (√2)^t/√2
  have h2 : ((√2) ^ t / √2) ^ 2 ≤ (Nat.totient r : ℝ) ^ 2 := by
    rw [div_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)]
    linarith
  have h3 : (√2) ^ t / √2 ≤ (Nat.totient r : ℝ) :=
    (pow_le_pow_iff_left₀ (by positivity) hφ'.le two_ne_zero).1 h2
  rw [div_le_iff₀ hφ']
  have hs : 0 < √2 := by positivity
  calc (1 : ℝ) = √2 * (√2)⁻¹ ^ t * ((√2) ^ t / √2) := by
        rw [inv_pow]; field_simp
    _ ≤ √2 * (√2)⁻¹ ^ t * Nat.totient r := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- **Step 3 tail, explicit form.** -/
theorem model_tail (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1) (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L Q t₁ T₂ : ℕ) (ht₁ : 1 ≤ t₁) (hQ : Q ≤ 2 ^ (T₂ + 1))
    (hT₂ : 2 * T₂ + 2 ≤ L) :
    ‖∑ r ∈ Icc 3 Q, ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r)‖ ≤
      2 ^ t₁ * rho4 q ^ ((L - 1) / t₁) +
      ∑ t ∈ Ico t₁ (T₂ + 1), √2 * (√2)⁻¹ ^ t *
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
    have hw : ∀ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ √2 * (√2)⁻¹ ^ t *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r))‖ := by
      intro r hr
      simp only [mem_Ioc] at hr
      simp only [a]
      apply mul_le_mul (inv_totient_le r t hr.1) _ (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
      exact sum_le_sum fun b _ => norm_what_le hq0 hq1 L _ hL _
    calc ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), a r ≤ ∑ r ∈ Ioc (2 ^ t) (2 ^ (t + 1)), √2 * (√2)⁻¹ ^ t *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * (b / r))‖ :=
          sum_le_sum hw
      _ = √2 * (√2)⁻¹ ^ t * ∑ x ∈ fracBlock t, ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x)‖ := by
          rw [← mul_sum, fracBlock_sum t (fun x => ∏ j ∈ range (2 * t + 2), ‖g q (2 ^ j * x)‖)]
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          obtain ⟨p1, p2⟩ := fracBlock_props t
          exact sum_separated P E h hLo hHi hc hp q hqlo hqhi (2 * t + 2) (fracBlock t) p1 p2

end E5
