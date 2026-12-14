import E5.A3pnt

/-!
# Theorem 6.14 for complex tilts: perturbed certificates
-/

namespace E5

open Real Finset

/-- the transfer sums for a general periodic weight `F` -/
noncomputable def BvarF (F : ℝ → ℝ) (b : ℕ) (u : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ b), ∏ i ∈ range b, F ((k + u k) / 2 ^ (i + 1))

lemma BvarF_nonneg (F : ℝ → ℝ) (hF : ∀ t, 0 ≤ F t) (b : ℕ) (u : ℕ → ℝ) : 0 ≤ BvarF F b u := by
  unfold BvarF; apply sum_nonneg; intro k _; apply prod_nonneg; intro i _; exact hF _

lemma prod_splitF (F : ℝ → ℝ) (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b k : ℕ) (c v x : ℝ)
    (hx : x = 2 * k + c + v) :
    ∏ i ∈ range (b + 1), F (x / 2 ^ (i + 1)) =
      (∏ i ∈ range b, F (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1))) * F ((c + v) / 2) := by
  subst hx
  rw [prod_range_succ']
  have h0 : ((2 * k : ℝ) + c + v) / 2 ^ (0 + 1) = (c + v) / 2 + k := by ring
  rw [h0, hper]
  have hp : ∏ i ∈ range b, F ((2 * (k : ℝ) + c + v) / 2 ^ (i + 1 + 1)) =
      ∏ i ∈ range b, F (((k : ℝ) + (c + v) / 2) / 2 ^ (i + 1)) :=
    prod_congr rfl (fun i _ => by rw [arg_eq])
  rw [hp]

theorem BvarF_succ (F : ℝ → ℝ) (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b : ℕ) (u : ℕ → ℝ) :
    BvarF F (b + 1) u =
      ∑ k ∈ range (2 ^ b), F (u (2 * k) / 2) * ∏ i ∈ range b, F ((k + u (2 * k) / 2) / 2 ^ (i + 1)) +
      ∑ k ∈ range (2 ^ b), F ((1 + u (2 * k + 1)) / 2) *
        ∏ i ∈ range b, F ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (i + 1)) := by
  unfold BvarF
  rw [show 2 ^ (b + 1) = 2 * 2 ^ b by ring, sum_range_two_mul]
  congr 1
  · apply sum_congr rfl; intro k _
    rw [prod_splitF F hper b k 0 (u (2 * k)) _ (by push_cast; ring), zero_add, mul_comm]
  · apply sum_congr rfl; intro k _
    rw [prod_splitF F hper b k 1 (u (2 * k + 1)) _ (by push_cast; ring), mul_comm]

/-- **Perturbed certificate.** If `0 ≤ F ≤ |g_{q₁}|^p + η` and `F` is `1`-periodic, the certificate gives
`Σ_k Π_i F((k + u_k)/2^{i+1}) ≤ 2^m (hHi/hLo) (λ + 2η hHi/hLo)^b`. -/
theorem cert_sound_F (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (F : ℝ → ℝ) (η : ℝ) (hη : 0 ≤ η) (hF0 : ∀ t, 0 ≤ F t)
    (hF : ∀ t, F t ≤ ‖g ((P.qn : ℝ) / P.qd) t‖ ^ ((P.pa : ℝ) / P.pb) + η)
    (hper : ∀ t : ℝ, ∀ k : ℕ, F (t + k) = F t) (b : ℕ) (u : ℕ → ℝ)
    (hu0 : ∀ k, 0 ≤ u k) (hu1 : ∀ k, u k < 1) :
    BvarF F b u ≤ (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) *
      ((P.lamN : ℝ) / P.lamD + 2 * η * ((hHi : ℝ) / hLo)) ^ b := by
  have hc' := hc
  unfold certOK at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hq⟩, hq2⟩, hqn⟩, hpb⟩, hS⟩, hlamD⟩, hLo1⟩, hent⟩, hrow⟩ := hc
  set n := 2 ^ P.m with hn
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
  set q₁ : ℝ := (P.qn : ℝ) / P.qd
  set p : ℝ := (P.pa : ℝ) / P.pb
  set lam : ℝ := (P.lamN : ℝ) / P.lamD
  set lam' : ℝ := lam + 2 * η * ((hHi : ℝ) / hLo)
  have hp0 : 0 ≤ p := by positivity
  have hLo' : (0 : ℝ) < hLo := by exact_mod_cast hLo1
  have hlam0 : 0 ≤ lam := by positivity
  have hlam'0 : 0 ≤ lam' := by positivity
  have hSpos : (0 : ℝ) < P.S := by exact_mod_cast hS
  have hlamD' : (0 : ℝ) < P.lamD := by exact_mod_cast hlamD
  have hHiLo : ∀ i < n, (hLo : ℝ) ≤ h i ∧ (h i : ℝ) ≤ hHi := by
    intro i hi
    exact ⟨by exact_mod_cast (hrow i hi).1.2, by exact_mod_cast (hrow i hi).2⟩
  have entry : ∀ t : ℝ, ∀ u : ℕ, u < 2 * n → (u : ℝ) / (2 * n) ≤ t →
      t ≤ ((u : ℝ) + 1) / (2 * n) →
      ‖g q₁ t‖ ^ p ≤ (E (if u < n then u else 2 * n - 1 - u) : ℝ) / P.S := by
    intro t u hu ht0 ht1
    have ha : (if u < n then u else 2 * n - 1 - u) < n := by split_ifs <;> omega
    exact entry_bound P E _ hm ha hq hq2 hqn hpb hS (hent _ ha) t (sin_sq_interval n u hn1 hu t ht0 ht1)
  have main : ∀ b : ℕ, ∀ i < n, ∀ u : ℕ → ℝ, (∀ k, (i : ℝ) / n ≤ u k ∧ u k < ((i : ℝ) + 1) / n) →
      BvarF F b u ≤ lam' ^ b * (h i : ℝ) / hLo := by
    intro b
    induction b with
    | zero =>
      intro i hi u _
      simp only [BvarF, pow_zero, range_one, sum_singleton, range_zero, prod_empty, one_mul]
      rw [le_div_iff₀ hLo', one_mul]
      exact (hHiLo i hi).1
    | succ b ih =>
      intro i hi u hu
      rw [BvarF_succ F hper]
      set u0 : ℕ → ℝ := fun k => u (2 * k) / 2
      set u1 : ℕ → ℝ := fun k => (1 + u (2 * k + 1)) / 2
      have hu0 : ∀ k, ((i / 2 : ℕ) : ℝ) / n ≤ u0 k ∧ u0 k < (((i / 2 : ℕ) : ℝ) + 1) / n := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k)
        simp only [u0]
        have hd : ((i / 2 : ℕ) : ℝ) * 2 ≤ i := by
          have := Nat.div_mul_le_self i 2; exact_mod_cast this
        have hd2 : (i : ℝ) + 1 ≤ ((i / 2 : ℕ) + 1 : ℝ) * 2 := by
          have : i + 1 ≤ (i / 2 + 1) * 2 := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn'] at a1; rw [lt_div_iff₀ hn'] at a2
        constructor
        · rw [div_le_iff₀ hn']; nlinarith
        · rw [lt_div_iff₀ hn']; nlinarith
      have hu1' : ∀ k, (((n + i) / 2 : ℕ) : ℝ) / n ≤ u1 k ∧ u1 k < ((((n + i) / 2 : ℕ) : ℝ) + 1) / n := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k + 1)
        simp only [u1]
        have hd : (((n + i) / 2 : ℕ) : ℝ) * 2 ≤ n + i := by
          have := Nat.div_mul_le_self (n + i) 2; exact_mod_cast this
        have hd2 : (n : ℝ) + i + 1 ≤ (((n + i) / 2 : ℕ) + 1 : ℝ) * 2 := by
          have : n + i + 1 ≤ ((n + i) / 2 + 1) * 2 := by omega
          exact_mod_cast this
        rw [div_le_iff₀ hn'] at a1; rw [lt_div_iff₀ hn'] at a2
        rw [div_le_iff₀ hn', lt_div_iff₀ hn']
        constructor <;> nlinarith
      have ih0 := ih (i / 2) (by omega) u0 hu0
      have ih1 := ih ((n + i) / 2) (by omega) u1 hu1'
      have e0 : ∀ k, F (u (2 * k) / 2) ≤ (E i : ℝ) / P.S + η := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k)
        have := entry (u (2 * k) / 2) i (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [div_le_iff₀ hn'] at a1; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [lt_div_iff₀ hn'] at a2; nlinarith)
        simp only [show i < n from hi, if_true] at this
        linarith [hF (u (2 * k) / 2)]
      have e1 : ∀ k, F ((1 + u (2 * k + 1)) / 2) ≤ (E (n - 1 - i) : ℝ) / P.S + η := by
        intro k
        obtain ⟨a1, a2⟩ := hu (2 * k + 1)
        have := entry ((1 + u (2 * k + 1)) / 2) (n + i) (by omega)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [div_le_iff₀ hn'] at a1; push_cast; nlinarith)
          (by rw [div_le_div_iff₀ (by positivity) (by positivity)]
              rw [lt_div_iff₀ hn'] at a2; push_cast; nlinarith)
        have hif : ¬ (n + i < n) := by omega
        simp only [hif, if_false] at this
        rw [show 2 * n - 1 - (n + i) = n - 1 - i by omega] at this
        linarith [hF ((1 + u (2 * k + 1)) / 2)]
      have s0 : ∑ k ∈ range (2 ^ b), F (u (2 * k) / 2) *
          ∏ j ∈ range b, F ((k + u (2 * k) / 2) / 2 ^ (j + 1)) ≤
          ((E i : ℝ) / P.S + η) * BvarF F b u0 := by
        unfold BvarF; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e0 k)
        apply prod_nonneg; intro j _; exact hF0 _
      have s1 : ∑ k ∈ range (2 ^ b), F ((1 + u (2 * k + 1)) / 2) *
          ∏ j ∈ range b, F ((k + (1 + u (2 * k + 1)) / 2) / 2 ^ (j + 1)) ≤
          ((E (n - 1 - i) : ℝ) / P.S + η) * BvarF F b u1 := by
        unfold BvarF; rw [mul_sum]
        apply sum_le_sum; intro k _
        apply mul_le_mul_of_nonneg_right (e1 k)
        apply prod_nonneg; intro j _; exact hF0 _
      have r := (hrow i hi).1.1
      simp only [rowOK, decide_eq_true_eq] at r
      have r' : (P.lamD : ℝ) * ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) ≤
          (P.lamN : ℝ) * P.S * h i := by exact_mod_cast r
      have hr2 : ((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) / P.S ≤ lam * h i := by
        simp only [lam]
        rw [div_le_iff₀ hSpos, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hlamD']; linarith
      have hh1 := hHiLo (i / 2) (by omega)
      have hh2 := hHiLo ((n + i) / 2) (by omega)
      have hhi := hHiLo i hi
      have hsumh : η * ((h (i / 2) : ℝ) + h ((n + i) / 2)) ≤ 2 * η * ((hHi : ℝ) / hLo) * h i := by
        have : ((h (i / 2) : ℝ) + h ((n + i) / 2)) ≤ 2 * hHi := by linarith [hh1.2, hh2.2]
        have h2 : (hHi : ℝ) ≤ ((hHi : ℝ) / hLo) * h i := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hLo']
          have : (0 : ℝ) ≤ hHi := Nat.cast_nonneg _
          nlinarith [hhi.1]
        nlinarith
      calc _ ≤ ((E i : ℝ) / P.S + η) * BvarF F b u0 + ((E (n - 1 - i) : ℝ) / P.S + η) * BvarF F b u1 :=
            add_le_add s0 s1
        _ ≤ ((E i : ℝ) / P.S + η) * (lam' ^ b * (h (i / 2) : ℝ) / hLo) +
            ((E (n - 1 - i) : ℝ) / P.S + η) * (lam' ^ b * (h ((n + i) / 2) : ℝ) / hLo) := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left ih0 (by positivity)
            · exact mul_le_mul_of_nonneg_left ih1 (by positivity)
        _ = lam' ^ b / hLo * (((E i : ℝ) * h (i / 2) + (E (n - 1 - i) : ℝ) * h ((n + i) / 2)) / P.S +
              η * ((h (i / 2) : ℝ) + h ((n + i) / 2))) := by
            field_simp; ring
        _ ≤ lam' ^ b / hLo * (lam * h i + 2 * η * ((hHi : ℝ) / hLo) * h i) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            linarith
        _ = lam' ^ (b + 1) * (h i : ℝ) / hLo := by simp only [lam']; ring
  -- arbitrary base points: split by intervals
  set G : ℕ → ℝ → ℝ := fun k x => ∏ j ∈ range b, F ((k + x) / 2 ^ (j + 1))
  have hG0 : ∀ k x, 0 ≤ G k x := fun k x => prod_nonneg fun j _ => hF0 _
  have hidx : ∀ k, ⌊u k * n⌋₊ < n ∧ (⌊u k * n⌋₊ : ℝ) / n ≤ u k ∧ u k < ((⌊u k * n⌋₊ : ℝ) + 1) / n :=
    fun k => floor_idx n hn1 (u k) (hu0 k) (hu1 k)
  have hsplit : BvarF F b u = ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k) := by
    unfold BvarF
    rw [sum_comm' (t' := range (2 ^ b)) (s' := fun k => {⌊u k * n⌋₊})]
    · apply sum_congr rfl; intro k _; simp [G]
    · intro i k; simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hi, hk, he⟩; exact ⟨he.symm, hk⟩
      · rintro ⟨he, hk⟩; exact ⟨he ▸ (hidx k).1, hk, he.symm⟩
  rw [hsplit]
  have hblock : ∀ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k) ≤
      lam' ^ b * (hHi : ℝ) / hLo := by
    intro i hi
    have hi' := mem_range.1 hi
    set v : ℕ → ℝ := fun k => if ⌊u k * n⌋₊ = i then u k else (i : ℝ) / n
    have hv : ∀ k, (i : ℝ) / n ≤ v k ∧ v k < ((i : ℝ) + 1) / n := by
      intro k; simp only [v]
      split_ifs with he
      · obtain ⟨-, a, b'⟩ := hidx k; rw [he] at a b'; exact ⟨a, b'⟩
      · exact ⟨le_rfl, by apply div_lt_div_of_pos_right (by linarith) hn'⟩
    have hm := main b i hi' v hv
    calc ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k)
        = ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (v k) := by
          apply sum_congr rfl; intro k hk; simp only [mem_filter] at hk; simp [v, hk.2]
      _ ≤ ∑ k ∈ range (2 ^ b), G k (v k) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            (fun k _ _ => hG0 k _)
      _ = BvarF F b v := rfl
      _ ≤ lam' ^ b * (h i : ℝ) / hLo := hm
      _ ≤ lam' ^ b * (hHi : ℝ) / hLo := by
          apply div_le_div_of_nonneg_right _ hLo'.le
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (hHiLo i hi').2
  calc ∑ i ∈ range n, ∑ k ∈ (range (2 ^ b)).filter (fun k => ⌊u k * n⌋₊ = i), G k (u k)
      ≤ ∑ i ∈ range n, lam' ^ b * (hHi : ℝ) / hLo := sum_le_sum hblock
    _ = (n : ℝ) * ((hHi : ℝ) / hLo) * lam' ^ b := by rw [sum_const, card_range, nsmul_eq_mul]; ring

end E5

namespace E5

open Real Finset

lemma rpow_sub_rpow_le (a b p : ℝ) (hb : 0 ≤ b) (hab : b ≤ a) (ha : a ≤ 1) (hp : 1 ≤ p) :
    a ^ p - b ^ p ≤ p * (a - b) := by
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · subst hb0
    rw [Real.zero_rpow (by linarith), sub_zero, sub_zero]
    rcases eq_or_lt_of_le hab with ha0 | ha0
    · rw [← ha0, Real.zero_rpow (by linarith)]; linarith
    · have h1 : a ^ p ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha0 ha hp
      rw [Real.rpow_one] at h1
      nlinarith
  · have ha0 : 0 < a := lt_of_lt_of_le hb0 hab
    have hs : -1 ≤ b / a - 1 := by have : 0 ≤ b / a := by positivity
                                   linarith
    have hB := one_add_mul_self_le_rpow_one_add hs hp
    rw [show 1 + (b / a - 1) = b / a by ring, Real.div_rpow hb ha0.le] at hB
    have hap : 0 < a ^ p := Real.rpow_pos_of_pos ha0 p
    rw [le_div_iff₀ hap] at hB
    -- `b^p ≥ a^p + p a^{p-1} (b − a)` and `a^{p-1} ≤ 1`
    have h1 : a ^ p ≤ a := by
      have := Real.rpow_le_rpow_of_exponent_ge ha0 ha hp; rwa [Real.rpow_one] at this
    have h2 : (1 + p * (b / a - 1)) * a ^ p = a ^ p - p * (a - b) * (a ^ p / a) := by
      field_simp; ring
    have h3 : a ^ p / a ≤ 1 := by rw [div_le_one ha0]; exact h1
    have h4 : 0 ≤ a ^ p / a := by positivity
    have h5 : p * (a - b) * (a ^ p / a) ≤ p * (a - b) := by
      have : 0 ≤ p * (a - b) := by nlinarith
      nlinarith
    linarith

lemma norm_ee_sub_one_le (ψ : ℝ) : ‖ee ψ - 1‖ ≤ 2 * π * |ψ| := by
  have := norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * ψ)
  unfold ee
  rw [show 2 * (π : ℂ) * Complex.I * ψ = Complex.I * ((2 * π * ψ : ℝ) : ℂ) by push_cast; ring]
  refine this.trans ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_of_pos Real.pi_pos]

lemma norm_g_shift (q ψ t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : ‖g q (t + ψ)‖ ≤ ‖g q t‖ + 2 * π * |ψ| := by
  have e : g q (t + ψ) = g q t + (q : ℂ) * ee t * (ee ψ - 1) := by
    rw [g_eq_ee, g_eq_ee, ee_add]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_ee, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0, mul_one]
  have := norm_ee_sub_one_le ψ
  have : q * ‖ee ψ - 1‖ ≤ 1 * (2 * π * |ψ|) := mul_le_mul hq1 this (norm_nonneg _) (by norm_num)
  linarith

/-- **The twist perturbs `|g|^p` by at most `2π p |ψ|`.** -/
lemma twist_le (q q₁ ψ p t : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hq₁0 : 0 ≤ q₁) (hq₁1 : q₁ ≤ 1)
    (hc : q₁ * (1 - q₁) ≤ q * (1 - q)) (hp : 1 ≤ p) :
    ‖g q (t + ψ)‖ ^ p ≤ ‖g q₁ t‖ ^ p + 2 * π * p * |ψ| := by
  have h1 : ‖g q (t + ψ)‖ ≤ ‖g q₁ (t + ψ)‖ := norm_g_le q q₁ _ hc
  have h2 := norm_g_shift q₁ ψ t hq₁0 hq₁1
  have ha1 : ‖g q (t + ψ)‖ ≤ 1 := norm_g_le_one hq0 hq1 _
  have hb1 : ‖g q₁ t‖ ≤ 1 := norm_g_le_one hq₁0 hq₁1 _
  have hp0 : 0 ≤ p := by linarith
  rcases le_total ‖g q (t + ψ)‖ ‖g q₁ t‖ with hle | hle
  · have := Real.rpow_le_rpow (norm_nonneg _) hle hp0
    have : 0 ≤ 2 * π * p * |ψ| := by positivity
    linarith
  · have := rpow_sub_rpow_le _ _ p (norm_nonneg _) hle ha1 hp
    have : p * (‖g q (t + ψ)‖ - ‖g q₁ t‖) ≤ p * (2 * π * |ψ|) :=
      mul_le_mul_of_nonneg_left (by linarith) hp0
    nlinarith

end E5
