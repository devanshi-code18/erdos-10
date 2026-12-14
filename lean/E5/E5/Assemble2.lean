import E5.Assemble

/-!
# Assembly II: the weighted prime number theorem with explicit decay, and `TiltPNT` on the A′ window

`weighted_pnt`: under `LemmaG` and `VaughanMinor`, there are `C` and `γ < 1` such that for all `L ≥ 16`
and `q ∈ [0.46674, 0.53326]`, `|Σ_{n<N} Λ(n) w_q(n) − 2qN| ≤ C·N·(L+1)^4·γ^{⌊√L⌋}`.
`thm_Aprime`: hence `TiltPNT 0.46674 0.53326` (Theorem 6.14, version A′, real tilts, with the paper's
endpoint slack).
-/

namespace E5

open Real Finset ArithmeticFunction

/-- polynomial times geometric decay is bounded -/
lemma poly_geom_bdd (γ : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (k : ℕ) :
    ∃ C : ℝ, ∀ s : ℕ, ((s : ℝ) + 1) ^ k * γ ^ s ≤ C := by
  set b := -Real.log γ
  have hb : 0 < b := by simp only [b]; linarith [Real.log_neg h0 h1]
  refine ⟨(k.factorial : ℝ) / b ^ k / γ, fun s => ?_⟩
  set x : ℝ := (s : ℝ) + 1
  have hx : 0 ≤ x := by positivity
  have he := Real.pow_div_factorial_le_exp (b * x) (mul_nonneg hb.le hx) k
  have hγx : γ ^ s = Real.exp (-b * x) / γ := by
    have : Real.exp (-b * x) = γ ^ s * γ := by
      simp only [b, x]
      rw [show -(-Real.log γ) * ((s : ℝ) + 1) = s * Real.log γ + Real.log γ by ring, Real.exp_add,
        Real.exp_nat_mul, Real.exp_log h0]
    rw [this]; field_simp
  rw [hγx]
  have hk : x ^ k * Real.exp (-b * x) ≤ k.factorial / b ^ k := by
    have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
    rw [mul_pow, div_le_iff₀ hf] at he
    have hE : 0 < Real.exp (b * x) := Real.exp_pos _
    rw [show -b * x = -(b * x) by ring, Real.exp_neg, le_div_iff₀ (by positivity)]
    calc x ^ k * (Real.exp (b * x))⁻¹ * b ^ k = (b ^ k * x ^ k) / Real.exp (b * x) := by
          field_simp
      _ ≤ k.factorial := by rw [div_le_iff₀ hE]; linarith
  calc x ^ k * (Real.exp (-b * x) / γ) = (x ^ k * Real.exp (-b * x)) / γ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right hk h0.le

/-- the A′ endpoint and the certificate constants -/
noncomputable def q₁ : ℝ := 53326 / 100000
noncomputable def lamSl : ℝ := (PSl.lamN : ℝ) / PSl.lamD
noncomputable def rho4max : ℝ := √(1 - 2 * q₁ * (1 - q₁))

lemma lamSl_val : lamSl = 114868391 / 100000000 := by simp [lamSl, PSl]

lemma q₁_PSl : (PSl.qn : ℝ) / PSl.qd = q₁ := by simp [PSl, q₁]

lemma rho4_le_max {q : ℝ} (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁) : rho4 q ≤ rho4max := by
  unfold rho4 rho4max
  apply Real.sqrt_le_sqrt
  simp only [q₁] at *
  nlinarith

lemma rho4max_pos : 0 < rho4max := by
  unfold rho4max; apply Real.sqrt_pos.2; simp only [q₁]; norm_num

lemma rho4max_sq : rho4max ^ 2 = 1 - 2 * q₁ * (1 - q₁) := by
  unfold rho4max; rw [Real.sq_sqrt]; simp only [q₁]; norm_num

/-- the pointwise piece -/
lemma decay_point {q : ℝ} (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁) (L : ℕ) (hL : 16 ≤ L) :
    (2 : ℝ) ^ (Nat.sqrt L / 2) * rho4 q ^ ((L - 1) / (Nat.sqrt L / 2)) ≤
      (√2 * rho4max ^ 2) ^ Nat.sqrt L / rho4max ^ 2 := by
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
  have hrm := rho4_le_max hlo hhi
  have hm0 := rho4max_pos
  have hrm1 : rho4max ≤ 1 := by
    unfold rho4max; rw [Real.sqrt_le_one]; simp only [q₁]; norm_num
  have h1 : rho4 q ^ ((L - 1) / t) ≤ rho4max ^ (2 * s - 2) := by
    calc rho4 q ^ ((L - 1) / t) ≤ rho4max ^ ((L - 1) / t) := pow_le_pow_left₀ hr0 hrm _
      _ ≤ rho4max ^ (2 * s - 2) := pow_le_pow_of_le_one hm0.le hrm1 hdiv
  have h2 : (2 : ℝ) ^ t ≤ (√2) ^ s := by
    calc (2 : ℝ) ^ t = (√2) ^ (2 * t) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
      _ ≤ (√2) ^ s := pow_le_pow_right₀ (by rw [Real.le_sqrt] <;> norm_num) (Nat.mul_div_le s 2)
  have h3 : rho4max ^ (2 * s - 2) = (rho4max ^ 2) ^ s / rho4max ^ 2 := by
    rw [eq_div_iff (by positivity), ← pow_add, ← pow_mul, show 2 * s - 2 + 2 = 2 * s by omega]
  calc (2 : ℝ) ^ t * rho4 q ^ ((L - 1) / t) ≤ (√2) ^ s * rho4max ^ (2 * s - 2) :=
        mul_le_mul h2 h1 (by positivity) (by positivity)
    _ = (√2 * rho4max ^ 2) ^ s / rho4max ^ 2 := by rw [h3, mul_pow]; ring

/-- geometric tail -/
lemma geom_Ico_le (r : ℝ) (h0 : 0 ≤ r) (h1 : r < 1) (a b : ℕ) :
    ∑ t ∈ Ico a b, r ^ t ≤ r ^ a / (1 - r) := by
  rcases le_or_gt a b with hab | hab
  · rw [sum_Ico_eq_sum_range]
    simp_rw [pow_add]
    rw [← mul_sum, div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg h0 _)
    rw [geom_sum_eq h1.ne]
    rw [show (r ^ (b - a) - 1) / (r - 1) = (1 - r ^ (b - a)) / (1 - r) by
      have : r - 1 ≠ 0 := by linarith
      have : 1 - r ≠ 0 := by linarith
      field_simp; ring]
    apply div_le_div_of_nonneg_right _ (by linarith)
    linarith [pow_nonneg h0 (b - a)]
  · rw [Ico_eq_empty_of_le hab.le, sum_empty]; apply div_nonneg (pow_nonneg h0 _) (by linarith)

end E5

namespace E5

open Real Finset ArithmeticFunction

/-- the weighted sum against `2qN`, before decay bookkeeping -/
theorem weighted_raw (K : ℝ) (hK : ∀ L : ℕ, 10 ≤ L → ∀ θ : ℝ,
      ‖SL L θ - SQ L (2 ^ (2 * L / 5)) θ‖ ≤ K * E45 L * (L : ℝ) ^ 4)
    (κ : ℝ) (hκ : ∀ q : ℝ, 1 - q₁ ≤ q → q ≤ q₁ → ∀ b : ℕ, Bsum q 1 b 0 ≤ κ * lamSl ^ b)
    (L : ℕ) (hL : 16 ≤ L) (q : ℝ) (hlo : 1 - q₁ ≤ q) (hhi : q ≤ q₁) :
    |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| ≤
      κ * lamSl ^ L * (K * E45 L * L ^ 4) +
      2 ^ L * (2 ^ (Nat.sqrt L / 2) * rho4 q ^ ((L - 1) / (Nat.sqrt L / 2)) +
        ∑ t ∈ Ico (Nat.sqrt L / 2) (2 * L / 5 + 1), √2 * (√2)⁻¹ ^ t *
          ((2 ^ PSl.m : ℕ) * ((hMax HSl : ℝ) / hMin HSl) * lamSl ^ (2 * t + 2))) := by
  have hq0 : 0 ≤ q := by simp only [q₁] at hlo; linarith
  have hq1 : q ≤ 1 := by simp only [q₁] at hhi; linarith
  set A := 2 * L / 5
  set t₁ := Nat.sqrt L / 2
  have hs4 : 4 ≤ Nat.sqrt L := by
    have : 4 ≤ Nat.sqrt 16 := by norm_num [Nat.sqrt]
    exact this.trans (Nat.sqrt_le_sqrt hL)
  have ht₁ : 1 ≤ t₁ := by omega
  have hA2 : 2 ≤ 2 ^ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by norm_num) (by omega)
  -- Step 2 + Step 0 + Step 1
  have h2 := step2 q L (2 ^ A) _ (hK L (by omega))
  rw [step0] at h2
  have hB := hκ q hlo hhi L
  -- Step 3
  have hms := model_sum q L (2 ^ A)
  rw [model_main q L (2 ^ A) (by omega) hA2] at hms
  have htail := model_tail PSl (fun a => ESl[a]!) (fun i => HSl[i]!) (hMin HSl) (hMax HSl) certSl_ok
    ⟨rfl, rfl⟩ q (by rw [q₁_PSl]; exact hlo) (by rw [q₁_PSl]; exact hhi) hq0 hq1 L (2 ^ A) t₁ A ht₁ (Nat.pow_le_pow_right (by norm_num) (by omega))
    (by omega)
  set R := ∑ r ∈ Icc 3 (2 ^ A), ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
        ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r)
  have hreal : ((∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L : ℝ) : ℂ) =
      (∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * (wq q L n : ℂ) -
        ∑ n ∈ range (2 ^ L), LamQ (2 ^ A) n * (wq q L n : ℂ)) + (2 : ℂ) ^ L * R := by
    rw [hms]; push_cast; ring
  rw [show |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| =
      ‖((∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L : ℝ) : ℂ)‖ by
      rw [Complex.norm_real, Real.norm_eq_abs], hreal]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine h2.trans ?_
    apply mul_le_mul_of_nonneg_right hB
    exact (norm_nonneg _).trans (hK L (by omega) 0)
  · rw [norm_mul, norm_pow, Complex.norm_ofNat]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa [lamSl, q₁_PSl] using htail

end E5
