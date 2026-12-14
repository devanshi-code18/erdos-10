import E5.TailA3

/-!
# Theorem 6.14 (A‴): assembly of the weighted sum
-/

namespace E5

open Real Finset ArithmeticFunction

/-- the unaggregated Step 2 -/
theorem parseval_delta (q : ℝ) (L Q : ℕ) :
    ‖∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * (wq q L n : ℂ) -
      ∑ n ∈ range (2 ^ L), LamQ Q n * (wq q L n : ℂ)‖ ≤
      ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ *
        ‖SL L ((h : ℝ) / 2 ^ L) - SQ L Q ((h : ℝ) / 2 ^ L)‖ := by
  rw [← reindex_neg]
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [parseval_w q L (fun n => ((vonMangoldt n : ℝ) : ℂ) - LamQ Q n)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have e : ∑ m ∈ range (2 ^ L), (((vonMangoldt m : ℝ) : ℂ) - LamQ Q m) * ee (-(m * (h / 2 ^ L))) =
      SL L (-(h / 2 ^ L)) - SQ L Q (-(h / 2 ^ L)) := by
    unfold SL SQ; rw [← sum_sub_distrib]; apply sum_congr rfl; intro m _; rw [sub_mul]; ring_nf
  rw [e]

/-- the A‴ endpoint and certificate constants -/
noncomputable def Q3 : ℝ := 5841 / 10000
noncomputable def lam32 : ℝ := (PF.lamN : ℝ) / PF.lamD
noncomputable def lam1 : ℝ := (PG.lamN : ℝ) / PG.lamD

lemma lam32_val : lam32 = 109046127 / 100000000 := by simp [lam32, PF]
lemma lam1_val : lam1 = 125076884 / 100000000 := by simp [lam1, PG]
lemma Q3_PF : (PF.qn : ℝ) / PF.qd = Q3 := by simp [PF, Q3]
lemma Q3_PG : (PG.qn : ℝ) / PG.qd = Q3 := by simp [PG, Q3]
lemma PF_p : ((PF.pa : ℝ) / PF.pb) = 3 / 2 := by simp [PF]

/-- **The weighted sum for A‴, raw form.** -/
theorem weighted_raw3 (C : ℝ) (hC : TiltGBoundRestricted C) (κ32 κ1 : ℝ)
    (h32 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ b : ℕ, Bsum q (3 / 2) b 0 ≤ κ32 * lam32 ^ b)
    (h1 : ∀ q : ℝ, 1 - Q3 ≤ q → q ≤ Q3 → ∀ b : ℕ, Bsum q 1 b 0 ≤ κ1 * lam1 ^ b)
    (c : ℝ) (hc : 0 < c) (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - (1 / 100 : ℝ)) ≤ Nat.totient n)
    (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρ ^ t)
    (G : Grid) (Am : ℕ) (hAm1 : 1 ≤ Am) (hAm : 2 * 2 ^ Am ≤ G.QD) (hAmL : 2 * Am + 2 ≤ G.L) (hL : 16 ≤ G.L)
    (q : ℝ) (hlo : 1 - Q3 ≤ q) (hhi : q ≤ Q3) :
    ∃ TA TC : ℝ, 0 ≤ TA ∧ 0 ≤ TC ∧
      TA ^ 3 ≤ (κ32 * lam32 ^ G.L) ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)))) ∧
      TC ^ 3 ≤ (κ32 * lam32 ^ G.L) ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L)) ∧
      |∑ n ∈ range (2 ^ G.L), (vonMangoldt n : ℝ) * wq q G.L n - 2 * q * 2 ^ G.L| ≤
        TA + G.KB Am * (κ1 * lam1 ^ G.L) + TC +
        2 ^ G.L * (2 ^ (Nat.sqrt G.L / 2) * rho4 q ^ ((G.L - 1) / (Nat.sqrt G.L / 2)) +
          ∑ t ∈ Ico (Nat.sqrt G.L / 2) (Am + 1), A * ρ ^ t *
            ((2 ^ PG.m : ℕ) * ((hMax HG : ℝ) / hMin HG) * lam1 ^ (2 * t + 2))) := by
  have hq0 : 0 ≤ q := by simp only [Q3] at hlo; linarith
  have hq1 : q ≤ 1 := by simp only [Q3] at hhi; linarith
  set L := G.L
  refine ⟨∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ * ‖G.E h‖,
    ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ * G.Vt Am h,
    sum_nonneg fun _ _ => by positivity, sum_nonneg fun h _ => mul_nonneg (norm_nonneg _) (G.Vt_nonneg Am h),
    ?_, ?_, ?_⟩
  · refine (G.termA_cube C hC q).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hb := h32 q hlo hhi L
    have hb0 : 0 ≤ Bsum q (3 / 2) L 0 := Bsum_nonneg q (3 / 2) L 0
    exact pow_le_pow_left₀ hb0 hb 2
  · refine (G.termC_cube Am c hc hφ q).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    have hb := h32 q hlo hhi L
    have hb0 : 0 ≤ Bsum q (3 / 2) L 0 := Bsum_nonneg q (3 / 2) L 0
    exact pow_le_pow_left₀ hb0 hb 2
  · set t₁ := Nat.sqrt L / 2
    have hs4 : 4 ≤ Nat.sqrt L := by
      have : 4 ≤ Nat.sqrt 16 := by norm_num [Nat.sqrt]
      exact this.trans (Nat.sqrt_le_sqrt hL)
    have ht₁ : 1 ≤ t₁ := by omega
    have hA2 : 2 ≤ 2 ^ Am := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Am := Nat.pow_le_pow_right (by norm_num) hAm1
    -- Step 2 + the three terms
    have hP := parseval_delta q L (2 ^ Am)
    have hD := G.delta_sum Am hAm q
    have hB1 : ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ ≤ κ1 * lam1 ^ L := by
      rw [step0]; exact h1 q hlo hhi L
    have hKB : 0 ≤ G.KB Am := by unfold Grid.KB; positivity
    -- Step 3
    have hms := model_sum q L (2 ^ Am)
    rw [model_main q L (2 ^ Am) (by omega) hA2] at hms
    have htail := model_tail_gen A ρ hA hρ hinv PG (fun a => EG[a]!) (fun i => HG[i]!) (hMin HG) (hMax HG)
      certG_ok ⟨rfl, rfl⟩ q (by rw [Q3_PG]; exact hlo) (by rw [Q3_PG]; exact hhi) hq0 hq1 L (2 ^ Am) t₁ Am ht₁
      (Nat.pow_le_pow_right (by norm_num) (by omega)) hAmL
    set R := ∑ r ∈ Icc 3 (2 ^ Am), ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), what q L (b / r)
    have hreal : ((∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L : ℝ) : ℂ) =
        (∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * (wq q L n : ℂ) -
          ∑ n ∈ range (2 ^ L), LamQ (2 ^ Am) n * (wq q L n : ℂ)) + (2 : ℂ) ^ L * R := by
      rw [hms]; push_cast; ring
    rw [show |∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L| =
        ‖((∑ n ∈ range (2 ^ L), (vonMangoldt n : ℝ) * wq q L n - 2 * q * 2 ^ L : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_eq_abs], hreal]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine hP.trans (hD.trans ?_)
      have := mul_le_mul_of_nonneg_left hB1 hKB
      linarith
    · rw [norm_mul, norm_pow, Complex.norm_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [lam1, Q3_PG] using htail

end E5
