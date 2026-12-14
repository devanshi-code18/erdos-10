import E5.TailT

/-!
# Theorem 6.14 for complex tilts: the weighted sum, raw form
-/

namespace E5

open Real Finset ArithmeticFunction

namespace Grid

variable (G : Grid)

/-- the three terms, for any nonnegative grid weight -/
theorem delta_sum_gen (Am : ℕ) (hAm : 2 * 2 ^ Am ≤ G.QD) (wt : ℕ → ℝ) (hwt : ∀ h, 0 ≤ wt h) :
    ∑ h ∈ range (2 ^ G.L), wt h * ‖SL G.L ((h : ℝ) / 2 ^ G.L) - SQ G.L (2 ^ Am) ((h : ℝ) / 2 ^ G.L)‖ ≤
      ∑ h ∈ range (2 ^ G.L), wt h * ‖G.E h‖ + G.KB Am * ∑ h ∈ range (2 ^ G.L), wt h +
      ∑ h ∈ range (2 ^ G.L), wt h * G.Vt Am h := by
  rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum; intro h hh
  have := G.delta_pt Am hAm h (mem_range.1 hh)
  calc wt h * ‖SL G.L ((h : ℝ) / 2 ^ G.L) - SQ G.L (2 ^ Am) ((h : ℝ) / 2 ^ G.L)‖
      ≤ wt h * (‖G.E h‖ + G.KB Am + G.Vt Am h) := mul_le_mul_of_nonneg_left this (hwt h)
    _ = _ := by ring

theorem termA_cube_gen (C : ℝ) (hC : TiltGBoundRestricted C) (wt : ℕ → ℝ) (hwt : ∀ h, 0 ≤ wt h) :
    (∑ h ∈ range (2 ^ G.L), wt h * ‖G.E h‖) ^ 3 ≤
      (∑ h ∈ range (2 ^ G.L), wt h ^ (3 / 2 : ℝ)) ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)))) := by
  have hh := holder3 (range (2 ^ G.L)) wt (fun h => ‖G.E h‖) (fun h _ => hwt h) (fun _ _ => norm_nonneg _)
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  set S := √((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4)
  have hS : ∀ h ∈ range (2 ^ G.L), ‖G.E h‖ ≤ S := by
    intro h hh
    exact Real.le_sqrt_of_sq_le (G.supE2 C hC h (mem_range.1 hh))
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  calc ∑ h ∈ range (2 ^ G.L), ‖G.E h‖ ^ 3 ≤ ∑ h ∈ range (2 ^ G.L), S * ‖G.E h‖ ^ 2 := by
        apply sum_le_sum; intro h hh
        have := hS h hh
        calc ‖G.E h‖ ^ 3 = ‖G.E h‖ * ‖G.E h‖ ^ 2 := by ring
          _ ≤ S * ‖G.E h‖ ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
    _ = S * ∑ h ∈ range (2 ^ G.L), ‖G.E h‖ ^ 2 := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.sumE2 C hC) hS0

theorem termC_cube_gen (Am : ℕ) (c : ℝ) (hc : 0 < c)
    (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - (1 / 100 : ℝ)) ≤ Nat.totient n) (wt : ℕ → ℝ) (hwt : ∀ h, 0 ≤ wt h) :
    (∑ h ∈ range (2 ^ G.L), wt h * G.Vt Am h) ^ 3 ≤
      (∑ h ∈ range (2 ^ G.L), wt h ^ (3 / 2 : ℝ)) ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L)) := by
  have hh := holder3 (range (2 ^ G.L)) wt (fun h => G.Vt Am h) (fun h _ => hwt h) (fun h _ => G.Vt_nonneg Am h)
  exact hh.trans (mul_le_mul_of_nonneg_left (G.sum_Vt_cubes Am c hc hφ) (sq_nonneg _))

end Grid

/-- the unaggregated Step 2 for twisted weights -/
theorem parseval_deltaT (q ψ : ℝ) (L Q : ℕ) :
    ‖∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n -
      ∑ n ∈ range (2 ^ L), LamQ Q n * wqT q ψ L n‖ ≤
      ∑ h ∈ range (2 ^ L), ‖whatT q (-ψ) L (h / 2 ^ L)‖ *
        ‖SL L ((h : ℝ) / 2 ^ L) - SQ L Q ((h : ℝ) / 2 ^ L)‖ := by
  rw [← reindex_negT]
  rw [← sum_sub_distrib]
  simp_rw [← sub_mul]
  rw [parseval_wT q ψ L (fun n => ((vonMangoldt n : ℝ) : ℂ) - LamQ Q n)]
  refine (norm_sum_le _ _).trans (sum_le_sum fun h _ => ?_)
  rw [norm_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have e : ∑ m ∈ range (2 ^ L), (((vonMangoldt m : ℝ) : ℂ) - LamQ Q m) * ee (-(m * (h / 2 ^ L))) =
      SL L (-(h / 2 ^ L)) - SQ L Q (-(h / 2 ^ L)) := by
    unfold SL SQ; rw [← sum_sub_distrib]; apply sum_congr rfl; intro m _; rw [sub_mul]; ring_nf
  rw [e]

/-- **The weighted sum for complex tilts, raw form.** -/
theorem weighted_raw3T (C : ℝ) (hC : TiltGBoundRestricted C) (B32 B1 : ℝ)
    (c : ℝ) (hc : 0 < c) (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - (1 / 100 : ℝ)) ≤ Nat.totient n)
    (A ρ : ℝ) (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hinv : ∀ r t : ℕ, 2 ^ t < r → 1 / (Nat.totient r : ℝ) ≤ A * ρ ^ t)
    (G : Grid) (Am : ℕ) (hAm1 : 1 ≤ Am) (hAm : 2 * 2 ^ Am ≤ G.QD) (hAmL : 2 * Am + 2 ≤ G.L) (hL : 16 ≤ G.L)
    (q ψ : ℝ) (hlo : 1 - Q3 ≤ q) (hhi : q ≤ Q3) (hrho : rho4 q + 2 * π * |ψ| ≤ 1)
    (h32 : ∑ h ∈ range (2 ^ G.L), ‖whatT q (-ψ) G.L (h / 2 ^ G.L)‖ ^ (3 / 2 : ℝ) ≤ B32)
    (h1 : ∑ h ∈ range (2 ^ G.L), ‖whatT q (-ψ) G.L (h / 2 ^ G.L)‖ ≤ B1) :
    ∃ TA TC : ℝ, 0 ≤ TA ∧ 0 ≤ TC ∧
      TA ^ 3 ≤ B32 ^ 2 *
        (√((|C| + 2) ^ 2 * G.N * (8 * (G.QD + G.N / G.QD)) * (1 + 2 * G.L) ^ 4) *
          ((|C| + 2) ^ 2 * (1 + 2 * G.L) ^ 4 * (1 + 8 * π) * (G.N : ℝ) ^ 2 * (1704 * (G.L + 1)))) ∧
      TC ^ 3 ≤ B32 ^ 2 *
        ((4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L)) ∧
      ‖∑ n ∈ range (2 ^ G.L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ G.L n -
          (2 : ℂ) ^ G.L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (G.L - 1))‖ ≤
        TA + G.KB Am * B1 + TC +
        2 ^ G.L * (2 ^ (Nat.sqrt G.L / 2) * (rho4 q + 2 * π * |ψ|) ^ ((G.L - 1) / (Nat.sqrt G.L / 2)) +
          ∑ t ∈ Ico (Nat.sqrt G.L / 2) (Am + 1), A * ρ ^ t *
            ((2 ^ PG.m : ℕ) * ((hMax HG : ℝ) / hMin HG) *
              (lam1 + 2 * (2 * π * |ψ|) * ((hMax HG : ℝ) / hMin HG)) ^ (2 * t + 2))) := by
  have hq0 : 0 ≤ q := by simp only [Q3] at hlo; linarith
  have hq1 : q ≤ 1 := by simp only [Q3] at hhi; linarith
  set L := G.L
  set wt : ℕ → ℝ := fun h => ‖whatT q (-ψ) L (h / 2 ^ L)‖
  have hwt : ∀ h, 0 ≤ wt h := fun h => norm_nonneg _
  have hB32 : 0 ≤ ∑ h ∈ range (2 ^ L), wt h ^ (3 / 2 : ℝ) := sum_nonneg fun h _ => Real.rpow_nonneg (hwt h) _
  refine ⟨∑ h ∈ range (2 ^ L), wt h * ‖G.E h‖, ∑ h ∈ range (2 ^ L), wt h * G.Vt Am h,
    sum_nonneg fun h _ => mul_nonneg (hwt h) (norm_nonneg _),
    sum_nonneg fun h _ => mul_nonneg (hwt h) (G.Vt_nonneg Am h), ?_, ?_, ?_⟩
  · refine (G.termA_cube_gen C hC wt hwt).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ hB32 h32 2
  · refine (G.termC_cube_gen Am c hc hφ wt hwt).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact pow_le_pow_left₀ hB32 h32 2
  · set t₁ := Nat.sqrt L / 2
    have hs4 : 4 ≤ Nat.sqrt L := by
      have : 4 ≤ Nat.sqrt 16 := by norm_num [Nat.sqrt]
      exact this.trans (Nat.sqrt_le_sqrt hL)
    have ht₁ : 1 ≤ t₁ := by omega
    have hA2 : 2 ≤ 2 ^ Am := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ Am := Nat.pow_le_pow_right (by norm_num) hAm1
    have hP := parseval_deltaT q ψ L (2 ^ Am)
    have hD := G.delta_sum_gen Am hAm wt hwt
    have hKB : 0 ≤ G.KB Am := by unfold Grid.KB; positivity
    have hms := model_sumT q ψ L (2 ^ Am)
    rw [model_mainT q ψ L (2 ^ Am) (by omega) hA2] at hms
    have htail := model_tailT ψ A ρ hA hρ hinv PG (fun a => EG[a]!) (fun i => HG[i]!) (hMin HG) (hMax HG)
      certG_ok ⟨rfl, rfl⟩ (by rw [Q3_PG]; simp only [Q3]; norm_num) q (by rw [Q3_PG]; exact hlo)
      (by rw [Q3_PG]; exact hhi) hq0 hq1 hrho L (2 ^ Am) t₁ Am ht₁
      (Nat.pow_le_pow_right (by norm_num) (by omega)) hAmL
    set R := ∑ r ∈ Icc 3 (2 ^ Am), ((moebius r : ℤ) : ℂ) / (Nat.totient r : ℂ) *
          ∑ b ∈ (range r).filter (fun b => Nat.Coprime b r), whatT q ψ L (b / r)
    have hsplit : ∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n -
          (2 : ℂ) ^ L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1)) =
        (∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n -
          ∑ n ∈ range (2 ^ L), LamQ (2 ^ Am) n * wqT q ψ L n) + (2 : ℂ) ^ L * R := by
      rw [hms]; ring
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine hP.trans (hD.trans ?_)
      have := mul_le_mul_of_nonneg_left h1 hKB
      linarith
    · rw [norm_mul, norm_pow, Complex.norm_ofNat]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa [lam1] using htail

end E5
