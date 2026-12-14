import E5.Step1

/-! # Step 1: the major and minor arc estimates and the sup bound -/

namespace E5

open Real Finset ArithmeticFunction

lemma cst_le (q0 : ℕ) (hq0 : 1 ≤ q0) : ‖((moebius q0 : ℤ) : ℂ) / (Nat.totient q0 : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hφ : (1 : ℝ) ≤ Nat.totient q0 := by exact_mod_cast Nat.totient_pos.2 (by omega)
  rw [div_le_one (by linarith)]; linarith [moebius_abs_le q0]

/-- the GRH error term on a major arc -/
lemma major_error {L A c : ℕ} (S : Setup L A c) (CG : ℝ) (q0 : ℕ) (hq01 : 1 ≤ q0)
    (hqA : (q0 : ℝ) ≤ 2 ^ A) (β : ℝ) (hβ : |β| ≤ 1 / ((q0 : ℝ) * 2 ^ c)) :
    CG * √(q0 : ℝ) * √((2 ^ L - 1 : ℕ) : ℝ) * √(1 + |β| * ((2 ^ L - 1 : ℕ) : ℝ)) *
      Real.log (q0 * ((2 ^ L - 1 : ℕ) : ℝ)) ^ 2 ≤ 8 * |CG| * E45 L * L ^ 4 := by
  obtain ⟨hx2, hxr, hx1⟩ := x_facts L S.hL
  set x : ℝ := ((2 ^ L - 1 : ℕ) : ℝ)
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast S.hL
  have hAr1 : 5 * (A : ℝ) ≤ 2 * L := by exact_mod_cast S.hA1
  have hq0r : (1 : ℝ) ≤ q0 := by exact_mod_cast hq01
  have hE := E45_pos L
  have hroot : √(q0 : ℝ) * √x * √(1 + |β| * x) ≤ 2 * E45 L := by
    have hin : (q0 : ℝ) * (1 + |β| * x) ≤ 2 ^ (A + 1) := by
      have : (q0 : ℝ) * (|β| * x) ≤ 2 ^ A := by
        calc (q0 : ℝ) * (|β| * x) ≤ q0 * (1 / ((q0 : ℝ) * 2 ^ c) * 2 ^ L) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul hβ hxr (by positivity) (by positivity)
          _ = 2 ^ L / 2 ^ c := by field_simp
          _ = 2 ^ A := by rw [← S.hLc, pow_add]; field_simp
      rw [pow_succ]; nlinarith
    calc √(q0 : ℝ) * √x * √(1 + |β| * x) = √((q0 : ℝ) * (1 + |β| * x)) * √x := by
          rw [Real.sqrt_mul (by positivity)]; ring
      _ ≤ √((2 : ℝ) ^ (A + 1)) * √((2 : ℝ) ^ L) := by
          apply mul_le_mul (Real.sqrt_le_sqrt hin) (Real.sqrt_le_sqrt hxr) (by positivity) (by positivity)
      _ = (2 : ℝ) ^ (((A + 1 : ℕ) : ℝ) / 2 + (L : ℝ) / 2) := by
          rw [sqrt_two_pow, sqrt_two_pow, ← Real.rpow_add (by norm_num)]
      _ ≤ 2 * E45 L := pw_le L _ (by push_cast; linarith)
  have hlog : Real.log (q0 * x) ^ 2 ≤ 4 * L ^ 2 := by
    have h0 : 0 ≤ Real.log (q0 * x) := Real.log_nonneg (by nlinarith)
    have h1 : Real.log (q0 * x) ≤ 2 * L := by
      have hA : (2 : ℝ) ^ A ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by have := S.hLc; omega)
      have := log_le_L (2 * L) (q0 * x) (by positivity) (by
        rw [show 2 * L = L + L by ring, pow_add]
        exact mul_le_mul (hqA.trans hA) hxr (by positivity) (by positivity))
      push_cast at this; linarith
    nlinarith
  have hL2 : (L : ℝ) ^ 2 ≤ (L : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc CG * √(q0 : ℝ) * √x * √(1 + |β| * x) * Real.log (q0 * x) ^ 2
      ≤ |CG| * (√(q0 : ℝ) * √x * √(1 + |β| * x)) * Real.log (q0 * x) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [show CG * √(q0 : ℝ) * √x * √(1 + |β| * x) = CG * (√(q0 : ℝ) * √x * √(1 + |β| * x)) by ring]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
    _ ≤ |CG| * (2 * E45 L) * (4 * L ^ 2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hroot (abs_nonneg _)) hlog (sq_nonneg _) (by positivity)
    _ = 8 * |CG| * E45 L * L ^ 2 := by ring
    _ ≤ 8 * |CG| * E45 L * L ^ 4 := mul_le_mul_of_nonneg_left hL2 (by positivity)

/-- the Vaughan error term on a minor arc -/
lemma minor_error {L A c : ℕ} (S : Setup L A c) (CV : ℝ) (q0 : ℕ) (hqA : (2 : ℝ) ^ A < q0)
    (hqc : (q0 : ℝ) ≤ 2 ^ c) :
    CV * (((2 ^ L - 1 : ℕ) : ℝ) / √q0 + ((2 ^ L - 1 : ℕ) : ℝ) ^ ((4 : ℝ) / 5) + √(((2 ^ L - 1 : ℕ) : ℝ) * q0)) *
      Real.log ((2 ^ L - 1 : ℕ) : ℝ) ^ 4 ≤ 5 * |CV| * E45 L * L ^ 4 := by
  obtain ⟨hx2, hxr, hx1⟩ := x_facts L S.hL
  set x : ℝ := ((2 ^ L - 1 : ℕ) : ℝ)
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast S.hL
  have hAr1 : 5 * (A : ℝ) ≤ 2 * L := by exact_mod_cast S.hA1
  have hAr2 : 2 * (L : ℝ) ≤ 5 * A + 4 := by exact_mod_cast S.hA2
  have hcr : (c : ℝ) = L - A := by
    have : (A : ℝ) + c = L := by exact_mod_cast S.hLc
    linarith
  have hE := E45_pos L
  have hq0pos : (0 : ℝ) < q0 := lt_of_le_of_lt (by positivity) hqA
  have t1 : x / √q0 ≤ 2 * E45 L := by
    calc x / √q0 ≤ 2 ^ L / √((2 : ℝ) ^ A) := by
          apply div_le_div₀ (by positivity) hxr (by positivity) (Real.sqrt_le_sqrt hqA.le)
      _ = (2 : ℝ) ^ ((L : ℝ) - (A : ℝ) / 2) := by
          rw [sqrt_two_pow, npow_rpow L, ← Real.rpow_sub (by norm_num)]
      _ ≤ 2 * E45 L := pw_le L _ (by linarith)
  have t2 : x ^ ((4 : ℝ) / 5) ≤ E45 L := by
    calc x ^ ((4 : ℝ) / 5) ≤ ((2 : ℝ) ^ L) ^ ((4 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) hxr (by norm_num)
      _ = E45 L := by rw [npow_rpow L, ← Real.rpow_mul (by norm_num), E45]; ring_nf
  have t3 : √(x * q0) ≤ 2 * E45 L := by
    calc √(x * q0) ≤ √((2 : ℝ) ^ L * 2 ^ c) :=
          Real.sqrt_le_sqrt (mul_le_mul hxr hqc (by positivity) (by positivity))
      _ = (2 : ℝ) ^ (((L + c : ℕ) : ℝ) / 2) := by rw [← pow_add, sqrt_two_pow]
      _ ≤ 2 * E45 L := pw_le L _ (by push_cast; rw [hcr]; linarith)
  have hterms : x / √q0 + x ^ ((4 : ℝ) / 5) + √(x * q0) ≤ 5 * E45 L := by linarith
  have hlx0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hl4 : Real.log x ^ 4 ≤ (L : ℝ) ^ 4 := pow_le_pow_left₀ hlx0 (log_le_L L x (by linarith) hxr) 4
  have hpos : 0 ≤ x / √q0 + x ^ ((4 : ℝ) / 5) + √(x * q0) := by positivity
  calc CV * (x / √q0 + x ^ ((4 : ℝ) / 5) + √(x * q0)) * Real.log x ^ 4
      ≤ |CV| * (x / √q0 + x ^ ((4 : ℝ) / 5) + √(x * q0)) * Real.log x ^ 4 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hpos
    _ ≤ |CV| * (5 * E45 L) * L ^ 4 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hterms (abs_nonneg _)) hl4 (by positivity) (by positivity)
    _ = 5 * |CV| * E45 L * L ^ 4 := by ring

/-- **Step 1.** Under Lemma 6.13 and Vaughan's bound, `|S(θ) − S_Q(θ)| ≤ K N^{4/5} L^4` for all `θ`,
`L ≥ 10`, with `Q = 2^{⌊2L/5⌋}`. -/
theorem step1 (hG : LemmaG) (hV : VaughanMinor) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℕ, 10 ≤ L → ∀ θ : ℝ,
      ‖SL L θ - SQ L (2 ^ (2 * L / 5)) θ‖ ≤ K * E45 L * (L : ℝ) ^ 4 := by
  obtain ⟨CG, hCG⟩ := hG
  obtain ⟨CV, hCV⟩ := hV
  refine ⟨8 * |CG| + 1 + 3 * √2 + 14 + 5 * |CV| + 34, by positivity, ?_⟩
  intro L hL θ
  have S := setup_of L hL
  set A := 2 * L / 5
  set c := L - 2 * L / 5
  obtain ⟨hx2, hxr, hx1⟩ := x_facts L hL
  have hE := E45_pos L
  have hEL : (1 : ℝ) ≤ E45 L * L ^ 4 := by
    have := E45_ge_one L
    have : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ L by omega))
    nlinarith
  have hcA : A + 1 ≤ c := by omega
  obtain ⟨q0, hq01, hq0Q', a, ha, hβ⟩ := dirichlet_coprime θ (2 ^ c) (by positivity)
  have hQQ' : 2 * 2 ^ A ≤ 2 ^ c := by
    rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) hcA
  have hβ' : |θ - a / q0| ≤ 1 / ((q0 : ℝ) * 2 ^ c) := by push_cast at hβ; exact hβ
  have hSQ := SQ_approx L A (2 ^ c) hQQ' θ q0 a hq01 ha (by push_cast; exact hβ')
  have hq0c : (q0 : ℝ) ≤ 2 ^ c := by exact_mod_cast hq0Q'
  have hpos1 : 0 ≤ (5 * |CV| + 34) * E45 L * L ^ 4 := by positivity
  have hpos2 : 0 ≤ (8 * |CG| + 1 + 3 * √2 + 14) * E45 L * L ^ 4 := by positivity
  by_cases hmaj : q0 ≤ 2 ^ A
  · rw [if_pos hmaj] at hSQ
    set β := θ - a / q0
    have hθ : θ = a / q0 + β := by simp only [β]; ring
    have hq0x : q0 ≤ 2 ^ L - 1 := by
      have : 2 ^ A < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) (by omega)
      omega
    have hG' := hCG (2 ^ L - 1) hx2 q0 hq01 hq0x a ha β
    set cst : ℂ := ((moebius q0 : ℤ) : ℂ) / (Nat.totient q0 : ℂ)
    have hdecomp : SL L θ - SQ L (2 ^ A) θ =
        (∑ n ∈ Icc 1 (2 ^ L - 1), ((vonMangoldt n : ℝ) : ℂ) * ee (n * (a / q0 + β)) -
          cst * ∑ n ∈ (Icc 1 (2 ^ L - 1) : Finset ℕ), ee (n * β)) - cst - (SQ L (2 ^ A) θ - cst * VN (2 ^ L) β) := by
      rw [SL_eq, VN_eq, ← hθ]; ring
    rw [hdecomp]
    have hqA : (q0 : ℝ) ≤ 2 ^ A := by exact_mod_cast hmaj
    have hme := major_error S CG q0 hq01 hqA β hβ'
    have hmb := model_major_bound S q0 hqA
    calc _ ≤ ‖∑ n ∈ Icc 1 (2 ^ L - 1), ((vonMangoldt n : ℝ) : ℂ) * ee (n * (a / q0 + β)) -
            cst * ∑ n ∈ (Icc 1 (2 ^ L - 1) : Finset ℕ), ee (n * β)‖ + ‖cst‖ + ‖SQ L (2 ^ A) θ - cst * VN (2 ^ L) β‖ := by
          refine (norm_sub_le _ _).trans ?_
          exact add_le_add (norm_sub_le _ _) le_rfl
      _ ≤ 8 * |CG| * E45 L * L ^ 4 + 1 + (3 * √2 + 14) * E45 L * L ^ 4 :=
          add_le_add (add_le_add (hG'.trans hme) (cst_le q0 hq01)) (hSQ.trans hmb)
      _ ≤ _ := by nlinarith
  · rw [if_neg hmaj, sub_zero] at hSQ
    push Not at hmaj
    have hqA : (2 : ℝ) ^ A < q0 := by exact_mod_cast hmaj
    have hβ2 : |θ - a / q0| ≤ 1 / (q0 : ℝ) ^ 2 := by
      refine hβ'.trans (one_div_le_one_div_of_le (by positivity) ?_)
      rw [sq]; exact mul_le_mul_of_nonneg_left hq0c (by positivity)
    have hV' := hCV (2 ^ L - 1) hx2 q0 hq01 a ha θ hβ2
    have hmi := minor_error S CV q0 hqA hq0c
    have hmb := model_minor_bound S q0 hq0c
    calc ‖SL L θ - SQ L (2 ^ A) θ‖ ≤ ‖SL L θ‖ + ‖SQ L (2 ^ A) θ‖ := norm_sub_le _ _
      _ ≤ 5 * |CV| * E45 L * L ^ 4 + 34 * E45 L * L ^ 4 := by
          rw [SL_eq]; exact add_le_add (hV'.trans hmi) (hSQ.trans hmb)
      _ ≤ _ := by nlinarith

end E5
