import E3.StripleInterface

/-!
# Theorem S‴: auxiliary lemmas
-/

namespace E3

namespace S3

open Finset Real

/-- The middle avoidance `1_Mid = ∏_{q∈M}(1 - x_q)` as the full inclusion–exclusion weight. -/
noncomputable def midW (M : Finset ℕ) : SieveWeight := ⟨M.powerset, fun S => (-1 : ℝ) ^ S.card⟩

lemma midW_eval {K : ℕ} (M : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : (midW M).eval t x = avoidI M t x := by
  unfold SieveWeight.eval midW avoidI xS
  simp only
  have h := Finset.prod_add (fun q => -hitI q t x) (fun _ => (1 : ℝ)) M
  simp only [Finset.prod_const_one, mul_one] at h
  rw [show (∏ q ∈ M, (1 - hitI q t x)) = ∏ q ∈ M, (-hitI q t x + 1) by
    congr 1; ext q; ring, h]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  rw [Finset.prod_neg]

/-- Near-middle tails: each costs at most `N^K/q + (3 N^{1-ε₁})^K` (Bourgain–Chang, period-reduced). -/
lemma nearmid_cost (K N : ℕ) (r : ℕ → ℕ) (S : Finset ℕ) (εb η A₁ : ℝ) (hS : ∀ q ∈ S, q.Prime ∧ q ≠ 2)
    (hεb : 0 < εb) (hη : 0 < η) (hη1 : η < 1) (hA₁ : 1 ≤ A₁) (hN1 : (1 : ℝ) ≤ N) (hNA : A₁ ^ 4 ≤ N)
    (hbc : ∀ q : ℕ, q.Prime → q ≠ 2 → (q : ℝ) ^ (η / 2) < ord2 q →
      (((box K N).filter (hit q r)).card : ℝ)
        ≤ (N : ℝ) ^ K / q + ((N : ℝ) * (ord2 q : ℝ) ^ (-εb) + (N : ℝ) ^ (1 - εb) + (q : ℝ) ^ (η / 2)) ^ K)
    (hSq : ∀ q ∈ S, (q : ℝ) ≤ A₁ * N ∧ (N : ℝ) ^ η ≤ ord2 q) (hNA2 : A₁ < N) :
    ∑ q ∈ S, (((box K N).filter (hit q r)).card : ℝ)
      ≤ (N : ℝ) ^ K * ∑ q ∈ S, (1 : ℝ) / q
        + S.card * (3 * (N : ℝ) ^ (1 - min (η * εb) (1 / 4))) ^ K := by
  set ε₁ := min (η * εb) (1 / 4) with hε₁
  have hNpos : (0 : ℝ) < N := by linarith
  have hε₁le : ε₁ ≤ η * εb := min_le_left _ _
  have hε₁4 : ε₁ ≤ 1 / 4 := min_le_right _ _
  have hterm : ∀ q ∈ S, (((box K N).filter (hit q r)).card : ℝ)
      ≤ (N : ℝ) ^ K * (1 / q) + (3 * (N : ℝ) ^ (1 - ε₁)) ^ K := by
    intro q hq
    obtain ⟨hqA, hqo⟩ := hSq q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hS q hq).1.one_lt.le
    have hqpos : (0 : ℝ) < q := by linarith
    -- q^{η/2} ≤ (A₁ N)^{η/2} < N^η
    have hqη : (q : ℝ) ^ (η / 2) ≤ A₁ * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (q : ℝ) ^ (η / 2) ≤ (A₁ * N) ^ (η / 2) := Real.rpow_le_rpow hqpos.le hqA (by positivity)
      have h2 : (A₁ * N : ℝ) ^ (η / 2) ≤ (A₁ * N) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
      have h3 : (A₁ * N : ℝ) ^ (1 / 2 : ℝ) = A₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
        Real.mul_rpow (by linarith) hNpos.le
      have h4 : A₁ ^ (1 / 2 : ℝ) ≤ A₁ := by
        calc A₁ ^ (1 / 2 : ℝ) ≤ A₁ ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hA₁ (by norm_num)
          _ = A₁ := Real.rpow_one _
      calc (q : ℝ) ^ (η / 2) ≤ A₁ ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by linarith
        _ ≤ A₁ * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have hlt : (q : ℝ) ^ (η / 2) < ord2 q := by
      have h1 : (q : ℝ) ^ (η / 2) ≤ (A₁ * N : ℝ) ^ (η / 2) := Real.rpow_le_rpow hqpos.le hqA (by positivity)
      have h2 : (A₁ * N : ℝ) ^ (η / 2) < (N * N : ℝ) ^ (η / 2) :=
        Real.rpow_lt_rpow (by nlinarith) (by nlinarith) (by positivity)
      have h3 : (N * N : ℝ) ^ (η / 2) = (N : ℝ) ^ η := by
        rw [← sq, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num; ring_nf
      linarith
    have hb := hbc q (hS q hq).1 (hS q hq).2 hlt
    -- the error term
    have hA14 : A₁ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - ε₁) := by
      have h1 : A₁ ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hNA (show (0 : ℝ) ≤ 1 / 4 by norm_num)
        rwa [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
          Real.rpow_one] at this
      calc A₁ * (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (N : ℝ) ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hNpos]; norm_num
        _ ≤ (N : ℝ) ^ (1 - ε₁) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hord : (N : ℝ) * (ord2 q : ℝ) ^ (-εb) ≤ (N : ℝ) ^ (1 - ε₁) := by
      have hopos : (0 : ℝ) < ord2 q := lt_of_lt_of_le (by positivity) hqo
      have h1 : (ord2 q : ℝ) ^ (-εb) ≤ ((N : ℝ) ^ η) ^ (-εb) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hqo (by linarith)
      have h2 : ((N : ℝ) ^ η) ^ (-εb) = (N : ℝ) ^ (-(η * εb)) := by
        rw [← Real.rpow_mul hNpos.le]; ring_nf
      have h3 : (N : ℝ) * (N : ℝ) ^ (-(η * εb)) = (N : ℝ) ^ (1 - η * εb) := by
        rw [Real.rpow_sub hNpos, Real.rpow_one, Real.rpow_neg hNpos.le]; field_simp
      have h4 : (N : ℝ) ^ (1 - η * εb) ≤ (N : ℝ) ^ (1 - ε₁) := Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      calc (N : ℝ) * (ord2 q : ℝ) ^ (-εb) ≤ (N : ℝ) * (N : ℝ) ^ (-(η * εb)) := by
            rw [← h2]; exact mul_le_mul_of_nonneg_left h1 hNpos.le
        _ ≤ _ := by rw [h3]; exact h4
    have hN1e : (N : ℝ) ^ (1 - εb) ≤ (N : ℝ) ^ (1 - ε₁) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have : η * εb ≤ εb := by nlinarith
      linarith
    have hsum : (N : ℝ) * (ord2 q : ℝ) ^ (-εb) + (N : ℝ) ^ (1 - εb) + (q : ℝ) ^ (η / 2)
        ≤ 3 * (N : ℝ) ^ (1 - ε₁) := by linarith
    have hnn : 0 ≤ (N : ℝ) * (ord2 q : ℝ) ^ (-εb) + (N : ℝ) ^ (1 - εb) + (q : ℝ) ^ (η / 2) := by positivity
    have := pow_le_pow_left₀ hnn hsum K
    rw [div_eq_mul_one_div] at hb
    linarith
  calc ∑ q ∈ S, (((box K N).filter (hit q r)).card : ℝ)
      ≤ ∑ q ∈ S, ((N : ℝ) ^ K * (1 / q) + (3 * (N : ℝ) ^ (1 - ε₁)) ^ K) := sum_le_sum hterm
    _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

end S3

end E3
