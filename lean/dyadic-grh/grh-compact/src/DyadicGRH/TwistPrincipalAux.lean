import DyadicGRH.TwistInterface

/-!
# Auxiliary bounds for the principal-character twist

* `nonunitLambda q Y = Σ_{m ≤ Y, (m, q) > 1} Λ(m)`, with `nonunitLambda_le_env`:
  `≤ 12 √Y log²(qY)` (all `m` with `(m, q) > 1` and `Λ(m) ≠ 0` divide `q^K`, `K = ⌊log₂ Y⌋`,
  so the sum is `≤ K log q`; for `log q > √Y` the trivial bound `ψ(Y) ≤ 6Y` is used instead).
* `twisted_one_sub`: the principal character differs from the plain von Mangoldt sum by at most
  `nonunitLambda q Y`.
* The phase `f(t) = e(tβ)`: derivative and norm.
-/

namespace DyadicGRH.TwistP

noncomputable section

open Finset

local notation "Λ" => ArithmeticFunction.vonMangoldt

/-- `Σ_{m ≤ Y, (m, q) > 1} Λ(m)`. -/
def nonunitLambda (q : ℕ) (Y : ℝ) : ℝ :=
  ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ¬ m.Coprime q), Λ m

lemma sum_vonMangoldt_Icc_eq_psi (Y : ℝ) : ∑ m ∈ Icc 1 ⌊Y⌋₊, Λ m = Chebyshev.psi Y := by
  rw [Chebyshev.psi_eq_sum_Icc, Icc_eq_cons_Ioc (Nat.zero_le _), sum_cons,
    ArithmeticFunction.map_zero, zero_add, ← Finset.Icc_add_one_left_eq_Ioc]
  rfl

lemma sum_vonMangoldt_Icc_le (Y : ℝ) (hY : 0 ≤ Y) : ∑ m ∈ Icc 1 ⌊Y⌋₊, Λ m ≤ 6 * Y := by
  rw [sum_vonMangoldt_Icc_eq_psi]
  refine (Chebyshev.psi_le_const_mul_self hY).trans ?_
  have : Real.log 4 < 2 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    push_cast; linarith
  nlinarith

lemma nonunitLambda_nonneg (q : ℕ) (Y : ℝ) : 0 ≤ nonunitLambda q Y :=
  sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg

lemma nonunitLambda_le_psi (q : ℕ) (Y : ℝ) (hY : 0 ≤ Y) : nonunitLambda q Y ≤ 6 * Y :=
  (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans (sum_vonMangoldt_Icc_le Y hY)

lemma nonunitLambda_le_log (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 1 ≤ Y) :
    nonunitLambda q Y ≤ Real.log q * Real.log Y / Real.log 2 := by
  set K := Nat.log 2 ⌊Y⌋₊ with hK
  have hn1 : 1 ≤ ⌊Y⌋₊ := Nat.one_le_floor_iff _ |>.2 hY
  have hqK : q ^ K ≠ 0 := pow_ne_zero _ (by omega)
  -- the sum is at most `Σ_{d ∣ q^K} Λ(d) = K log q`
  have hsub : ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ¬ m.Coprime q), Λ m ≤
      ∑ d ∈ (q ^ K).divisors, Λ d := by
    rw [← sum_filter_ne_zero]
    apply sum_le_sum_of_subset_of_nonneg
    · intro m hm
      simp only [mem_filter, mem_Icc] at hm
      obtain ⟨⟨⟨hm1, hmY⟩, hnu⟩, hΛ⟩ := hm
      rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
      obtain ⟨p, k, hp, hk, rfl⟩ := hΛ
      have hp' : p.Prime := hp.nat_prime
      rw [Nat.coprime_pow_left_iff hk] at hnu
      have hpq : p ∣ q := by
        by_contra h; exact hnu ((Nat.Prime.coprime_iff_not_dvd hp').2 h)
      have hkK : k ≤ K := by
        rw [hK]
        apply Nat.le_log_of_pow_le (by norm_num)
        exact (Nat.pow_le_pow_left hp'.two_le k).trans hmY
      rw [Nat.mem_divisors]
      exact ⟨(pow_dvd_pow_of_dvd hpq k).trans (pow_dvd_pow q hkK), hqK⟩
    · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg
  refine hsub.trans ?_
  rw [ArithmeticFunction.vonMangoldt_sum, Nat.cast_pow, Real.log_pow]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hKY : (K : ℝ) * Real.log 2 ≤ Real.log Y := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    have h1 : 2 ^ K ≤ ⌊Y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊Y⌋₊ : ℝ) := by exact_mod_cast h1
    push_cast at h2
    exact h2.trans (Nat.floor_le (by linarith))
  rw [le_div_iff₀ hl2]
  nlinarith

lemma nonunitLambda_le_env (q : ℕ) (hq : 1 ≤ q) (Y : ℝ) (hY : 2 ≤ Y) :
    nonunitLambda q Y ≤ 12 * Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl2' : Real.log 2 > 1 / 2 := by have := Real.log_two_gt_d9; linarith
  have hlq : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast hq)
  have hlY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hY
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hℓ : Real.log ((q : ℝ) * Y) = Real.log q + Real.log Y := Real.log_mul hq0.ne' (by linarith)
  set ℓ := Real.log ((q : ℝ) * Y)
  have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 (by linarith)
  have hsY1 : 1 ≤ Real.sqrt Y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
  by_cases hcase : Real.log q ≤ Real.sqrt Y
  · refine (nonunitLambda_le_log q hq Y (by linarith)).trans ?_
    rw [div_le_iff₀ hl2]
    have h1 : Real.log q * Real.log Y ≤ Real.sqrt Y * ℓ := by
      rw [hℓ]; nlinarith
    have h2 : Real.sqrt Y * ℓ ≤ 12 * Real.sqrt Y * ℓ ^ 2 * Real.log 2 := by
      have hℓ2 : Real.log 2 ≤ ℓ := by rw [hℓ]; linarith
      have : 1 ≤ 12 * ℓ * Real.log 2 := by nlinarith
      have hℓ0 : 0 ≤ ℓ := hl2.le.trans hℓ2
      have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ Real.sqrt Y * ℓ)
      nlinarith
    linarith
  · push_neg at hcase
    refine (nonunitLambda_le_psi q Y (by linarith)).trans ?_
    have hℓ1 : Real.sqrt Y ≤ ℓ := by rw [hℓ]; linarith
    have hYs : Y = Real.sqrt Y * Real.sqrt Y := (Real.mul_self_sqrt (by linarith)).symm
    have : Real.sqrt Y * Real.sqrt Y ≤ ℓ ^ 2 := by nlinarith
    nlinarith

/-- The principal character against the plain von Mangoldt sum. -/
lemma twisted_one_sub (q : ℕ) (Y β : ℝ) :
    ‖twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixLambda Y β‖ ≤ nonunitLambda q Y := by
  unfold twistedSum signedPrefixLambda nonunitLambda
  rw [← sum_sub_distrib, sum_filter]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  by_cases hu : IsUnit (m : ZMod q)
  · rw [MulChar.one_apply hu, if_neg (not_not.2 ((ZMod.isUnit_iff_coprime m q).1 hu))]
    simp
  · rw [MulChar.map_nonunit _ hu, if_pos (fun h => hu ((ZMod.isUnit_iff_coprime m q).2 h))]
    have h1 : ‖signedPhase ((m : ℝ) * β)‖ = 1 := by
      unfold signedPhase
      rw [Complex.norm_exp]
      simp
    simp [h1, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- `e(tβ)` and its derivative. -/
lemma hasDerivAt_phase (β t : ℝ) :
    HasDerivAt (fun t : ℝ => signedPhase (t * β))
      (2 * Real.pi * Complex.I * β * signedPhase (t * β)) t := by
  unfold signedPhase
  have h : HasDerivAt (fun t : ℝ => 2 * Real.pi * Complex.I * ((t * β : ℝ) : ℂ))
      (2 * Real.pi * Complex.I * β) t := by
    have := ((hasDerivAt_id t).ofReal_comp).const_mul (2 * Real.pi * Complex.I * β)
    have e : (fun t : ℝ => 2 * Real.pi * Complex.I * ((t * β : ℝ) : ℂ)) =
        fun y : ℝ => 2 * Real.pi * Complex.I * β * ((id y : ℝ) : ℂ) := by
      funext y; simp only [id]; push_cast; ring
    rw [e]
    simpa using this
  convert h.cexp using 1
  ring

lemma norm_phase (s : ℝ) : ‖signedPhase s‖ = 1 := by
  unfold signedPhase
  rw [Complex.norm_exp]
  simp

lemma deriv_phase (β t : ℝ) :
    deriv (fun t : ℝ => signedPhase (t * β)) t = 2 * Real.pi * Complex.I * β * signedPhase (t * β) :=
  (hasDerivAt_phase β t).deriv

lemma norm_deriv_phase (β t : ℝ) :
    ‖deriv (fun t : ℝ => signedPhase (t * β)) t‖ = 2 * Real.pi * |β| := by
  rw [deriv_phase, norm_mul, norm_phase, mul_one]
  simp [abs_of_pos Real.pi_pos]

end

end DyadicGRH.TwistP
