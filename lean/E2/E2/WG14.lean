import E2.WG13

/-!
# Proposition 6.16(ii), part 14: the stability floor `γ(β) ≥ 1 − H2(β) + ε_δ(β)`

`floor_main`: for `0 < δ < β < 1/2`, `m₀ > 0`, `η > 0` there is `K₀` such that for all `K ≥ K₀`, all
`n` and every probability `μ` on `ZMod (2^K)` with mass `≥ m₀` on the unit residues `x` with
`wt((n − x) mod 2^K) ≤ βK`: `A(μ) = Σ_χ |μ̂(χ)| ≥ 2^{K(1 − H2(β) + ε_δ(β) − η)}`, where
`ε_δ(β) = (1−2β)/2 · min{D2(δ‖β), β(1−β)(1 − (1+2δ)^{−1/2})/ln 2}`. Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

/-- `ε_δ(β)`. -/
noncomputable def epsD (δ β : ℝ) : ℝ := (1 - 2 * β) / 2 * bexp δ β

theorem H2_lt_one (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1 / 2) : H2 δ < 1 := by
  unfold H2
  rw [div_lt_one log2_pos]
  have h1δ : 0 < 1 - δ := by linarith
  have a : δ * Real.log (1 / (2 * δ)) < δ * (1 / (2 * δ) - 1) := by
    apply mul_lt_mul_of_pos_left _ h0
    apply Real.log_lt_sub_one_of_pos (by positivity)
    intro h; rw [div_eq_one_iff_eq (by positivity)] at h; linarith
  have b : (1 - δ) * Real.log (1 / (2 * (1 - δ))) ≤ (1 - δ) * (1 / (2 * (1 - δ)) - 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) h1δ.le
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul two_ne_zero h0.ne'] at a
  rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_mul two_ne_zero h1δ.ne'] at b
  have e : δ * (1 / (2 * δ) - 1) + (1 - δ) * (1 / (2 * (1 - δ)) - 1) = 0 := by field_simp; ring
  nlinarith

theorem small_eventually (c t : ℝ) (hc : 0 < c) (ht : 0 < t) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → (2 : ℝ) ^ (-(c * K)) ≤ t := by
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / (c * t * Real.log 2))
  refine ⟨K₀, fun K hK => ?_⟩
  have hl := log2_pos
  have hKr : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  rw [two_rpow]
  have h1 : 1 + c * K * Real.log 2 ≤ Real.exp (c * K * Real.log 2) := by
    have := Real.add_one_le_exp (c * K * Real.log 2); linarith
  have h2 : 1 / t < c * K * Real.log 2 := by
    have : 1 / (c * t * Real.log 2) < K := lt_of_lt_of_le hK₀ hKr
    rw [div_lt_iff₀ (by positivity)] at this
    rw [div_lt_iff₀ ht]; nlinarith
  rw [show Real.log 2 * -(c * K) = -(c * K * Real.log 2) by ring, Real.exp_neg]
  rw [inv_le_comm₀ (Real.exp_pos _) ht]
  rw [one_div] at h2; linarith

theorem totient_two_pow' (K : ℕ) (hK : 1 ≤ K) : ((2 ^ K).totient : ℝ) = 2 ^ K / 2 := by
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)]
  push_cast
  rw [show (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 by rw [← pow_succ]; congr 1; omega]; ring

variable {K : ℕ}

theorem fhat_ind_norm (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (β : ℝ) :
    ‖fhat (fun x => if x ∈ ballZ n β then (1 : ℂ) else 0) χ‖ = ‖ball_sum χ n β‖ := by
  unfold fhat
  simp only [ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter, ← ball_sum_zmod, ← map_sum, Complex.norm_conj]
  congr 1
  rw [Finset.sum_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl; intro x _
  simp only [ballZ, mem_filter, mem_univ, true_and]
  by_cases hu : IsUnit x
  · simp [hu]
  · simp [hu, MulChar.map_nonunit χ hu]

/-- **The stability floor (Prop. 6.16(ii)).** -/
theorem floor_main (β δ : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) (m₀ : ℝ) (hm₀ : 0 < m₀)
    (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ (n : ℕ) (μ : ZMod (2 ^ K) → ℝ), (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      m₀ ≤ ∑ x ∈ ballZ n β, μ x → (2 : ℝ) ^ ((K : ℝ) * (1 - H2 β + epsD δ β - η)) ≤ Amass μ := by
  have hβ0 : 0 < β := lt_trans hδ hδβ
  set b := bexp δ β with hbdef
  have hb0 : 0 ≤ b := bexp_nonneg δ β hδ hδβ hβ
  set C := Cb δ β with hCdef
  have hC0 : 0 < C := by
    have h1β : 0 < 1 - β := by linarith
    have hy1 : β / (1 - β) < 1 := by rw [div_lt_one h1β]; linarith
    simp only [hCdef, Cb]; apply div_pos (by positivity) (by linarith)
  set ξ := min ((1 - 2 * β) / 4) (η / (4 * (b + 1))) with hξdef
  have hξ0 : 0 < ξ := lt_min (by linarith) (by positivity)
  have hξ1 : ξ ≤ (1 - 2 * β) / 4 := min_le_left _ _
  have hξb : ξ * b ≤ η / 4 := by
    have h1 : ξ ≤ η / (4 * (b + 1)) := min_le_right _ _
    calc ξ * b ≤ η / (4 * (b + 1)) * b := mul_le_mul_of_nonneg_right h1 hb0
      _ ≤ η / 4 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
          have : η * b ≤ η * (b + 1) := by linarith
          linarith
  set θ := 1 - 2 * β - 2 * ξ with hθdef
  have hθ0 : 0 < θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  set δ₀ := β / (2 * β + 2 * ξ) with hδ₀def
  have hδ₀0 : 0 < δ₀ := by positivity
  have hδ₀2 : δ₀ < 1 / 2 := by rw [hδ₀def, div_lt_iff₀ (by positivity)]; linarith
  set cP := (2 * β + 2 * ξ) * (1 - H2 δ₀) with hcPdef
  have hcP : 0 < cP := mul_pos (by positivity) (by linarith [H2_lt_one δ₀ hδ₀0 hδ₀2])
  obtain ⟨K₁, hK₁⟩ := small_eventually cP (m₀ / 2) hcP (by positivity)
  obtain ⟨K₂, hK₂⟩ := small_eventually (3 * η / 4) (m₀ * (2 : ℝ) ^ (-(b / 2)) / (4 * C)) (by positivity) (by positivity)
  obtain ⟨K₃, hK₃⟩ := exists_nat_gt (3 / θ)
  refine ⟨max (max K₁ K₂) (K₃ + 1), fun K hK n μ hμ0 hμ1 hmass => ?_⟩
  have hKK₁ : K₁ ≤ K := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK
  have hKK₂ : K₂ ≤ K := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK
  have hKK₃ : K₃ + 1 ≤ K := le_trans (le_max_right _ _) hK
  have hK1 : 1 ≤ K := by omega
  have hKr : (3 : ℝ) ≤ θ * K := by
    have : (3 / θ : ℝ) < K := lt_of_lt_of_le hK₃ (by exact_mod_cast (show K₃ ≤ K by omega))
    rw [div_lt_iff₀ hθ0] at this; linarith
  -- the low-conductor cutoff
  set j := ⌊θ * K⌋₊ with hjdef
  have hjle : (j : ℝ) ≤ θ * K := Nat.floor_le (by positivity)
  have hjge : θ * K - 1 ≤ (j : ℝ) := by have := Nat.lt_floor_add_one (θ * K); linarith
  have hj2 : 2 ≤ j := Nat.le_floor (by push_cast; linarith)
  have hjK : j ≤ K := by
    have h1 : θ * K ≤ K := mul_le_of_le_one_left (by positivity) hθ1
    have : (j : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKj : ((K - j : ℕ) : ℝ) = K - j := by push_cast [hjK]; ring
  have hKj' : (2 * β + 2 * ξ) * K ≤ ((K - j : ℕ) : ℝ) := by rw [hKj]; linarith
  have hβK : β * K ≤ δ₀ * ((K - j : ℕ) : ℝ) := by
    calc β * K = δ₀ * ((2 * β + 2 * ξ) * K) := by rw [hδ₀def]; field_simp
      _ ≤ δ₀ * ((K - j : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hKj' hδ₀0.le
  -- the test function
  set ind : ZMod (2 ^ K) → ℂ := fun x => if x ∈ ballZ n β then (1 : ℂ) else 0 with hind
  set f : ZMod (2 ^ K) → ℂ := fun x => ind x - Pj j ind x with hf
  set U := (univ : Finset (ZMod (2 ^ K))).filter (fun a => IsUnit a)
  set εP := (2 : ℝ) ^ ((K - j : ℕ) * (H2 δ₀ - 1)) with hεP
  have hεP_le : εP ≤ m₀ / 2 := by
    refine le_trans ?_ (hK₁ K hKK₁)
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hH : H2 δ₀ - 1 < 0 := by linarith [H2_lt_one δ₀ hδ₀0 hδ₀2]
    have := mul_le_mul_of_nonpos_right hKj' hH.le
    rw [hcPdef]; linarith
  have hballU : ballZ n β ⊆ U := by
    intro x hx; simp only [ballZ, mem_filter, mem_univ, true_and] at hx
    simp only [U, mem_filter, mem_univ, true_and]; exact hx.1
  have hE1 : ∑ a ∈ U, (μ a : ℂ) * ind a = ((∑ x ∈ ballZ n β, μ x : ℝ) : ℂ) := by
    simp only [hind, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter, Complex.ofReal_sum]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext x; simp only [mem_filter]; constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨hballU h, h⟩
  have hE2 : ‖∑ a ∈ U, (μ a : ℂ) * Pj j ind a‖ ≤ εP := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ a ∈ U, ‖(μ a : ℂ) * Pj j ind a‖ ≤ ∑ a ∈ U, μ a * εP := by
          apply Finset.sum_le_sum; intro a _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ0 a)]
          exact mul_le_mul_of_nonneg_left (P_ball_le n β j hjK δ₀ hδ₀0 hδ₀2.le hβK a) (hμ0 a)
      _ ≤ ∑ a, μ a * εP := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun a _ _ => mul_nonneg (hμ0 a) (by positivity))
      _ = εP := by rw [← Finset.sum_mul, hμ1, one_mul]
  have hE : m₀ / 2 ≤ ‖∑ a ∈ U, (μ a : ℂ) * f a‖ := by
    have : ∑ a ∈ U, (μ a : ℂ) * f a = ∑ a ∈ U, (μ a : ℂ) * ind a - ∑ a ∈ U, (μ a : ℂ) * Pj j ind a := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro a _; simp only [hf]; ring
    rw [this, hE1]
    have h1 := norm_sub_norm_le (((∑ x ∈ ballZ n β, μ x : ℝ) : ℂ)) (∑ a ∈ U, (μ a : ℂ) * Pj j ind a)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (le_trans hm₀.le hmass)] at h1
    linarith
  -- the Fourier side
  set F := C * (2 : ℝ) ^ (K * H2 β) * (2 : ℝ) ^ (-((j : ℝ) / 2 * b)) with hFdef
  have hF : ∀ χ : DirichletCharacter ℂ (2 ^ K), ‖fhat f χ‖ ≤ F := by
    intro χ
    have hlin : fhat f χ = fhat ind χ - fhat (Pj j ind) χ := by
      unfold fhat; rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro x _; simp only [hf]; ring
    rw [hlin, fhat_P χ j (by omega) hjK ind]
    split_ifs with hper
    · rw [sub_self, norm_zero]; positivity
    · rw [sub_zero, fhat_ind_norm]
      exact high_cond χ n j hj2 hjK hper δ β hδ hδβ hβ
  have hdual := duality_le f μ F hF
  rw [totient_two_pow' K hK1] at hdual
  have hFpos : 0 < F := by positivity
  -- `A ≥ (m₀/4C) 2^{K(1 − H2 β)} 2^{(j/2) b}`
  have hA : m₀ / 2 * (2 ^ K / 2) ≤ F * Amass μ := by
    have h1 := le_trans hE hdual
    rw [le_inv_mul_iff₀ (by positivity)] at h1; linarith
  have hgoal : (2 : ℝ) ^ ((K : ℝ) * (1 - H2 β + epsD δ β - η)) * F ≤ m₀ / 2 * (2 ^ K / 2) := by
    -- exponent bookkeeping
    have hjb : (j : ℝ) / 2 * b ≥ ((1 - 2 * β) / 2 * b) * K - η / 4 * K - b / 2 := by
      have : (j : ℝ) / 2 * b ≥ (θ * K - 1) / 2 * b := by
        apply mul_le_mul_of_nonneg_right _ hb0; linarith
      have hK0 : (0 : ℝ) ≤ K := by positivity
      have h2 := mul_le_mul_of_nonneg_right hξb hK0
      rw [hθdef] at this
      have e : (1 - 2 * β - 2 * ξ) * K - 1 = (1 - 2 * β - 2 * ξ) * K - 1 := rfl
      linarith
    have hsmall := hK₂ K hKK₂
    rw [hFdef]
    have e1 : (2 : ℝ) ^ K = (2 : ℝ) ^ (K : ℝ) := (Real.rpow_natCast 2 K).symm
    rw [e1]
    have hexp : (2 : ℝ) ^ ((K : ℝ) * (1 - H2 β + epsD δ β - η)) * (C * (2 : ℝ) ^ (K * H2 β) *
        (2 : ℝ) ^ (-((j : ℝ) / 2 * b))) ≤ C * ((2 : ℝ) ^ (-(3 * η / 4 * K)) * (2 : ℝ) ^ (b / 2)) * (2 : ℝ) ^ (K : ℝ) := by
      rw [show C * ((2 : ℝ) ^ (-(3 * η / 4 * K)) * (2 : ℝ) ^ (b / 2)) * (2 : ℝ) ^ (K : ℝ) =
          C * (2 : ℝ) ^ (-(3 * η / 4 * K) + b / 2 + K) by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring]
      rw [show (2 : ℝ) ^ ((K : ℝ) * (1 - H2 β + epsD δ β - η)) * (C * (2 : ℝ) ^ (K * H2 β) *
          (2 : ℝ) ^ (-((j : ℝ) / 2 * b))) = C * (2 : ℝ) ^ ((K : ℝ) * (1 - H2 β + epsD δ β - η) + K * H2 β +
            -((j : ℝ) / 2 * b)) by
            rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]; ring]
      apply mul_le_mul_of_nonneg_left _ hC0.le
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      unfold epsD; rw [← hbdef]; linarith
    refine hexp.trans ?_
    have h2 : C * ((2 : ℝ) ^ (-(3 * η / 4 * K)) * (2 : ℝ) ^ (b / 2)) ≤ m₀ / 4 := by
      have hb2 : (2 : ℝ) ^ (b / 2) * (2 : ℝ) ^ (-(b / 2)) = 1 := by
        rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
      calc C * ((2 : ℝ) ^ (-(3 * η / 4 * K)) * (2 : ℝ) ^ (b / 2))
          ≤ C * (m₀ * (2 : ℝ) ^ (-(b / 2)) / (4 * C) * (2 : ℝ) ^ (b / 2)) := by gcongr
        _ = m₀ / 4 * ((2 : ℝ) ^ (b / 2) * (2 : ℝ) ^ (-(b / 2))) := by field_simp
        _ = m₀ / 4 := by rw [hb2, mul_one]
    calc C * ((2 : ℝ) ^ (-(3 * η / 4 * K)) * (2 : ℝ) ^ (b / 2)) * (2 : ℝ) ^ (K : ℝ)
        ≤ m₀ / 4 * (2 : ℝ) ^ (K : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = m₀ / 2 * ((2 : ℝ) ^ (K : ℝ) / 2) := by ring
  have := le_trans hgoal hA
  exact le_of_mul_le_mul_right (by linarith [mul_comm F (Amass μ)]) hFpos

end Erdos10.E2.WG
