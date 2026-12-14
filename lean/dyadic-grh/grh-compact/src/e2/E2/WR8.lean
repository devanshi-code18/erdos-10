import E2.WR7

/-!
# Proposition 6.16(i), part 6: the Cauchy–Schwarz point and its budget

`cs_point`: for `0 < β < 1/2` and `η > 0`, at every large `K` and every `n` the uniform measure on the
ball is admissible (supported on the ball) with `A(μ) ≤ 2^{K(1 − H2(β)/2 + η)}`.
`cs_budget`: under `GRHchar2`, for every `ε > 0` and all large `n` there is a prime `p ≤ n` with
`wt(n − p) ≤ (c(β, 1 − H2(β)/2) + ε) log₂ n`. Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

set_option maxHeartbeats 4000000 in
theorem cs_point (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1 / 2) (η : ℝ) (hη : 0 < η) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n : ℕ, ∃ μ : ZMod (2 ^ K) → ℝ,
      (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ (∀ a, μ a ≠ 0 → a ∈ ballZ n β) ∧
        Amass μ ≤ (2 : ℝ) ^ ((K : ℝ) * ((1 - H2 β / 2) + η)) := by
  have hl := log2_pos
  set c₁ := 1 + 2 * Real.logb 2 (2 / β) with hc₁
  obtain ⟨L₀, hL₀⟩ := poly_small (2 * η) ((2 : ℝ) ^ c₁) (by positivity)
  obtain ⟨K₁, hK₁⟩ := exists_nat_gt (4 / β)
  refine ⟨max L₀ (K₁ + 2), fun K hK n => ?_⟩
  have hKL : L₀ ≤ K := le_trans (le_max_left _ _) hK
  have hKK : K₁ + 2 ≤ K := le_trans (le_max_right _ _) hK
  have hKr : (4 / β : ℝ) < K := lt_of_lt_of_le hK₁ (by exact_mod_cast (show K₁ ≤ K by omega))
  have hβK : 4 < β * K := by rw [div_lt_iff₀ hβ0] at hKr; linarith
  have hK1 : 1 ≤ K := by omega
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  -- the binomial parameters
  set k := ⌊β * K⌋₊ - 1 with hkdef
  set N := K - 1 with hNdef
  have hfl1 : (⌊β * K⌋₊ : ℝ) ≤ β * K := Nat.floor_le (by positivity)
  have hfl2 : β * K - 1 < (⌊β * K⌋₊ : ℝ) := by have := Nat.lt_floor_add_one (β * K); linarith
  have hfl4 : 4 ≤ ⌊β * K⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hkr : (k : ℝ) = ⌊β * K⌋₊ - 1 := by rw [hkdef]; push_cast [show 1 ≤ ⌊β * K⌋₊ by omega]; ring
  have hNr : (N : ℝ) = K - 1 := by rw [hNdef]; push_cast [hK1]; ring
  have hk0 : 0 < k := by omega
  have hk1 : ((k : ℝ) + 1) ≤ β * K := by rw [hkr]; linarith
  have hkN : k < N := by
    have : (k : ℝ) < N := by rw [hkr, hNr]; nlinarith
    exact_mod_cast this
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the ball is large
  have hB := ball_card_ge (K := K) n β k hK1 hk1
  have hC := choose_ge N k hk0 hkN
  have hNK : (N : ℝ) + 1 = K := by rw [hNr]; ring
  rw [hNK] at hC
  have hBr : (2 : ℝ) ^ (N * H2 (k / N)) ≤ K * (ballZ (K := K) n β).card := by
    refine hC.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hB) hKpos.le)
  have hBpos : (0 : ℝ) < (ballZ (K := K) n β).card := by
    have : (0 : ℝ) < K * (ballZ (K := K) n β).card := lt_of_lt_of_le (by positivity) hBr
    exact pos_of_mul_pos_right this hKpos.le
  have hne : (ballZ (K := K) n β).Nonempty := Finset.card_pos.mp (by exact_mod_cast hBpos)
  obtain ⟨h0, h1, hsupp, hsq⟩ := unifB_props (K := K) n β hne
  refine ⟨unifB n β, h0, h1, hsupp, ?_⟩
  have hunit : ∀ a, ¬ IsUnit a → unifB (K := K) n β a = 0 := by
    intro a ha; by_contra h
    have := hsupp a h; simp only [ballZ, mem_filter, mem_univ, true_and] at this; exact ha this.1
  have hcs := amass_cs (unifB (K := K) n β) hunit
  rw [hsq, totient_two_pow' K hK1] at hcs
  -- the entropy of `a = k/N` is close to that of `β`
  set a : ℝ := k / N with ha
  have ha0 : 0 < a := by positivity
  have haβ : a ≤ β := by
    rw [ha, div_le_iff₀ hN0, hNr]; nlinarith
  have ha2 : β / 2 ≤ a := by
    rw [ha, le_div_iff₀ hN0, hNr, hkr]
    have : 2 ≤ β * K / 2 := by linarith
    nlinarith
  have hH := H2_tangent_up a β ha0 (by linarith) hβ0 (by linarith)
  have hlog : Real.log ((1 - a) / a) / Real.log 2 ≤ Real.logb 2 (2 / β) := by
    rw [Real.logb]
    apply div_le_div_of_nonneg_right _ hl.le
    apply Real.log_le_log (by apply div_pos <;> linarith)
    rw [div_le_div_iff₀ ha0 hβ0]; nlinarith
  have hlog0 : 0 ≤ Real.log ((1 - a) / a) / Real.log 2 := by
    apply div_nonneg _ hl.le
    apply Real.log_nonneg; rw [le_div_iff₀ ha0]; linarith
  have hβa : (β - a) * N ≤ 2 := by
    rw [ha, sub_mul, div_mul_cancel₀ _ hN0.ne', hNr, hkr]; nlinarith
  have hHβ1 : H2 β ≤ 1 := H2_le_one β hβ0 (by linarith)
  have hexp : (K : ℝ) * H2 β - N * H2 a ≤ c₁ := by
    have e : (K : ℝ) * H2 β - N * H2 a = H2 β + N * (H2 β - H2 a) := by rw [hNr]; ring
    rw [e, hc₁]
    have : (N : ℝ) * (H2 β - H2 a) ≤ 2 * Real.logb 2 (2 / β) := by
      calc (N : ℝ) * (H2 β - H2 a) ≤ N * ((β - a) * (Real.log ((1 - a) / a) / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hH hN0.le
        _ = ((β - a) * N) * (Real.log ((1 - a) / a) / Real.log 2) := by ring
        _ ≤ 2 * Real.logb 2 (2 / β) := by
            apply mul_le_mul hβa hlog hlog0 (by norm_num)
    linarith
  -- the final comparison, squared
  have hpoly := hL₀ K hKL
  set X := (2 : ℝ) ^ ((K : ℝ) * ((1 - H2 β / 2) + η)) with hX
  have hX2 : X ^ 2 = (2 : ℝ) ^ ((2 : ℝ) * K) * (2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ (2 * η * K) := by
    rw [hX, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_add (by norm_num)]
    congr 1; push_cast; ring
  have hA0 : 0 ≤ Amass (unifB (K := K) n β) := by unfold Amass; positivity
  have hsq2 : Amass (unifB (K := K) n β) ^ 2 ≤ X ^ 2 := by
    refine hcs.trans ?_
    have e2K : ((2 : ℝ) ^ K / 2) ^ 2 = (2 : ℝ) ^ ((2 : ℝ) * K) / 4 := by
      rw [div_pow, ← pow_mul, ← Real.rpow_natCast]; push_cast; ring_nf
    rw [e2K, hX2]
    -- `1/|B| ≤ K 2^{−N H2 a}`
    have hinvB : 1 / ((ballZ (K := K) n β).card : ℝ) ≤ K * (2 : ℝ) ^ (-(N * H2 a)) := by
      rw [div_le_iff₀ hBpos]
      have h2 : (2 : ℝ) ^ (-(N * H2 a)) * (2 : ℝ) ^ (N * H2 a) = 1 := by
        rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
      have := mul_le_mul_of_nonneg_left hBr (show (0 : ℝ) ≤ (2 : ℝ) ^ (-(N * H2 a)) by positivity)
      rw [h2] at this; linarith
    have hkey : (K : ℝ) * (2 : ℝ) ^ (-(N * H2 a)) ≤ 4 * ((2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ (2 * η * K)) := by
      have e : (2 : ℝ) ^ (-(N * H2 a)) = (2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ ((K : ℝ) * H2 β - N * H2 a) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      rw [e]
      have hc : (2 : ℝ) ^ ((K : ℝ) * H2 β - N * H2 a) ≤ (2 : ℝ) ^ c₁ :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      have hKc : (K : ℝ) * (2 : ℝ) ^ c₁ ≤ 4 * (2 : ℝ) ^ (2 * η * K) := by
        have h3 : (K : ℝ) ≤ ((K : ℝ) + 1) ^ 3 := by
          have h1' : (1 : ℝ) ≤ (K : ℝ) + 1 := by linarith
          calc (K : ℝ) ≤ ((K : ℝ) + 1) ^ 1 := by rw [pow_one]; linarith
            _ ≤ ((K : ℝ) + 1) ^ 3 := pow_le_pow_right₀ h1' (by norm_num)
        have : (2 : ℝ) ^ c₁ * (K : ℝ) ≤ (2 : ℝ) ^ c₁ * ((K : ℝ) + 1) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
        have h4 : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * η * K) := by positivity
        linarith [hpoly]
      have hp1 : 0 ≤ (2 : ℝ) ^ (-(K * H2 β)) := by positivity
      calc (K : ℝ) * ((2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ ((K : ℝ) * H2 β - N * H2 a))
          ≤ (K : ℝ) * ((2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ c₁) := by gcongr
        _ = (2 : ℝ) ^ (-(K * H2 β)) * ((K : ℝ) * (2 : ℝ) ^ c₁) := by ring
        _ ≤ (2 : ℝ) ^ (-(K * H2 β)) * (4 * (2 : ℝ) ^ (2 * η * K)) := mul_le_mul_of_nonneg_left hKc hp1
        _ = 4 * ((2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ (2 * η * K)) := by ring
    have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) * K) / 4 := by positivity
    calc (2 : ℝ) ^ ((2 : ℝ) * K) / 4 * (1 / ((ballZ (K := K) n β).card : ℝ))
        ≤ (2 : ℝ) ^ ((2 : ℝ) * K) / 4 * (4 * ((2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ (2 * η * K))) :=
          mul_le_mul_of_nonneg_left (hinvB.trans hkey) hpos
      _ = (2 : ℝ) ^ ((2 : ℝ) * K) * (2 : ℝ) ^ (-(K * H2 β)) * (2 : ℝ) ^ (2 * η * K) := by ring
  exact (pow_le_pow_iff_left₀ hA0 (by positivity) two_ne_zero).mp hsq2

/-- **The Cauchy–Schwarz point of the class.** -/
theorem cs_budget (hG : GRHchar2) (β : ℝ) (hβ0 : 0 < β) (hβ : β < 1 / 2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (wt (n - p) : ℝ) ≤ (cost β (1 - H2 β / 2) + ε) * Real.logb 2 n :=
  reduction hG β (1 - H2 β / 2) hβ0.le hβ (fun η hη => cs_point β hβ0 hβ η hη) ε hε

end Erdos10.E2.WG
