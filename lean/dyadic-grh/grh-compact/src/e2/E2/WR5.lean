import E2.WR4

/-!
# Proposition 6.16(i): the reduction theorem

See `E2/WR4.lean` for the statement in words. Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

theorem cost_eq (β γ : ℝ) : cost β γ = 1 / 2 - (1 / 2 - β) * (1 / (2 * max γ (1 / 2))) := by
  unfold cost; ring

theorem key_arith (β κ ε₁ L K m : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2) (hε₁0 : 0 < ε₁) (hε₁4 : ε₁ ≤ 1 / 4)
    (hε₁κ : ε₁ ≤ κ / 2) (hL : 0 ≤ L) (hm : m = L + 1 - K) (hK : (κ - ε₁) * L - 1 ≤ K) :
    β * K + (1 / 2 + ε₁) * m ≤ (1 / 2 - (1 / 2 - β) * κ + 2 * ε₁) * L + 2 := by
  have hθβ : 0 ≤ 1 / 2 + ε₁ - β := by linarith
  have h1 : (1 / 2 + ε₁ - β) * ((κ - ε₁) * L - 1) ≤ (1 / 2 + ε₁ - β) * K := mul_le_mul_of_nonneg_left hK hθβ
  have hc : 0 ≤ ε₁ * (1 / 2 + κ - ε₁ + β) * L := mul_nonneg (mul_nonneg hε₁0.le (by linarith)) hL
  rw [hm]
  nlinarith

set_option maxHeartbeats 8000000 in
/-- **Prop. 6.16(i): the budget of a GRH-character method.** -/
theorem reduction (hG : GRHchar2) (β γ : ℝ) (hβ0 : 0 ≤ β) (hβ : β < 1 / 2)
    (hach : ∀ η : ℝ, 0 < η → ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ n : ℕ, ∃ μ : ZMod (2 ^ K) → ℝ,
      (∀ a, 0 ≤ μ a) ∧ ∑ a, μ a = 1 ∧ (∀ a, μ a ≠ 0 → a ∈ ballZ n β) ∧
        Amass μ ≤ (2 : ℝ) ^ ((K : ℝ) * (γ + η)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (wt (n - p) : ℝ) ≤ (cost β γ + ε) * Real.logb 2 n := by
  set M := max γ (1 / 2) with hM
  have hM2 : (1 / 2 : ℝ) ≤ M := le_max_right _ _
  set κ := 1 / (2 * M) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  set ε₁ := min (min (ε / 8) (κ / 2)) (1 / 4) with hε₁
  have hε₁0 : 0 < ε₁ := lt_min (lt_min (by linarith) (by linarith)) (by norm_num)
  have hε₁8 : ε₁ ≤ ε / 8 := le_trans (min_le_left _ _) (min_le_left _ _)
  have hε₁κ : ε₁ ≤ κ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
  have hε₁4 : ε₁ ≤ 1 / 4 := min_le_right _ _
  set κ' := κ - ε₁ with hκ'
  have hκ'0 : 0 < κ' := by linarith
  have hκ'1 : κ' ≤ 1 - ε₁ := by linarith
  set θ := 1 / 2 + ε₁ with hθ
  set η := ε₁ / 4 with hη
  have hη0 : 0 < η := by positivity
  set h₁ := 1 - H2 (1 - θ) with hh₁
  have hh₁0 : 0 < h₁ := by
    have := H2_lt_one (1 - θ) (by rw [hθ]; linarith) (by rw [hθ]; linarith); rw [hh₁]; linarith
  obtain ⟨C, hC0, hC⟩ := good_sum_lower hG
  obtain ⟨K₀, hK₀⟩ := hach η hη0
  obtain ⟨La, hLa⟩ := poly_small (ε₁ / 4) (8 * (C + 2)) (by positivity)
  obtain ⟨Lb, hLb⟩ := poly_small (ε₁ * h₁) 4 (by positivity)
  obtain ⟨Lc, hLc⟩ := exists_nat_gt ((K₀ + 2) / κ' + 4 / ε)
  set L₀ := max (max La Lb) Lc
  refine ⟨2 ^ L₀, fun n hn => ?_⟩
  have h2L₀ : 0 < 2 ^ L₀ := by positivity
  have hn0 : n ≠ 0 := by omega
  set L := Nat.log 2 n with hLdef
  have hL₀L : L₀ ≤ L := Nat.le_log_of_pow_le (by norm_num) hn
  have hLa' : La ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL₀L
  have hLb' : Lb ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL₀L
  have hLc' : (Lc : ℝ) ≤ L := by exact_mod_cast le_trans (le_max_right _ _) hL₀L
  have hLr : (K₀ + 2) / κ' + 4 / ε < L := lt_of_lt_of_le hLc hLc'
  have h2L : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
  have hn2L : n < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hLpos : (0 : ℝ) ≤ L := by positivity
  -- the modulus
  set K := ⌊κ' * L⌋₊ with hKdef
  have hKle : (K : ℝ) ≤ κ' * L := Nat.floor_le (by positivity)
  have hKge : κ' * L - 1 ≤ (K : ℝ) := by have := Nat.lt_floor_add_one (κ' * L); linarith
  have h4ε : 0 ≤ 4 / ε := by positivity
  have hKκ : 0 ≤ (K₀ + 2) / κ' := by positivity
  have hK0' : (K₀ + 2 : ℝ) ≤ κ' * L := by
    have h1 : (K₀ + 2) / κ' < L := by linarith
    rw [div_lt_iff₀ hκ'0] at h1; linarith
  have hKK₀ : K₀ ≤ K := by
    have : (K₀ : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hK₀0 : (0 : ℝ) ≤ K₀ := by positivity
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ K := by linarith
    exact_mod_cast this
  have hKL : K ≤ L := by
    have : (K : ℝ) ≤ L := by nlinarith
    exact_mod_cast this
  set m := L + 1 - K with hm
  have hKm : K + m = L + 1 := by omega
  have hmr : (m : ℝ) = L + 1 - K := by rw [hm]; push_cast [show K ≤ L + 1 by omega]; ring
  have hmε : ε₁ * L ≤ m := by rw [hmr]; nlinarith
  -- the measure
  obtain ⟨μ, hμ0, hμ1, hμB, hμA⟩ := hK₀ K hKK₀ n
  have hsupp : ∀ a, ¬ IsUnit a → μ a = 0 := by
    intro a ha; by_contra h
    have := hμB a h; simp only [ballZ, mem_filter, mem_univ, true_and] at this; exact ha this.1
  have hKn : 2 ^ K ≤ n := le_trans (Nat.pow_le_pow_right (by norm_num) hKL) h2L
  have hnKm : n < 2 ^ (K + m) := by rw [hKm]; exact hn2L
  have hmain := hC K hK1 μ hμ0 hsupp hμ1 n m hKn hnKm θ
  -- bounds on the error terms
  have hA : Amass μ ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) := by
    refine hμA.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    exact kappa_bound γ ε₁ hε₁0 hε₁4 hε₁κ K L hKle
  have hA0 : 0 ≤ Amass μ := by unfold Amass; positivity
  have hnr : (2 : ℝ) ^ L ≤ n := by exact_mod_cast h2L
  have hnr' : (n : ℝ) < 2 ^ (L + 1) := by exact_mod_cast hn2L
  have hl2 := log2_pos
  have hl21 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; norm_num at this; linarith
  have hlogn : Real.log n ≤ (L + 1) := by
    have h1 : Real.log n ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hn0) hnr'.le
    rw [Real.log_pow] at h1; push_cast at h1; nlinarith
  have hlogn0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hsq2 : (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ ((L : ℝ) / 2) = 2 ^ L := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
  have hsqn : √(n : ℝ) ≤ 2 * (2 : ℝ) ^ ((L : ℝ) / 2) := by
    rw [Real.sqrt_le_left (by positivity)]
    calc (n : ℝ) ≤ 2 ^ (L + 1) := hnr'.le
      _ = 2 * 2 ^ L := by ring
      _ ≤ (2 * (2 : ℝ) ^ ((L : ℝ) / 2)) ^ 2 := by
          rw [mul_pow, sq ((2 : ℝ) ^ ((L : ℝ) / 2)), hsq2]
          have : (0 : ℝ) ≤ 2 ^ L := by positivity
          linarith
  have hpowL : (1 : ℝ) ≤ (2 : ℝ) ^ ((L : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
  have hE : C * √n * Real.log n ^ 2 + NPb n ≤ (2 * C + 4) * (2 : ℝ) ^ ((L : ℝ) / 2) * ((L : ℝ) + 1) ^ 2 := by
    have h1 : C * √n * Real.log n ^ 2 ≤ C * (2 * (2 : ℝ) ^ ((L : ℝ) / 2)) * ((L : ℝ) + 1) ^ 2 := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hsqn hC0) (pow_le_pow_left₀ hlogn0 hlogn 2) (by positivity)
        (by positivity)
    have h2 : NPb n ≤ (4 * (2 : ℝ) ^ ((L : ℝ) / 2)) * ((L : ℝ) + 1) ^ 2 := by
      unfold NPb
      have hs : ((Nat.sqrt n : ℕ) : ℝ) ≤ √(n : ℝ) := Real.nat_sqrt_le_real_sqrt
      push_cast
      rw [← hLdef]
      have : ((Nat.sqrt n : ℝ) + 1) ≤ 4 * (2 : ℝ) ^ ((L : ℝ) / 2) := by linarith only [hs, hsqn, hpowL]
      calc ((Nat.sqrt n : ℝ) + 1) * ((L : ℝ) + 1) * Real.log n
          ≤ (4 * (2 : ℝ) ^ ((L : ℝ) / 2)) * ((L : ℝ) + 1) * ((L : ℝ) + 1) := by
            apply mul_le_mul (mul_le_mul_of_nonneg_right this (by positivity)) hlogn hlogn0 (by positivity)
        _ = (4 * (2 : ℝ) ^ ((L : ℝ) / 2)) * ((L : ℝ) + 1) ^ 2 := by ring
    linarith only [h1, h2]
  have hErr : Amass μ * (C * √n * Real.log n ^ 2 + NPb n) ≤ (2 : ℝ) ^ L / 4 := by
    have hpa := hLa L hLa'
    have e : (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ (ε₁ / 4 * L) = 2 ^ L := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
    have hL1 : ((L : ℝ) + 1) ^ 2 ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc Amass μ * (C * √n * Real.log n ^ 2 + NPb n)
        ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * ((2 * C + 4) * (2 : ℝ) ^ ((L : ℝ) / 2) * ((L : ℝ) + 1) ^ 2) :=
          mul_le_mul hA hE (by unfold NPb; positivity) (by positivity)
      _ ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * (2 : ℝ) ^ ((L : ℝ) / 2) * ((8 * (C + 2)) * ((L : ℝ) + 1) ^ 3) / 4 := by
          have : (2 * C + 4) * ((L : ℝ) + 1) ^ 2 ≤ (8 * (C + 2)) * ((L : ℝ) + 1) ^ 3 / 4 := by nlinarith
          have hp : 0 ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * (2 : ℝ) ^ ((L : ℝ) / 2) := by positivity
          nlinarith
      _ ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * (2 : ℝ) ^ ((L : ℝ) / 2) * (2 : ℝ) ^ (ε₁ / 4 * L) / 4 := by
          have hp : 0 ≤ (2 : ℝ) ^ ((1 / 2 - ε₁ / 4) * L) * (2 : ℝ) ^ ((L : ℝ) / 2) := by positivity
          gcongr
      _ = (2 : ℝ) ^ L / 4 := by rw [e]
  -- the heavy part
  have hφ : ((2 ^ K).totient : ℝ) = 2 ^ K / 2 := totient_two_pow' K hK1
  have hheavy : ((2 ^ K).totient : ℝ) * Real.log n * ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card ≤
      (2 : ℝ) ^ L / 4 := by
    have hc := heavy_card m θ (by rw [hθ]; linarith) (by rw [hθ]; linarith)
    have hpb := hLb L hLb'
    rw [hφ]
    have e : (2 : ℝ) ^ K / 2 * (2 : ℝ) ^ ((m : ℝ) * H2 (1 - θ)) = (2 : ℝ) ^ ((L : ℝ) - m * h₁) := by
      rw [← Real.rpow_natCast, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add (by norm_num),
        ← Real.rpow_add (by norm_num)]
      congr 1; rw [hh₁, hmr]; ring
    have hmh : (2 : ℝ) ^ ((L : ℝ) - m * h₁) ≤ (2 : ℝ) ^ ((L : ℝ) - ε₁ * h₁ * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have e2 : (2 : ℝ) ^ ((L : ℝ) - ε₁ * h₁ * L) * (2 : ℝ) ^ (ε₁ * h₁ * L) = 2 ^ L := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast]; congr 1; ring
    have hL1 : ((L : ℝ) + 1) ≤ ((L : ℝ) + 1) ^ 3 := by
      have : (1 : ℝ) ≤ (L : ℝ) + 1 := by linarith
      calc ((L : ℝ) + 1) = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ this (by norm_num)
    calc (2 : ℝ) ^ K / 2 * Real.log n * ((range (2 ^ m)).filter (fun h => θ * m < (wt h : ℝ))).card
        ≤ (2 : ℝ) ^ K / 2 * ((L : ℝ) + 1) * (2 : ℝ) ^ ((m : ℝ) * H2 (1 - θ)) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hlogn (by positivity)) hc (by positivity) (by positivity)
      _ = ((L : ℝ) + 1) * (2 : ℝ) ^ ((L : ℝ) - m * h₁) := by rw [← e]; ring
      _ ≤ ((L : ℝ) + 1) * (2 : ℝ) ^ ((L : ℝ) - ε₁ * h₁ * L) := mul_le_mul_of_nonneg_left hmh (by positivity)
      _ ≤ (2 : ℝ) ^ ((L : ℝ) - ε₁ * h₁ * L) * (2 : ℝ) ^ (ε₁ * h₁ * L) / 4 := by
          have hp : 0 ≤ (2 : ℝ) ^ ((L : ℝ) - ε₁ * h₁ * L) := by positivity
          have h3 : 4 * ((L : ℝ) + 1) ≤ (2 : ℝ) ^ (ε₁ * h₁ * L) := le_trans (by linarith only [hL1]) hpb
          have h4 := mul_le_mul_of_nonneg_left h3 hp
          linarith only [h4]
      _ = (2 : ℝ) ^ L / 4 := by rw [e2]
  -- a good prime exists
  have hpos : 0 < ((2 ^ K).totient : ℝ) * ∑ p ∈ (range (n + 1)).filter
      (fun p => p.Prime ∧ ¬ θ * m < (wt ((n - p) / 2 ^ K) : ℝ)), μ (p : ZMod (2 ^ K)) * Real.log p := by
    have : (0 : ℝ) < 2 ^ L := by positivity
    linarith
  have hsum_ne : ∑ p ∈ (range (n + 1)).filter (fun p => p.Prime ∧ ¬ θ * m < (wt ((n - p) / 2 ^ K) : ℝ)),
      μ (p : ZMod (2 ^ K)) * Real.log p ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  simp only [mem_filter, mem_range, not_lt] at hp
  obtain ⟨hpn, hpp, hhigh⟩ := hp
  have hμp : μ (p : ZMod (2 ^ K)) ≠ 0 := fun h => hpne (by rw [h, zero_mul])
  have hlow := ball_low n p (by omega) β (hμB _ hμp)
  refine ⟨p, hpp, by omega, ?_⟩
  -- the weight of `n − p`
  rw [wt_split (n - p) K]
  push_cast
  have hlogb : (L : ℝ) ≤ Real.logb 2 n := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by exact_mod_cast Nat.pos_of_ne_zero hn0), Real.rpow_natCast]
    exact hnr
  have hcost0 : 0 ≤ cost β γ := by
    rw [cost_eq, ← hκ]
    have : (1 / 2 - β) * κ ≤ (1 / 2) * 1 :=
      mul_le_mul (by linarith only [hβ0]) hκ1 hκ0.le (by norm_num)
    linarith only [this]
  have hkey : β * K + θ * m ≤ (cost β γ + 2 * ε₁) * L + 2 := by
    have h := key_arith β κ ε₁ L K m hβ0 hβ hε₁0 hε₁4 hε₁κ hLpos hmr hKge
    rw [cost_eq]; exact h
  have hL4 : 2 ≤ ε / 2 * L := by
    have : 4 / ε < L := by linarith only [hLr, hKκ]
    rw [div_lt_iff₀ hε] at this; linarith only [this]
  calc (wt ((n - p) % 2 ^ K) : ℝ) + wt ((n - p) / 2 ^ K) ≤ β * K + θ * m := add_le_add hlow hhigh
    _ ≤ (cost β γ + 2 * ε₁) * L + 2 := hkey
    _ ≤ (cost β γ + 2 * ε₁) * L + ε / 2 * L := by linarith
    _ ≤ (cost β γ + ε) * L := by
        have : (2 * ε₁ + ε / 2) * L ≤ ε * L := mul_le_mul_of_nonneg_right (by linarith only [hε₁8, hε]) hLpos
        linarith only [this]
    _ ≤ (cost β γ + ε) * Real.logb 2 n := mul_le_mul_of_nonneg_left hlogb (by linarith)

end Erdos10.E2.WG
