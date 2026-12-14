import E3.RU1Wdefs
import E3.RU1Lstar

/-!
# Theorem R, U1: the small-`T` total `W_small`

`W_small_le`: the small-`T` part of the decomposition (`g > Y^a`, `∏T ≤ g`) totals at most
`C₁ e^{416} a^{-1} · 8 (log 4 + (2|C_m| + 1)/log 2) e^{-a}`: `log Y/log g ≤ 1/a`, the `T`-sum
(`sumT_small`), Rankin over `g > Y^a` at `σ = 1/log ℓ*` (`rankin_merge`), and the `ℓ*`-sum
(`lstar_sum_U1`).
-/

namespace E3.R.U1

open Finset Real

theorem W_small_le (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
    {Q : ℕ} (hQ : 16 ≤ Q) (C1 : ℝ) (hC1 : 0 < C1) (Y : ℕ) (hY : 3 ≤ Y) (a : ℝ) (ha : 2 ≤ a) :
    ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
      (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
        C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
          sieveProd l g else 0)
      ≤ C1 * Real.exp 416 * (1 / a) * (8 * (Real.log 4 + (2 * |Cm| + 1) / Real.log 2) * Real.exp (-a)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hY1 : (1 : ℝ) ≤ Y := by exact_mod_cast (show 1 ≤ Y by omega)
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg hY1
  have hYa : (0 : ℝ) < (Y : ℝ) ^ a := Real.rpow_pos_of_pos hY0 a
  have ha0 : 0 < a := by linarith
  -- per `ℓ*`
  have hl_bound : ∀ l ∈ LsY Y,
      ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
          C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
            sieveProd l g else 0)
      ≤ C1 * Real.exp 416 * (1 / a) * (thl Q l / ((l : ℝ) - 1) * Real.exp (-(a * (Real.log Y / Real.log l)))) := by
    intro l hl
    obtain ⟨hlp, hl7, hlY⟩ := mem_LsY.1 hl
    have hl7R : (7 : ℝ) ≤ l := by exact_mod_cast hl7
    have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by linarith
    have hloglpos : 0 < Real.log l := Real.log_pos (by linarith)
    have hthl0 : 0 ≤ thl Q l := by linarith [thl_ge_one hQ1 l]
    set σ := 1 / Real.log l with hσ
    have hσ0 : 0 < σ := by positivity
    have hPRt : ∀ t ∈ PR Y l, (1 : ℝ) ≤ (t : ℝ) - 1 := by
      intro t ht
      have := (PR_mem.1 ht).2.1
      have : (8 : ℝ) ≤ t := by exact_mod_cast (show 8 ≤ t by omega)
      linarith
    have hPR2 : ∀ t ∈ PR Y l, 2 ≤ t := fun t ht => (PR_mem.1 ht).1.two_le
    have hsT := sumT_small hQ (PR Y l) hPR2
    -- per `g`
    have hg_bound : ∀ g ∈ Dl Y l,
        ∑ T ∈ (PR Y l).powerset, wt Q l g T *
          (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
            C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
              sieveProd l g else 0)
        ≤ (if (Y : ℝ) ^ a < g then thetaR Q g / g.totient * sieveProd l g else 0) *
            (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1)) * Real.exp 16) := by
      intro g hg
      obtain ⟨hg0, hgpf⟩ := mem_Dl (by omega) hg
      have hgR : (1 : ℝ) ≤ g := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hg0
      have htot : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hg0)
      have hth0 := thetaR_nonneg hQ1 g
      have hsp0 : 0 ≤ sieveProd l g := by
        unfold sieveProd
        apply prod_nonneg
        intro ℓ hℓ
        exact sieve_factor_nonneg (mem_Lset.1 (mem_filter.1 hℓ).1).1.two_le
      by_cases hga : (Y : ℝ) ^ a < g
      · rw [if_pos hga]
        have hlogg : a * Real.log Y < Real.log g := by
          have := Real.log_lt_log hYa hga
          rwa [Real.log_rpow hY0] at this
        have hloggpos : 0 < Real.log g := by nlinarith
        have hratio : Real.log Y / Real.log g ≤ 1 / a := by
          rw [div_le_div_iff₀ hloggpos ha0]; linarith
        have hterm : ∀ T ∈ (PR Y l).powerset, wt Q l g T *
            (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
              C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
                sieveProd l g else 0)
            ≤ thetaR Q g / g.totient * sieveProd l g * (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1))) *
                (hT Q T / ∏ t ∈ T, ((t : ℝ) - 1)) := by
          intro T hT'
          have hTsub := mem_powerset.1 hT'
          have hP1 : (0 : ℝ) < ∏ t ∈ T, ((t : ℝ) - 1) :=
            prod_pos (fun t ht => by have := hPRt t (hTsub ht); linarith)
          have hwt0 := wt_nonneg hQ1 l g T
          have hhT0 := hT_nonneg hQ1 T
          split_ifs with hc
          · unfold wt
            have e : thetaR Q g * thl Q l * hT Q T *
                (C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
                  sieveProd l g)
                = thetaR Q g / g.totient * sieveProd l g * (C1 * (Real.log Y / Real.log g) *
                    (thl Q l / ((l : ℝ) - 1))) * (hT Q T / ∏ t ∈ T, ((t : ℝ) - 1)) := by
              field_simp
            rw [e]
            apply mul_le_mul_of_nonneg_right _ (div_nonneg hhT0 hP1.le)
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ (div_nonneg hthl0 hl1.le)
            exact mul_le_mul_of_nonneg_left hratio hC1.le
          · rw [mul_zero]; positivity
        calc _ ≤ ∑ T ∈ (PR Y l).powerset, thetaR Q g / g.totient * sieveProd l g *
              (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1))) * (hT Q T / ∏ t ∈ T, ((t : ℝ) - 1)) :=
              sum_le_sum hterm
          _ = thetaR Q g / g.totient * sieveProd l g * (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1))) *
              ∑ T ∈ (PR Y l).powerset, hT Q T / ∏ t ∈ T, ((t : ℝ) - 1) := by rw [mul_sum]
          _ ≤ thetaR Q g / g.totient * sieveProd l g * (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1))) *
              Real.exp 16 := mul_le_mul_of_nonneg_left hsT (by positivity)
          _ = _ := by ring
      · rw [if_neg hga, zero_mul]
        apply le_of_eq
        apply sum_eq_zero
        intro T _
        rw [if_neg (fun h => hga h.1), mul_zero]
    -- Rankin over `g`
    have hD : ∀ d ∈ Dl Y l, d ≠ 0 ∧ d.primeFactors ⊆ Lset l := fun d hd => mem_Dl (by omega) hd
    have hRk := rankin_merge hQ hl7 (Dl Y l) hD
    have hGσ : ((Y : ℝ) ^ a) ^ (-σ) = Real.exp (-(a * (Real.log Y / Real.log l))) := by
      rw [Real.rpow_def_of_pos hYa, Real.log_rpow hY0, hσ]
      congr 1; field_simp
    have hgsum : ∑ g ∈ Dl Y l, (if (Y : ℝ) ^ a < g then thetaR Q g / g.totient * sieveProd l g else 0)
        ≤ ((Y : ℝ) ^ a) ^ (-σ) * Real.exp 400 := by
      have hpt : ∀ g ∈ Dl Y l, (if (Y : ℝ) ^ a < g then thetaR Q g / g.totient * sieveProd l g else 0)
          ≤ ((Y : ℝ) ^ a) ^ (-σ) * ((g : ℝ) ^ σ * thetaR Q g / g.totient * sieveProd l g) := by
        intro g hg
        obtain ⟨hg0, _⟩ := mem_Dl (by omega) hg
        have hgpos : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
        have htot : (0 : ℝ) < g.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero hg0)
        have hth0 := thetaR_nonneg hQ1 g
        have hsp0 : 0 ≤ sieveProd l g := by
          unfold sieveProd
          apply prod_nonneg
          intro ℓ hℓ
          exact sieve_factor_nonneg (mem_Lset.1 (mem_filter.1 hℓ).1).1.two_le
        have hX0 : 0 ≤ thetaR Q g / g.totient * sieveProd l g := by positivity
        split_ifs with hga
        · have h1 : (1 : ℝ) ≤ ((Y : ℝ) ^ a) ^ (-σ) * (g : ℝ) ^ σ := by
            rw [Real.rpow_neg hYa.le, ← div_eq_inv_mul, le_div_iff₀ (Real.rpow_pos_of_pos hYa σ), one_mul]
            exact Real.rpow_le_rpow hYa.le hga.le hσ0.le
          calc thetaR Q g / g.totient * sieveProd l g
              = 1 * (thetaR Q g / g.totient * sieveProd l g) := by ring
            _ ≤ (((Y : ℝ) ^ a) ^ (-σ) * (g : ℝ) ^ σ) * (thetaR Q g / g.totient * sieveProd l g) :=
                mul_le_mul_of_nonneg_right h1 hX0
            _ = _ := by ring
        · have : 0 ≤ (g : ℝ) ^ σ := Real.rpow_nonneg hgpos.le σ
          positivity
      calc _ ≤ ∑ g ∈ Dl Y l, ((Y : ℝ) ^ a) ^ (-σ) * ((g : ℝ) ^ σ * thetaR Q g / g.totient * sieveProd l g) :=
            sum_le_sum hpt
        _ = ((Y : ℝ) ^ a) ^ (-σ) * ∑ g ∈ Dl Y l, (g : ℝ) ^ σ * thetaR Q g / g.totient * sieveProd l g := by
            rw [mul_sum]
        _ ≤ ((Y : ℝ) ^ a) ^ (-σ) * Real.exp 400 := mul_le_mul_of_nonneg_left hRk (by positivity)
    have hK0 : 0 ≤ C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1)) * Real.exp 16 := by positivity
    calc _ ≤ ∑ g ∈ Dl Y l, (if (Y : ℝ) ^ a < g then thetaR Q g / g.totient * sieveProd l g else 0) *
          (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1)) * Real.exp 16) := sum_le_sum hg_bound
      _ = (∑ g ∈ Dl Y l, (if (Y : ℝ) ^ a < g then thetaR Q g / g.totient * sieveProd l g else 0)) *
          (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1)) * Real.exp 16) := by rw [sum_mul]
      _ ≤ (((Y : ℝ) ^ a) ^ (-σ) * Real.exp 400) * (C1 * (1 / a) * (thl Q l / ((l : ℝ) - 1)) * Real.exp 16) :=
          mul_le_mul_of_nonneg_right hgsum hK0
      _ = C1 * (Real.exp 400 * Real.exp 16) * (1 / a) *
            (thl Q l / ((l : ℝ) - 1) * ((Y : ℝ) ^ a) ^ (-σ)) := by ring
      _ = _ := by
          rw [hGσ, ← Real.exp_add]; norm_num
  -- the `ℓ*`-sum
  have hLs : ∀ l ∈ LsY Y, l.Prime ∧ l ≤ Y := fun l hl => ⟨(mem_LsY.1 hl).1, (mem_LsY.1 hl).2.2⟩
  have hlst := lstar_sum_U1 Bm Cm hM (thl Q) (fun l => by linarith [thl_ge_one hQ1 l])
    (fun l => thl_le_two hQ l) Y (by omega) a (by linarith) (LsY Y) hLs
  have hc0 : 0 ≤ C1 * Real.exp 416 * (1 / a) := by positivity
  calc _ ≤ ∑ l ∈ LsY Y, C1 * Real.exp 416 * (1 / a) *
        (thl Q l / ((l : ℝ) - 1) * Real.exp (-(a * (Real.log Y / Real.log l)))) := sum_le_sum hl_bound
    _ = C1 * Real.exp 416 * (1 / a) *
        ∑ l ∈ LsY Y, thl Q l / ((l : ℝ) - 1) * Real.exp (-(a * (Real.log Y / Real.log l))) := by
        rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hlst hc0

end E3.R.U1
