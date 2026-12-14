import E3.RU1Wdefs

/-!
# Theorem R, U1: the large-`T` total `W_large`

`W_large_le`: the large-`T` part of the decomposition (`g > Y^a`, `∏T > g`) totals at most
`48 log Y · S(Y) · e^{6 S(Y)} · (Y^a)^{-1/4}`, `S(Y) = ∑_{p ≤ Y} 1/p`: Rankin over `T`
(`sumT_large`), the Euler product over `g` (`sum_theta_div`), and `∏(1 + x) ≤ e^{∑ x}`.
-/

namespace E3.R.U1

open Finset Real

lemma sum_inv_le_Smert (Y : ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≤ Y) :
    ∑ p ∈ S, (1 : ℝ) / p ≤ Smert Y := by
  unfold Smert
  rw [Nat.floor_natCast]
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    rw [mem_filter, mem_range]
    exact ⟨by have := (hS p hp).2; omega, (hS p hp).1⟩
  · intro p _ _; positivity

theorem W_large_le (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
    {Q : ℕ} (hQ : 16 ≤ Q) (Y : ℕ) (hY : 3 ≤ Y) (a : ℝ) (ha : 2 ≤ a) :
    ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
      (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
        24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)
      ≤ 48 * Real.log Y * Smert Y * Real.exp (6 * Smert Y) * ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  have hYa : (0 : ℝ) < (Y : ℝ) ^ a := Real.rpow_pos_of_pos hY0 a
  have hlogY : 0 ≤ Real.log Y := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Y by omega))
  set R := ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ)) with hR
  have hR0 : 0 ≤ R := by positivity
  set Sm := Smert Y with hSm
  -- primes of the index sets
  have hPR : ∀ l, ∀ t ∈ PR Y l, t.Prime ∧ t ≤ Y := fun l t ht => ⟨(PR_mem.1 ht).1, (PR_mem.1 ht).2.2⟩
  have hPR2 : ∀ l, ∀ t ∈ PR Y l, 2 ≤ t := fun l t ht => (PR_mem.1 ht).1.two_le
  -- inner bound for fixed `l`, `g`
  have hinner : ∀ l ∈ LsY Y, ∀ g ∈ Dl Y l,
      ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
          24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)
      ≤ thetaR Q g / g * (48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) := by
    intro l hl g hg
    obtain ⟨hlp, hl7, hlY⟩ := mem_LsY.1 hl
    obtain ⟨hg0, _⟩ := mem_Dl (by omega) hg
    have hgR : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
    have hlR : (0 : ℝ) < l := by exact_mod_cast hlp.pos
    have hth0 := thetaR_nonneg hQ1 g
    have hthl := thl_le_two hQ l
    have hthl0 : 0 ≤ thl Q l := by linarith [thl_ge_one hQ1 l]
    have hprod0 : 0 ≤ ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ)) := prod_nonneg (fun t _ => by positivity)
    by_cases hga : (Y : ℝ) ^ a < g
    · -- rewrite as a filtered sum
      have e1 : ∑ T ∈ (PR Y l).powerset, wt Q l g T *
          (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
            24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)
          = thetaR Q g * thl Q l * (24 * Real.log Y / ((g : ℝ) * l)) *
            ∑ T ∈ (PR Y l).powerset.filter (fun T : Finset ℕ => (g : ℝ) < ∏ t ∈ T, (t : ℝ)),
              hT Q T / ∏ t ∈ T, (t : ℝ) := by
        rw [sum_filter, mul_sum]
        refine sum_congr rfl (fun T hT' => ?_)
        have hTp : ∀ t ∈ T, (0 : ℝ) < t := fun t ht => by
          have := hPR2 l t (mem_powerset.1 hT' ht); exact_mod_cast (show 0 < t by omega)
        have hP0 : (0 : ℝ) < ∏ t ∈ T, (t : ℝ) := prod_pos hTp
        by_cases hc : (g : ℝ) < ∏ t ∈ T, (t : ℝ)
        · rw [if_pos ⟨hga, hc⟩, if_pos hc]
          unfold wt
          field_simp
        · rw [if_neg (fun h => hc h.2), if_neg hc]; ring
      rw [e1]
      have hsT := sumT_large hQ (PR Y l) (hPR2 l) (g : ℝ) hgR
      have hgR' : (g : ℝ) ^ (-(1 / 4 : ℝ)) ≤ R :=
        Real.rpow_le_rpow_of_nonpos hYa hga.le (by norm_num)
      have hc0 : 0 ≤ thetaR Q g * thl Q l * (24 * Real.log Y / ((g : ℝ) * l)) := by positivity
      calc thetaR Q g * thl Q l * (24 * Real.log Y / ((g : ℝ) * l)) *
            ∑ T ∈ (PR Y l).powerset.filter (fun T : Finset ℕ => (g : ℝ) < ∏ t ∈ T, (t : ℝ)),
              hT Q T / ∏ t ∈ T, (t : ℝ)
          ≤ thetaR Q g * thl Q l * (24 * Real.log Y / ((g : ℝ) * l)) *
              ((g : ℝ) ^ (-(1 / 4 : ℝ)) * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) :=
            mul_le_mul_of_nonneg_left hsT hc0
        _ ≤ thetaR Q g * 2 * (24 * Real.log Y / ((g : ℝ) * l)) *
              (R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) := by
            apply mul_le_mul _ (mul_le_mul_of_nonneg_right hgR' hprod0) (by positivity) (by positivity)
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hthl hth0
        _ = thetaR Q g / g * (48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) := by
            field_simp; ring
    · have e0 : ∀ T ∈ (PR Y l).powerset, wt Q l g T *
          (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
            24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0) = 0 := by
        intro T _; rw [if_neg (fun h => hga h.1), mul_zero]
      rw [sum_congr rfl e0, sum_const_zero]
      positivity
  -- sum over `g`, then `l`
  have hg_sum : ∀ l ∈ LsY Y,
      ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
        (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
          24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)
      ≤ 48 * Real.log Y * R * Real.exp (6 * Sm) * (1 / l) := by
    intro l hl
    obtain ⟨hlp, hl7, hlY⟩ := mem_LsY.1 hl
    have hlR : (0 : ℝ) < l := by exact_mod_cast hlp.pos
    have hLs : ∀ ℓ ∈ Lset l, ℓ.Prime := fun ℓ hℓ => (mem_Lset.1 hℓ).1
    have hD : ∀ d ∈ Dl Y l, d ≠ 0 ∧ d.primeFactors ⊆ Lset l := fun d hd => mem_Dl (by omega) hd
    have hθ := sum_theta_div hQ (Lset l) (Dl Y l) hLs hD
    have hprod0 : 0 ≤ ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ)) := prod_nonneg (fun t _ => by positivity)
    have hexp : (∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) * ∏ ℓ ∈ Lset l, (1 + 4 / (ℓ : ℝ)) ≤ Real.exp (6 * Sm) := by
      have h1 := prod_one_add_le_exp (PR Y l) (fun t => 2 / (t : ℝ)) (fun t _ => by positivity)
      have h2 := prod_one_add_le_exp (Lset l) (fun ℓ => 4 / (ℓ : ℝ)) (fun ℓ _ => by positivity)
      have s1 : ∑ t ∈ PR Y l, 2 / (t : ℝ) ≤ 2 * Sm := by
        rw [show ∑ t ∈ PR Y l, 2 / (t : ℝ) = 2 * ∑ t ∈ PR Y l, (1 : ℝ) / t by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)]
        have := sum_inv_le_Smert Y (PR Y l) (hPR l)
        linarith
      have s2 : ∑ ℓ ∈ Lset l, 4 / (ℓ : ℝ) ≤ 4 * Sm := by
        rw [show ∑ ℓ ∈ Lset l, 4 / (ℓ : ℝ) = 4 * ∑ ℓ ∈ Lset l, (1 : ℝ) / ℓ by
          rw [mul_sum]; exact sum_congr rfl (fun t _ => by ring)]
        have := sum_inv_le_Smert Y (Lset l) (fun ℓ hℓ => ⟨(mem_Lset.1 hℓ).1, by have := (mem_Lset.1 hℓ).2; omega⟩)
        linarith
      calc (∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) * ∏ ℓ ∈ Lset l, (1 + 4 / (ℓ : ℝ))
          ≤ Real.exp (∑ t ∈ PR Y l, 2 / (t : ℝ)) * Real.exp (∑ ℓ ∈ Lset l, 4 / (ℓ : ℝ)) :=
            mul_le_mul h1 h2 (prod_nonneg (fun ℓ _ => by positivity)) (Real.exp_pos _).le
        _ = Real.exp (∑ t ∈ PR Y l, 2 / (t : ℝ) + ∑ ℓ ∈ Lset l, 4 / (ℓ : ℝ)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp (6 * Sm) := Real.exp_le_exp.2 (by linarith)
    have hK0 : 0 ≤ 48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ)) := by positivity
    calc _ ≤ ∑ g ∈ Dl Y l, thetaR Q g / g * (48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) :=
          sum_le_sum (fun g hg => hinner l hl g hg)
      _ = (∑ g ∈ Dl Y l, thetaR Q g / g) * (48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) := by
          rw [sum_mul]
      _ ≤ (∏ ℓ ∈ Lset l, (1 + 4 / (ℓ : ℝ))) * (48 * Real.log Y / l * R * ∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) :=
          mul_le_mul_of_nonneg_right hθ hK0
      _ = 48 * Real.log Y * R * (1 / l) * ((∏ t ∈ PR Y l, (1 + 2 / (t : ℝ))) * ∏ ℓ ∈ Lset l, (1 + 4 / (ℓ : ℝ))) := by
          first | (field_simp; ring) | field_simp | ring
      _ ≤ 48 * Real.log Y * R * (1 / l) * Real.exp (6 * Sm) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = 48 * Real.log Y * R * Real.exp (6 * Sm) * (1 / l) := by ring
  have hLsum := sum_inv_le_Smert Y (LsY Y) (fun l hl => ⟨(mem_LsY.1 hl).1, (mem_LsY.1 hl).2.2⟩)
  calc _ ≤ ∑ l ∈ LsY Y, 48 * Real.log Y * R * Real.exp (6 * Sm) * (1 / l) := sum_le_sum hg_sum
    _ = 48 * Real.log Y * R * Real.exp (6 * Sm) * ∑ l ∈ LsY Y, (1 : ℝ) / l := by rw [mul_sum]
    _ ≤ 48 * Real.log Y * R * Real.exp (6 * Sm) * Sm :=
        mul_le_mul_of_nonneg_left hLsum (by positivity)
    _ = 48 * Real.log Y * Sm * Real.exp (6 * Sm) * R := by ring

end E3.R.U1
