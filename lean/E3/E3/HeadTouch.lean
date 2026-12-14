import E3.HeadInputs
import E3.NCKCost

/-!
# `TouchWeight` from Brun–Titchmarsh (dyadic blocks)

For `ℓ` prime and `X ≥ 3`: `∑_{p ≤ X, p ≡ 1 (ℓ)} 1/p ≤ C (1 + log log X)/(ℓ − 1)` with
`C = 4(1 + log 3)/log 2`. A prime `p = 1 + kℓ` lies in block `j = ⌊log₂ k⌋`; block `j` has at most
`π(2^{j+1}ℓ; ℓ, 1) ≤ 2^{j+2}ℓ/((ℓ−1)(j+1) log 2)` primes, each with `1/p < 1/(2^j ℓ)`.
-/

namespace E3

open Finset Real

lemma harmonic_real_le (n : ℕ) : ∑ j ∈ range n, (1 : ℝ) / (j + 1) ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  have e : ((harmonic n : ℚ) : ℝ) = ∑ j ∈ range n, (1 : ℝ) / (j + 1) := by
    unfold harmonic; push_cast; refine sum_congr rfl (fun j _ => ?_); rw [one_div]
  rw [← e]; exact h

theorem touchWeight (hBT : BrunTitchmarsh) : TouchWeight := by
  refine ⟨4 * (1 + Real.log 3) / Real.log 2, fun ℓ X hℓ hX => ?_⟩
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  have hℓR : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ2
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set S := (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1) with hS
  set J := Nat.log 2 ⌊X⌋₊ with hJ
  set jf : ℕ → ℕ := fun p => Nat.log 2 (p / ℓ) with hjf
  -- facts about members
  have hmem : ∀ p ∈ S, p.Prime ∧ p % ℓ = 1 ∧ p ≤ ⌊X⌋₊ := by
    intro p hp
    rw [hS, mem_filter, mem_range] at hp
    exact ⟨hp.2.1, hp.2.2, Nat.lt_succ_iff.1 hp.1⟩
  have hk1 : ∀ p ∈ S, 1 ≤ p / ℓ := by
    intro p hp
    obtain ⟨hpp, hpm, -⟩ := hmem p hp
    have h1 := Nat.div_add_mod p ℓ
    rw [hpm] at h1
    by_contra h
    push_neg at h
    have : p / ℓ = 0 := Nat.lt_one_iff.1 h
    rw [this, mul_zero, zero_add] at h1
    exact hpp.one_lt.ne h1
  have hmaps : ∀ p ∈ S, jf p ∈ range (J + 1) := by
    intro p hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (le_trans (Nat.div_le_self _ _) (hmem p hp).2.2)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  -- per-block bound
  have hblock : ∀ j ∈ range (J + 1), ∑ p ∈ S.filter (fun p => jf p = j), (1 : ℝ) / p
      ≤ 4 / (((ℓ : ℝ) - 1) * (j + 1) * Real.log 2) := by
    intro j _
    set Sj := S.filter (fun p => jf p = j)
    have hlow : ∀ p ∈ Sj, (ℓ : ℝ) * 2 ^ j < p := by
      intro p hp
      have hpS := (mem_filter.1 hp).1
      have hj := (mem_filter.1 hp).2
      have h1 : 2 ^ j ≤ p / ℓ := by
        rw [← hj]; exact Nat.pow_log_le_self 2 (by have := hk1 p hpS; omega)
      have h2 := Nat.div_add_mod p ℓ
      rw [(hmem p hpS).2.1] at h2
      have h3 : ℓ * 2 ^ j < p := by
        calc ℓ * 2 ^ j ≤ ℓ * (p / ℓ) := Nat.mul_le_mul_left _ h1
          _ < p := by omega
      exact_mod_cast h3
    have hup : ∀ p ∈ Sj, p ≤ ℓ * 2 ^ (j + 1) := by
      intro p hp
      have hpS := (mem_filter.1 hp).1
      have hj := (mem_filter.1 hp).2
      have h1 : p / ℓ < 2 ^ (j + 1) := by
        rw [← hj]; exact Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 := Nat.div_add_mod p ℓ
      rw [(hmem p hpS).2.1] at h2
      have h3 : ℓ * (p / ℓ) + 1 ≤ ℓ * 2 ^ (j + 1) := by
        have : ℓ * (p / ℓ) + ℓ ≤ ℓ * 2 ^ (j + 1) := by
          rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h1
        omega
      omega
    -- count via Brun–Titchmarsh
    set x : ℝ := (ℓ : ℝ) * 2 ^ (j + 1) with hx
    have hcount : (Sj.card : ℝ) ≤ 2 * x / (Nat.totient ℓ * Real.log (x / ℓ)) := by
      have hsub : Sj ⊆ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1 % ℓ) := by
        intro p hp
        have hpS := (mem_filter.1 hp).1
        simp only [mem_filter, mem_range]
        refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), (hmem p hpS).1, ?_⟩
        · rw [hx]; exact_mod_cast hup p hp
        · rw [(hmem p hpS).2.1, Nat.mod_eq_of_lt hℓ.one_lt]
      have hBT' := hBT ℓ 1 x (by omega) (by
        rw [hx]
        have : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (by omega)
        nlinarith) (Nat.coprime_one_left ℓ)
      calc (Sj.card : ℝ) ≤ _ := by exact_mod_cast Finset.card_le_card hsub
        _ ≤ _ := hBT'
    have htot : (Nat.totient ℓ : ℝ) = (ℓ : ℝ) - 1 := by
      rw [Nat.totient_prime hℓ]; push_cast [Nat.cast_sub hℓ.one_lt.le]; ring
    have hlogx : Real.log (x / ℓ) = (j + 1) * Real.log 2 := by
      rw [hx, mul_div_cancel_left₀ _ (by positivity), Real.log_pow]; push_cast; ring
    rw [htot, hlogx] at hcount
    have hper : ∀ p ∈ Sj, (1 : ℝ) / p ≤ 1 / ((ℓ : ℝ) * 2 ^ j) := fun p hp =>
      one_div_le_one_div_of_le (by positivity) (hlow p hp).le
    calc ∑ p ∈ Sj, (1 : ℝ) / p ≤ (Sj.card : ℝ) * (1 / ((ℓ : ℝ) * 2 ^ j)) :=
          sum_le_card_mul hper (by positivity) le_rfl
      _ ≤ 2 * x / (((ℓ : ℝ) - 1) * ((j + 1) * Real.log 2)) * (1 / ((ℓ : ℝ) * 2 ^ j)) :=
          mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = 4 / (((ℓ : ℝ) - 1) * (j + 1) * Real.log 2) := by
          rw [hx, pow_succ]; field_simp; ring
  have hsum : ∑ j ∈ range (J + 1), ∑ p ∈ S.filter (fun p => jf p = j), (1 : ℝ) / p
      ≤ 4 / (((ℓ : ℝ) - 1) * Real.log 2) * (1 + Real.log (J + 1)) := by
    calc _ ≤ ∑ j ∈ range (J + 1), 4 / (((ℓ : ℝ) - 1) * (j + 1) * Real.log 2) := sum_le_sum hblock
      _ = 4 / (((ℓ : ℝ) - 1) * Real.log 2) * ∑ j ∈ range (J + 1), (1 : ℝ) / (j + 1) := by
          rw [Finset.mul_sum]; refine sum_congr rfl (fun j _ => ?_); field_simp
      _ ≤ 4 / (((ℓ : ℝ) - 1) * Real.log 2) * (1 + Real.log ((J + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left (harmonic_real_le (J + 1)) (by positivity)
      _ = _ := by push_cast; ring
  -- J + 1 ≤ 3 log X
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hJ1 : (J : ℝ) + 1 ≤ 3 * Real.log X := by
    have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h1 : (2 : ℝ) ^ J ≤ X := by
      have := Nat.pow_log_le_self 2 (show ⌊X⌋₊ ≠ 0 by omega)
      have h2 : ((2 ^ J : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by exact_mod_cast this
      push_cast at h2
      exact le_trans h2 (Nat.floor_le hX0.le)
    have h3 : (J : ℝ) * Real.log 2 ≤ Real.log X := by
      have := Real.log_le_log (by positivity) h1
      rwa [Real.log_pow] at this
    have h4 : Real.log 2 ≥ 1 / 2 := by have := Real.log_two_gt_d9; linarith
    have h5 : (J : ℝ) ≤ 2 * Real.log X := by nlinarith
    linarith
  have hlogJ : Real.log ((J : ℝ) + 1) ≤ Real.log 3 + Real.log (Real.log X) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) hJ1
  have hloglog : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  calc _ ≤ 4 / (((ℓ : ℝ) - 1) * Real.log 2) * (1 + Real.log (J + 1)) := hsum
    _ ≤ 4 / (((ℓ : ℝ) - 1) * Real.log 2) * ((1 + Real.log 3) * (1 + Real.log (Real.log X))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith
    _ = 4 * (1 + Real.log 3) / Real.log 2 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
        field_simp

end E3
