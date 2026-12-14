import E3.HeadLowerBounds

/-!
# Theorem 10.20: `OneStepLower K` (the lower half of the one-step recurrence)

`oneStepLower : Bound5 → AtomLemma → BGKPrime → Mertens2 → TouchWeight → NewPrimeExclusion →
  ∃ K₁, ∀ K ≥ K₁, Even K → OneStepLower K`.
-/

namespace E3

open Finset Real

/-- (C) Few large primes divide `d ≤ z`: `|I| log Y ≤ log z`. -/
lemma card_Ival_le (Y z : ℝ) (hY : 1 < Y) (d : ℕ) (hd : 1 ≤ d) (hdz : (d : ℝ) ≤ z) :
    ((d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ))).card : ℝ) * Real.log Y ≤ Real.log z := by
  set I := d.primeFactors.filter (fun ℓ : ℕ => Y < (ℓ : ℝ))
  have hprod : ∏ ℓ ∈ I, ℓ ∣ d :=
    Finset.prod_primes_dvd _ (fun ℓ hℓ => (Nat.prime_of_mem_primeFactors (mem_filter.1 hℓ).1).prime)
      (fun ℓ hℓ => Nat.dvd_of_mem_primeFactors (mem_filter.1 hℓ).1)
  have hle : (∏ ℓ ∈ I, (ℓ : ℝ)) ≤ d := by
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.le_of_dvd (by omega) hprod)
    rwa [Nat.cast_prod] at h
  have hge : Y ^ I.card ≤ ∏ ℓ ∈ I, (ℓ : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun ℓ hℓ => (mem_filter.1 hℓ).2.le)
  have hY0 : 0 < Y := by linarith
  have h1 : Y ^ I.card ≤ z := le_trans (le_trans hge hle) hdz
  have h2 := Real.log_le_log (by positivity) h1
  rwa [Real.log_pow] at h2

/-- (E) The product over the good primes. -/
lemma prod_good_ge (Qg : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) (m : ℕ) (hm : 2 ≤ m)
    (hQ : ∀ q ∈ Qg, m ≤ q ∧ 1 / (q : ℝ) + C / (q : ℝ) ^ 2 ≤ 1) :
    Vprod Qg * (1 - 2 * C / ((m : ℝ) - 1)) ≤ ∏ q ∈ Qg, (1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2)) := by
  have hq2 : ∀ q ∈ Qg, (2 : ℝ) ≤ q := fun q hq => by exact_mod_cast le_trans hm (hQ q hq).1
  set x : ℕ → ℝ := fun q => C / ((q : ℝ) * ((q : ℝ) - 1)) with hx
  have hfac : ∀ q ∈ Qg, 1 - (1 / (q : ℝ) + C / (q : ℝ) ^ 2) = (1 - 1 / (q : ℝ)) * (1 - x q) := by
    intro q hq
    have h2 := hq2 q hq
    have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
    have hq0 : (q : ℝ) ≠ 0 := by linarith
    rw [hx]; field_simp; ring
  have hx01 : ∀ q ∈ Qg, 0 ≤ x q ∧ x q ≤ 1 := by
    intro q hq
    have h2 := hq2 q hq
    refine ⟨by rw [hx]; apply div_nonneg hC; nlinarith, ?_⟩
    have h1 := (hQ q hq).2
    have hf := hfac q hq
    have hpos : 0 < 1 - 1 / (q : ℝ) := by
      have : 1 / (q : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h2
      linarith
    have h3 : 0 ≤ (1 - 1 / (q : ℝ)) * (1 - x q) := by rw [← hf]; linarith
    have h4 : 0 ≤ 1 - x q := (mul_nonneg_iff_of_pos_left hpos).1 h3
    linarith
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib]
  have hV0 : 0 ≤ Vprod Qg := Vprod_nonneg Qg (fun q hq => le_trans (by norm_num) (le_trans hm (hQ q hq).1))
  have hW : 1 - ∑ q ∈ Qg, x q ≤ ∏ q ∈ Qg, (1 - x q) := by
    rw [← bonf_one]; exact bonf_le_prod Qg x hx01 1 (by decide)
  have hsum : ∑ q ∈ Qg, x q ≤ 2 * C / ((m : ℝ) - 1) := by
    have h1 : ∀ q ∈ Qg, x q ≤ 2 * C * (1 / (q : ℝ) ^ 2) := by
      intro q hq
      have h2 := hq2 q hq
      rw [hx]
      rw [div_le_iff₀ (by nlinarith)]
      have : (q : ℝ) ^ 2 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) := by nlinarith
      have hq0 : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
      rw [show 2 * C * (1 / (q : ℝ) ^ 2) * ((q : ℝ) * ((q : ℝ) - 1)) = C * (2 * ((q : ℝ) * ((q : ℝ) - 1)) / (q : ℝ) ^ 2) by
        field_simp]
      have : 1 ≤ 2 * ((q : ℝ) * ((q : ℝ) - 1)) / (q : ℝ) ^ 2 := by rw [le_div_iff₀ hq0]; linarith
      nlinarith
    calc ∑ q ∈ Qg, x q ≤ ∑ q ∈ Qg, 2 * C * (1 / (q : ℝ) ^ 2) := sum_le_sum h1
      _ = 2 * C * ∑ q ∈ Qg, 1 / (q : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * C * (1 / ((m : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le Qg m hm (fun q hq => (hQ q hq).1)) (by positivity)
      _ = 2 * C / ((m : ℝ) - 1) := by ring
  have : Vprod Qg = ∏ q ∈ Qg, (1 - 1 / (q : ℝ)) := rfl
  rw [← this]
  have h3 : 1 - 2 * C / ((m : ℝ) - 1) ≤ ∏ q ∈ Qg, (1 - x q) := by linarith
  exact mul_le_mul_of_nonneg_left h3 hV0

lemma Vprod_anti {S T : Finset ℕ} (h : S ⊆ T) (hT : ∀ p ∈ T, 1 ≤ p) : Vprod T ≤ Vprod S := by
  unfold Vprod
  rw [← Finset.prod_sdiff h]
  have h1 : ∏ p ∈ T \ S, (1 - 1 / (p : ℝ)) ≤ 1 := Vprod_le_one _ (fun p hp => hT p (mem_sdiff.1 hp).1)
  have h2 : 0 ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := Vprod_nonneg _ (fun p hp => hT p (h hp))
  nlinarith

end E3
