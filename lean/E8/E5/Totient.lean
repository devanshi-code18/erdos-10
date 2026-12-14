import Mathlib

/-!
# A lower bound for Euler's totient: `φ(n) ≥ c_ε n^{1-ε}`

Self-contained (Mathlib only), for reuse. Proof: `φ(n) = n ∏_{p | n} (1 - 1/p)`; each factor is
`≥ 1/2`, and `≥ p^{-ε}` once `p ≥ 2^{1/ε}`; at most `⌈2^{1/ε}⌉` primes are smaller; and
`∏_{p | n} p ≤ n`.
-/

open Finset Real

namespace Erdos10.Totient

lemma prod_rpow' {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    ∏ i ∈ s, f i ^ r = (∏ i ∈ s, f i) ^ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha, ih (fun i hi => hf i (mem_insert_of_mem hi)),
      Real.mul_rpow (hf a (mem_insert_self a s)) (prod_nonneg (fun i hi => hf i (mem_insert_of_mem hi)))]

/-- **Totient lower bound.** `φ(n) ≥ c_ε n^{1-ε}`. -/
theorem totient_ge (ε : ℝ) (hε : 0 < ε) :
    ∃ c > 0, ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - ε) ≤ Nat.totient n := by
  set P := ⌈(2 : ℝ) ^ (1 / ε)⌉₊
  refine ⟨(1 / 2) ^ P, by positivity, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hprime : ∀ p ∈ n.primeFactors, (2 : ℝ) ≤ p := fun p hp =>
    by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
  -- φ(n) = n ∏ (1 - 1/p)
  have hphi : (Nat.totient n : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    have h := Nat.totient_mul_prod_primeFactors n
    have hP : (∏ p ∈ n.primeFactors, (p : ℝ)) ≠ 0 :=
      prod_ne_zero_iff.2 (fun p hp => by have := hprime p hp; positivity)
    have h' : (Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ) =
        n * ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      have := congrArg (fun x : ℕ => (x : ℝ)) h
      simp only [Nat.cast_mul, Nat.cast_prod] at this
      rw [this]
      congr 1
      refine prod_congr rfl (fun p hp => ?_)
      rw [Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le]; simp
    have : ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) =
        (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) / ∏ p ∈ n.primeFactors, (p : ℝ) := by
      rw [← prod_div_distrib]
      refine prod_congr rfl (fun p hp => ?_)
      have := hprime p hp; field_simp
    rw [this, ← mul_div_assoc, ← h', mul_div_assoc, div_self hP, mul_one]
  -- each factor: `1 - 1/p ≥ 1/2`, and `≥ p^{-ε}` for `p ≥ P`
  have hfac1 : ∀ p ∈ n.primeFactors, (1 / 2 : ℝ) ≤ 1 - 1 / p := by
    intro p hp; have := hprime p hp
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hfac2 : ∀ p ∈ n.primeFactors, (P : ℝ) ≤ p → (p : ℝ) ^ (-ε) ≤ 1 - 1 / p := by
    intro p hp hpP
    have h2P : (2 : ℝ) ^ (1 / ε) ≤ p := (Nat.le_ceil _).trans hpP
    have : (p : ℝ) ^ (-ε) ≤ ((2 : ℝ) ^ (1 / ε)) ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) h2P (by linarith)
    rw [← Real.rpow_mul (by norm_num), show 1 / ε * -ε = -1 by field_simp] at this
    rw [Real.rpow_neg_one] at this
    linarith [hfac1 p hp]
  have hpow_le1 : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (-ε) ≤ 1 := by
    intro p hp
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hprime p hp]) (by linarith)
  -- product bound
  have hsmall : (n.primeFactors.filter (fun p => p < P)).card ≤ P := by
    calc (n.primeFactors.filter (fun p => p < P)).card ≤ (range P).card := by
          apply card_le_card
          intro p hp
          simp only [mem_filter] at hp
          simp only [mem_range]; exact hp.2
      _ = P := card_range P
  have hprod : (1 / 2 : ℝ) ^ P * ∏ p ∈ n.primeFactors, (p : ℝ) ^ (-ε) ≤
      ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P) (f := fun p => 1 - 1 / (p : ℝ)),
      ← prod_filter_mul_prod_filter_not n.primeFactors (fun p => p < P) (f := fun p => (p : ℝ) ^ (-ε))]
    have hA : (1 / 2 : ℝ) ^ P ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < P), (1 - 1 / (p : ℝ)) := by
      calc (1 / 2 : ℝ) ^ P ≤ (1 / 2 : ℝ) ^ (n.primeFactors.filter (fun p => p < P)).card :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall
        _ = ∏ p ∈ n.primeFactors.filter (fun p => p < P), (1 / 2 : ℝ) := by rw [prod_const]
        _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) (fun p hp => hfac1 p (mem_filter.1 hp).1)
    have hB1 : ∏ p ∈ n.primeFactors.filter (fun p => p < P), (p : ℝ) ^ (-ε) ≤ 1 :=
      prod_le_one₀ (fun _ _ => by positivity) (fun p hp => hpow_le1 p (mem_filter.1 hp).1)
    have hC : ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ (-ε) ≤
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (1 - 1 / (p : ℝ)) :=
      prod_le_prod₀ (fun _ _ => by positivity)
        (fun p hp => hfac2 p (mem_filter.1 hp).1 (by exact_mod_cast not_lt.1 (mem_filter.1 hp).2))
    have hCpos : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ (-ε) :=
      prod_nonneg (fun _ _ => by positivity)
    have hApos : 0 ≤ ∏ p ∈ n.primeFactors.filter (fun p => p < P), (p : ℝ) ^ (-ε) :=
      prod_nonneg (fun _ _ => by positivity)
    calc (1 / 2 : ℝ) ^ P * ((∏ p ∈ n.primeFactors.filter (fun p => p < P), (p : ℝ) ^ (-ε)) *
          ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ (-ε))
        ≤ (1 / 2 : ℝ) ^ P * (1 * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ (-ε)) := by
          gcongr
      _ = (1 / 2 : ℝ) ^ P * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p < P), (p : ℝ) ^ (-ε) := by ring
      _ ≤ _ := mul_le_mul hA hC hCpos (prod_nonneg (fun p hp => by linarith [hfac1 p (mem_filter.1 hp).1]))
  -- `∏ p^{-ε} = (∏ p)^{-ε} ≥ n^{-ε}`
  have hrad : (n : ℝ) ^ (-ε) ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (-ε) := by
    rw [prod_rpow' _ _ (fun p hp => by linarith [hprime p hp])]
    have hle : (∏ p ∈ n.primeFactors, (p : ℝ)) ≤ n := by
      have h := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
      rw [← Nat.cast_prod]; exact_mod_cast h
    have hpos : 0 < ∏ p ∈ n.primeFactors, (p : ℝ) := prod_pos (fun p hp => by linarith [hprime p hp])
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)
  rw [hphi]
  calc (1 / 2 : ℝ) ^ P * (n : ℝ) ^ (1 - ε) = n * ((1 / 2 : ℝ) ^ P * (n : ℝ) ^ (-ε)) := by
        rw [Real.rpow_sub hn0, Real.rpow_one, Real.rpow_neg hn0.le]; field_simp
    _ ≤ n * ((1 / 2 : ℝ) ^ P * ∏ p ∈ n.primeFactors, (p : ℝ) ^ (-ε)) := by gcongr
    _ ≤ n * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by gcongr

end Erdos10.Totient
