import ErdosE0.Uniform
import ErdosE0.Entropy
import ErdosE0.BrunTitchmarsh

/-!
# Survival bound (5): Brun–Titchmarsh reciprocal sums

`bt_reciprocal`: `∑_{p ≤ n, p ≡ 1 (a)} 1/p ≤ (1 + (2/log 2)(1 + log(log₂ n + 1)))/φ(a)`, by dyadic
blocks `(2^k a, 2^{k+1} a]` and Brun–Titchmarsh (the range `p ≤ 2a` contributes `≤ 1/a`).
-/

namespace Erdos10.E0

open Finset

theorem harmonic_sum_le (n : ℕ) : ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k ≤ 1 + Real.log n := by
  have h := harmonic_le_one_add_log n
  rw [harmonic_eq_sum_Icc] at h
  push_cast at h
  simpa [one_div] using h

/-- **Reciprocal sum over a progression**, from Brun–Titchmarsh. -/
theorem bt_reciprocal (hBT : BrunTitchmarsh) (a : ℕ) (ha : 1 ≤ a) (n : ℕ) :
    ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≡ 1 [MOD a]), (1 : ℝ) / p ≤
      (1 + 2 / Real.log 2 * (1 + Real.log (Nat.log 2 n))) / (Nat.totient a : ℝ) := by
  classical
  set Pa := (Nat.primesLE n).filter (fun p => p ≡ 1 [MOD a])
  set kmax := Nat.log 2 n
  have hφ : (0 : ℝ) < Nat.totient a := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hφa : (Nat.totient a : ℝ) ≤ a := by exact_mod_cast Nat.totient_le a
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- the dyadic index of p
  set kOf : ℕ → ℕ := fun p => Nat.log 2 ((p - 1) / a)
  have hfacts : ∀ p ∈ Pa, p.Prime ∧ a ∣ p - 1 ∧ 1 ≤ (p - 1) / a ∧ 2 ^ kOf p * a < p ∧
      p ≤ 2 ^ (kOf p + 1) * a ∧ kOf p ≤ kmax := by
    intro p hp
    obtain ⟨hpn, hmod⟩ := Finset.mem_filter.1 hp
    obtain ⟨hple, hpp⟩ := Nat.mem_primesLE.1 hpn
    have h1p : 1 ≤ p := hpp.one_lt.le
    have hdvd : a ∣ p - 1 := (Nat.modEq_iff_dvd' h1p).1 hmod.symm
    obtain ⟨m, hm⟩ := hdvd
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, mul_zero] at hm; have := hpp.two_le; omega
      · exact h
    have hmdiv : (p - 1) / a = m := by rw [hm, Nat.mul_div_cancel_left _ (by omega)]
    have hk1 : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hk2 : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
    refine ⟨hpp, ⟨m, hm⟩, by rw [hmdiv]; exact hm1, ?_, ?_, ?_⟩
    · simp only [kOf, hmdiv]
      have : 2 ^ Nat.log 2 m * a ≤ m * a := Nat.mul_le_mul_right a hk1
      have : m * a = p - 1 := by rw [hm]; ring
      omega
    · simp only [kOf, hmdiv]
      have : m * a < 2 ^ (Nat.log 2 m + 1) * a := Nat.mul_lt_mul_of_pos_right hk2 (by omega)
      have : m * a = p - 1 := by rw [hm]; ring
      omega
    · simp only [kOf, hmdiv]
      apply Nat.log_mono_right
      have : m ≤ m * a := Nat.le_mul_of_pos_right m (by omega)
      have : m * a = p - 1 := by rw [hm]; ring
      omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := kOf) (t := Finset.range (kmax + 1))
    (fun p hp => Finset.mem_range.2 (Nat.lt_succ_of_le (hfacts p hp).2.2.2.2.2))]
  rw [Finset.sum_range_succ', add_comm]
  -- k = 0
  have hk0 : ∑ p ∈ Pa.filter (fun p => kOf p = 0), (1 : ℝ) / p ≤ 1 / (Nat.totient a : ℝ) := by
    have hsub : Pa.filter (fun p => kOf p = 0) ⊆ {a + 1} := by
      intro p hp
      obtain ⟨hpP, hk⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, ⟨m, hm⟩, hm1, h1, h2, -⟩ := hfacts p hpP
      rw [hk] at h1 h2
      simp only [pow_zero, one_mul, zero_add, pow_one] at h1 h2
      rw [Finset.mem_singleton]
      have hm2 : m < 2 := by
        by_contra h; push_neg at h
        have : a * 2 ≤ a * m := Nat.mul_le_mul_left a h
        omega
      interval_cases m <;> omega
    calc ∑ p ∈ Pa.filter (fun p => kOf p = 0), (1 : ℝ) / p ≤ ∑ p ∈ ({a + 1} : Finset ℕ), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / ((a + 1 : ℕ) : ℝ) := Finset.sum_singleton _ _
      _ ≤ 1 / (Nat.totient a : ℝ) := by
          apply one_div_le_one_div_of_le hφ; push_cast; linarith
  -- k ≥ 1
  have hk : ∀ k ∈ Finset.range kmax, ∑ p ∈ Pa.filter (fun p => kOf p = k + 1), (1 : ℝ) / p ≤
      2 / (Real.log 2 * (Nat.totient a : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
    intro k _
    set x0 : ℝ := ((2 ^ (k + 1) * a : ℕ) : ℝ)
    have hx0 : (0 : ℝ) < x0 := by simp only [x0]; positivity
    have hsub : Pa.filter (fun p => kOf p = k + 1) ⊆ (Finset.range (⌊x0 + x0⌋₊ + 1)).filter
        (fun p : ℕ => p.Prime ∧ x0 < (p : ℝ) ∧ p ≡ 1 [MOD a]) := by
      intro p hp
      obtain ⟨hpP, hkp⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, -, -, h1, h2, -⟩ := hfacts p hpP
      rw [hkp] at h1 h2
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor ?_)), hpp, ?_,
        (Finset.mem_filter.1 hpP).2⟩
      · simp only [x0]; push_cast
        have : (p : ℝ) ≤ ((2 ^ (k + 1 + 1) * a : ℕ) : ℝ) := by exact_mod_cast h2
        push_cast at this; rw [pow_succ] at this; linarith
      · simp only [x0]; exact_mod_cast h1
    have hcard := (Finset.card_le_card hsub)
    have hBT1 := hBT x0 x0 a 1 ha (Nat.coprime_one_left a) hx0.le (by
      simp only [x0]; push_cast
      have : (2 : ℝ) ≤ 2 ^ (k + 1) := by
        calc (2 : ℝ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (k + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith)
    have hratio : x0 / a = 2 ^ (k + 1) := by simp only [x0]; push_cast; field_simp
    rw [hratio, Real.log_pow] at hBT1
    have hcardR : ((Pa.filter (fun p => kOf p = k + 1)).card : ℝ) ≤
        2 * x0 / ((Nat.totient a : ℝ) * ((k + 1 : ℕ) * Real.log 2)) := by
      have hc' : ((Pa.filter (fun p => kOf p = k + 1)).card : ℝ) ≤
          (((Finset.range (⌊x0 + x0⌋₊ + 1)).filter
            (fun p : ℕ => p.Prime ∧ x0 < (p : ℝ) ∧ p ≡ 1 [MOD a])).card : ℝ) := by exact_mod_cast hcard
      refine hc'.trans ?_
      push_cast at hBT1 ⊢
      exact hBT1
    calc ∑ p ∈ Pa.filter (fun p => kOf p = k + 1), (1 : ℝ) / p
        ≤ ∑ p ∈ Pa.filter (fun p => kOf p = k + 1), (1 : ℝ) / x0 := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hpP, hkp⟩ := Finset.mem_filter.1 hp
          have h1 := (hfacts p hpP).2.2.2.1
          rw [hkp] at h1
          apply one_div_le_one_div_of_le hx0
          simp only [x0]; exact_mod_cast h1.le
      _ = ((Pa.filter (fun p => kOf p = k + 1)).card : ℝ) / x0 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (2 * x0 / ((Nat.totient a : ℝ) * ((k + 1 : ℕ) * Real.log 2))) / x0 :=
          div_le_div_of_nonneg_right hcardR hx0.le
      _ = 2 / (Real.log 2 * (Nat.totient a : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) := by
          field_simp
  calc ∑ p ∈ Pa.filter (fun p => kOf p = 0), (1 : ℝ) / p +
        ∑ k ∈ Finset.range kmax, ∑ p ∈ Pa.filter (fun p => kOf p = k + 1), (1 : ℝ) / p
      ≤ 1 / (Nat.totient a : ℝ) + ∑ k ∈ Finset.range kmax,
          2 / (Real.log 2 * (Nat.totient a : ℝ)) * (1 / ((k + 1 : ℕ) : ℝ)) :=
        add_le_add hk0 (Finset.sum_le_sum hk)
    _ = 1 / (Nat.totient a : ℝ) + 2 / (Real.log 2 * (Nat.totient a : ℝ)) *
          ∑ k ∈ Finset.Icc 1 kmax, (1 : ℝ) / k := by
        rw [← Finset.mul_sum]
        congr 2
        rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (f := fun k : ℕ => (1 : ℝ) / k) 0 kmax 1]
        simp only [zero_add]
        rw [show Finset.Ico 1 (kmax + 1) = Finset.Icc 1 kmax from rfl]
    _ ≤ 1 / (Nat.totient a : ℝ) + 2 / (Real.log 2 * (Nat.totient a : ℝ)) * (1 + Real.log kmax) := by
        gcongr
        exact harmonic_sum_le kmax
    _ = (1 + 2 / Real.log 2 * (1 + Real.log kmax)) / (Nat.totient a : ℝ) := by
        field_simp

end Erdos10.E0

namespace Erdos10.E0

open Finset

theorem totient_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    Nat.totient (∏ q ∈ T, q) = ∏ q ∈ T, (q - 1) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hap := hT a (Finset.mem_insert_self _ _)
    have hcop : Nat.Coprime a (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hap (hT q (Finset.mem_insert_of_mem hq))).2 (fun h => ha (h ▸ hq))
    rw [Nat.totient_mul hcop, Nat.totient_prime hap, ih (fun q hq => hT q (Finset.mem_insert_of_mem hq))]

/-- Tail `∑_{n > Q} n^{-5/4} ≤ 4 Q^{-1/4}`. -/
theorem tail_rpow_five_fourths (Q : ℕ) (hQ : 1 ≤ Q) (S : Finset ℕ) (hS : ∀ n ∈ S, Q < n) :
    ∑ n ∈ S, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 * (Q : ℝ) ^ (-(1 / 4 : ℝ)) := by
  apply tail_finset (fun n => (n : ℝ) ^ (-(5 / 4 : ℝ))) (fun n => 4 * (n : ℝ) ^ (-(1 / 4 : ℝ))) Q
    (fun n => by positivity) (fun n => by positivity) _ S hS
  intro n hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hQ.trans hn
  have hn0 : (0 : ℝ) < n := by linarith
  set a := (n : ℝ) ^ (1 / 4 : ℝ)
  set b := ((n + 1 : ℕ) : ℝ) ^ (1 / 4 : ℝ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  have ha4 : a ^ 4 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hb4 : b ^ 4 = n + 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; norm_num
  have hab : a ≤ b := Real.rpow_le_rpow hn0.le (by push_cast; linarith) (by norm_num)
  have e1 : (n : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / a := by rw [Real.rpow_neg hn0.le, inv_eq_one_div]
  have e2 : ((n + 1 : ℕ) : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / b := by
    rw [Real.rpow_neg (by positivity), inv_eq_one_div]
  have e3 : ((n + 1 : ℕ) : ℝ) ^ (-(5 / 4 : ℝ)) = 1 / b ^ 5 := by
    rw [Real.rpow_neg (by positivity), show (5 / 4 : ℝ) = (1 / 4) * (5 : ℕ) by norm_num,
      Real.rpow_mul (by positivity), Real.rpow_natCast, inv_eq_one_div]
  rw [e1, e2, e3]
  -- b − a ≥ 1/(4 b³)
  have hdiff : (b - a) * (b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3) = 1 := by nlinarith [ha4, hb4]
  have hsum_le : b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 ≤ 4 * b ^ 3 := by nlinarith [mul_pos ha hb]
  have hba : 1 / (4 * b ^ 3) ≤ b - a := by
    rw [div_le_iff₀ (by positivity)]
    have hpos : 0 < b ^ 3 + b ^ 2 * a + b * a ^ 2 + a ^ 3 := by positivity
    nlinarith
  rw [show 4 * (1 / a) - 4 * (1 / b) = 4 * (b - a) / (a * b) by field_simp]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : a * b ≤ b ^ 2 := by nlinarith
  calc 1 * (a * b) ≤ b ^ 2 := by linarith
    _ = 4 * (1 / (4 * b ^ 3)) * b ^ 5 := by field_simp
    _ ≤ 4 * (b - a) * b ^ 5 := by gcongr

/-- **`∑_{p ≤ n} θ(p − 1)/p ≤ e^{16} β(n)`** (Brun–Titchmarsh + the expansion `θ = ∑_{a ∣ ·} g(a)`). -/
theorem theta_sum_bound (hBT : BrunTitchmarsh) (Q : ℕ) (hQ : 16 ≤ Q) (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Avoid.theta Q (p - 1) / p ≤
      Real.exp 16 * (1 + 2 / Real.log 2 * (1 + Real.log (Nat.log 2 n))) := by
  classical
  set β := 1 + 2 / Real.log 2 * (1 + Real.log (Nat.log 2 n))
  set L := (Nat.primesLE n).filter (Q < ·)
  set g : ℕ → ℝ := fun q => thetaP Q q - 1
  have hg0 : ∀ q ∈ L, 0 ≤ g q := by
    intro q hq
    have hQq := (Finset.mem_filter.1 hq).2
    simp only [g, thetaP, if_pos hQq]
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
    have h1 : (q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by
      exact_mod_cast (show 1 < q by omega)) (by norm_num)
    have h0 : 0 ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rw [sub_nonneg, one_le_inv₀ (by linarith)]; linarith
  -- expansion of θ(p−1)
  have hexp : ∀ p ∈ Nat.primesLE n, Avoid.theta Q (p - 1) =
      ∑ T ∈ L.powerset, if (∀ q ∈ T, q ∣ p - 1) then ∏ q ∈ T, g q else 0 := by
    intro p hp
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
    have hp1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
    have hpf : (p - 1).primeFactors.filter (Q < ·) = L.filter (· ∣ p - 1) := by
      ext q
      simp only [Finset.mem_filter, Nat.mem_primeFactors, L, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨hq, hqd, -⟩, hQq⟩
        exact ⟨⟨⟨(Nat.le_of_dvd (by omega) hqd).trans (by omega), hq⟩, hQq⟩, hqd⟩
      · rintro ⟨⟨⟨-, hq⟩, hQq⟩, hqd⟩
        exact ⟨⟨hq, hqd, hp1⟩, hQq⟩
    unfold Avoid.theta
    rw [hpf]
    have : ∀ q ∈ L.filter (· ∣ p - 1), (1 - (q : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ = 1 + g q := by
      intro q hq
      simp only [g, thetaP, if_pos (Finset.mem_filter.1 (Finset.mem_filter.1 hq).1).2]; ring
    rw [Finset.prod_congr rfl this, Finset.prod_one_add]
    have hps : (L.filter (· ∣ p - 1)).powerset = L.powerset.filter (fun T => ∀ q ∈ T, q ∣ p - 1) := by
      ext T
      simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro h; exact ⟨fun q hq => (Finset.mem_filter.1 (h hq)).1, fun q hq => (Finset.mem_filter.1 (h hq)).2⟩
      · rintro ⟨h1, h2⟩ q hq; exact Finset.mem_filter.2 ⟨h1 hq, h2 q hq⟩
    rw [hps, Finset.sum_filter]
  -- swap and apply BT
  have hswap : ∑ p ∈ Nat.primesLE n, Avoid.theta Q (p - 1) / p =
      ∑ T ∈ L.powerset, (∏ q ∈ T, g q) *
        ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≡ 1 [MOD ∏ q ∈ T, q]), (1 : ℝ) / p := by
    rw [Finset.sum_congr rfl (fun p hp => by rw [hexp p hp])]
    simp_rw [Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T hT => ?_
    rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨hpn, hpp⟩ := Nat.mem_primesLE.1 hp
    have hTp : ∀ q ∈ T, q.Prime := fun q hq =>
      Nat.prime_of_mem_primesLE (Finset.mem_filter.1 (Finset.mem_powerset.1 hT hq)).1
    have hiff : (∀ q ∈ T, q ∣ p - 1) ↔ p ≡ 1 [MOD ∏ q ∈ T, q] := by
      rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hpp.one_lt.le]
      constructor
      · intro h; exact Finset.prod_primes_dvd _ (fun q hq => (hTp q hq).prime) h
      · intro h q hq; exact (Finset.dvd_prod_of_mem _ hq).trans h
    by_cases h : ∀ q ∈ T, q ∣ p - 1
    · rw [if_pos h, if_pos (hiff.1 h)]; ring
    · rw [if_neg h, if_neg (fun h' => h (hiff.2 h'))]; simp
  rw [hswap]
  have hbt : ∀ T ∈ L.powerset, (∏ q ∈ T, g q) *
      ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≡ 1 [MOD ∏ q ∈ T, q]), (1 : ℝ) / p ≤
      β * ∏ q ∈ T, (g q / (q - 1 : ℝ)) := by
    intro T hT
    have hTL := Finset.mem_powerset.1 hT
    have hTp : ∀ q ∈ T, q.Prime := fun q hq => Nat.prime_of_mem_primesLE (Finset.mem_filter.1 (hTL hq)).1
    have hpos : 1 ≤ ∏ q ∈ T, q := Finset.one_le_prod' (fun q hq => (hTp q hq).one_lt.le)
    have h1 := bt_reciprocal hBT (∏ q ∈ T, q) hpos n
    rw [totient_prod_primes T hTp] at h1
    have hgT : 0 ≤ ∏ q ∈ T, g q := Finset.prod_nonneg fun q hq => hg0 q (hTL hq)
    have hφ : ((∏ q ∈ T, (q - 1) : ℕ) : ℝ) = ∏ q ∈ T, ((q : ℝ) - 1) := by
      push_cast
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Nat.cast_sub (hTp q hq).one_lt.le]; simp
    rw [hφ] at h1
    calc (∏ q ∈ T, g q) * ∑ p ∈ (Nat.primesLE n).filter (fun p => p ≡ 1 [MOD ∏ q ∈ T, q]), (1 : ℝ) / p
        ≤ (∏ q ∈ T, g q) * (β / ∏ q ∈ T, ((q : ℝ) - 1)) := mul_le_mul_of_nonneg_left h1 hgT
      _ = β * ∏ q ∈ T, (g q / (q - 1 : ℝ)) := by rw [Finset.prod_div_distrib]; ring
  refine (Finset.sum_le_sum hbt).trans ?_
  rw [← Finset.mul_sum, ← Finset.prod_one_add, mul_comm]
  have hβ : 0 ≤ β := by
    have : 0 ≤ Real.log (Nat.log 2 n) := Real.log_natCast_nonneg _
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  apply mul_le_mul_of_nonneg_right _ hβ
  -- the Euler product is ≤ e^16
  have hfac : ∀ q ∈ L, 1 + g q / (q - 1 : ℝ) ≤ Real.exp (4 * (q : ℝ) ^ (-(5 / 4 : ℝ))) := by
    intro q hq
    have hQq := (Finset.mem_filter.1 hq).2
    have hq16 : (16 : ℝ) ≤ q := by exact_mod_cast (show 16 ≤ q by omega)
    have hq0 : (0 : ℝ) < q := by linarith
    set u := (q : ℝ) ^ (-(1 / 4 : ℝ))
    have hu0 : 0 < u := by positivity
    have hu : u ≤ 1 / 2 := by
      simp only [u]
      rw [Real.rpow_neg hq0.le, show (1 / 2 : ℝ) = (16 ^ (1 / 4 : ℝ))⁻¹ by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hq16 (by norm_num))
    have hgq : g q = u / (1 - u) := by
      have : g q = (1 - u)⁻¹ - 1 := by simp only [g, thetaP, if_pos hQq, u]
      rw [this]
      have : 1 - u ≠ 0 := by linarith
      field_simp
      ring
    have hg2 : g q ≤ 2 * u := by rw [hgq, div_le_iff₀ (by linarith)]; nlinarith
    have hq1 : 1 / ((q : ℝ) - 1) ≤ 2 / q := by
      rw [div_le_div_iff₀ (by linarith) hq0]; linarith
    have hu5 : u / q = (q : ℝ) ^ (-(5 / 4 : ℝ)) := by
      simp only [u]
      rw [show (-(5 / 4 : ℝ)) = -(1 / 4) + -1 by norm_num, Real.rpow_add hq0, Real.rpow_neg_one]; ring
    have hle : g q / (q - 1 : ℝ) ≤ 4 * (q : ℝ) ^ (-(5 / 4 : ℝ)) := by
      rw [← hu5]
      calc g q / (q - 1 : ℝ) = g q * (1 / ((q : ℝ) - 1)) := by ring
        _ ≤ (2 * u) * (2 / q) := mul_le_mul hg2 hq1 (div_nonneg zero_le_one (by linarith)) (by positivity)
        _ = 4 * (u / q) := by ring
    linarith [Real.add_one_le_exp (4 * (q : ℝ) ^ (-(5 / 4 : ℝ)))]
  calc ∏ q ∈ L, (1 + g q / (q - 1 : ℝ)) ≤ ∏ q ∈ L, Real.exp (4 * (q : ℝ) ^ (-(5 / 4 : ℝ))) := by
        apply Finset.prod_le_prod₀
        · intro q hq
          have : (1 : ℝ) ≤ q - 1 := by
            have := (Finset.mem_filter.1 hq).2
            have : (17 : ℝ) ≤ q := by exact_mod_cast (show 17 ≤ q by omega)
            linarith
          exact add_nonneg zero_le_one (div_nonneg (hg0 q hq) (by linarith))
        · exact hfac
    _ = Real.exp (4 * ∑ q ∈ L, (q : ℝ) ^ (-(5 / 4 : ℝ))) := by
        rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp 16 := by
        apply Real.exp_le_exp.2
        have := tail_rpow_five_fourths Q (by omega) L (fun q hq => (Finset.mem_filter.1 hq).2)
        have hQ14 : (Q : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ Q by omega)) (by norm_num)
        nlinarith

end Erdos10.E0
