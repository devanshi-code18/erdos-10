import E1.FixedLocalInterface
import E7.ShortAP

/-!
# E7 / Theorem 8.3 (`thm:fixed-local`), E1 interface conjunct 1 (unconditional lower bound)

Proves the first conjunct of `Erdos10.E1.FixedLocal83Interface` (E1's interface, vendored
unchanged): for `k ≥ 2` and `ε > 0`, eventually `π_cov(k) − ε ≤ |F_k(X)|/(X/2)`.

Proof (paper 8.3(a), v29 wording): pick a finite head `Q` whose covering probability is within
`ε/2` of `π_cov(k)`. A sum of `j ≥ 1` powers of two is congruent modulo `P_Q` to a sum of exactly
`k` powers (`exists_k_shift`, by `2^c ≡ 2^{c'} + 2^{c'}`, `c' ≡ c − 1 mod ord`), so for `n` in a
covered class every representation `n = p + Σ 2^{a_i}` has `p ∈ Q` or uses no power. Those
exceptions are primes or `q + (≤ k powers)` with `q ∈ Q`, `O(X/log X + (log X)^k) = o(X)`. The
covered odd classes modulo `2P_Q` give the density.
Tier T1 (kernel, given E1's definitions).
-/

open Finset Filter Real

namespace E7.FixedLocal

open Erdos10.Variance

lemma ordTwo_pos (P : ℕ) (hP : Odd P) : 0 < ordTwo P := by
  unfold ordTwo
  haveI : NeZero P := ⟨by rintro rfl; simp at hP⟩
  have hu : IsUnit (2 : ZMod P) := by
    have : IsUnit ((2 : ℕ) : ZMod P) := (ZMod.isUnit_iff_coprime 2 P).mpr ((Nat.coprime_two_left).mpr hP)
    simpa using this
  obtain ⟨u, hu⟩ := hu
  rw [← hu, orderOf_units]
  exact orderOf_pos u

/-- a sum of `j ≥ 1` powers of two is, modulo `P`, a sum of exactly `k ≥ j` powers with
exponents modulo `ord_P(2)` -/
lemma exists_k_shift (P : ℕ) (hP : Odd P) (j : ℕ) (hj : 1 ≤ j) (b : Fin j → ℕ) :
    ∀ k, j ≤ k → ∃ a : Fin k → Fin (ordTwo P), shift P a = ∑ i, (2 : ZMod P) ^ (b i) := by
  set T := ordTwo P
  have hT : 0 < T := ordTwo_pos P hP
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨fun i => ⟨b i % T, Nat.mod_lt _ hT⟩, ?_⟩
    unfold shift
    apply sum_congr rfl; intro i _
    exact pow_mod_orderOf _ _
  | succ k hk ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set c := a 0
    set c' := ((c : ℕ) + T - 1) % T
    have hc' : c' < T := Nat.mod_lt _ hT
    refine ⟨Fin.cons ⟨c', hc'⟩ (Fin.cons ⟨c', hc'⟩ (Fin.tail a)), ?_⟩
    rw [← ha]
    unfold shift
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun i => (2 : ZMod P) ^ ((a i : ℕ)))]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail]
    have hpow : (2 : ZMod P) ^ c' + (2 : ZMod P) ^ c' = (2 : ZMod P) ^ (c : ℕ) := by
      rw [← two_mul, ← pow_succ']
      have hmod : (c' + 1) % T = (c : ℕ) % T := by
        have h1 : c' ≡ (c : ℕ) + T - 1 [MOD T] := Nat.mod_modEq _ _
        have h2 : c' + 1 ≡ (c : ℕ) + T - 1 + 1 [MOD T] := h1.add_right 1
        have h3 : (c : ℕ) + T - 1 + 1 = (c : ℕ) + T := by omega
        rw [h3] at h2
        exact h2.trans (Nat.add_modEq_right)
      rw [← pow_mod_orderOf, show orderOf (2 : ZMod P) = T from rfl, hmod, Nat.mod_eq_of_lt c.isLt]
    rw [← add_assoc, hpow]

lemma VV_ne_zero (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) : VV Q ≠ 0 := by
  unfold VV
  rw [prod_ne_zero_iff]
  intro q hq
  have : (3 : ℝ) ≤ q := by exact_mod_cast (hQ q hq).2
  have : ((q : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  linarith

/-- **covering**: if `n` lies in a class with `D_Q = 0`, every representation with `j ≥ 1`
powers uses a prime of `Q` -/
lemma covered_forces (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q) [Fact (∀ q ∈ Q, q.Prime)]
    (k n : ℕ) (hn : Dens Q k (ordTwo (PP Q)) (n : ZMod (PP Q)) = 0)
    (p j : ℕ) (hp : p.Prime) (hj1 : 1 ≤ j) (hjk : j ≤ k) (a : Fin j → ℕ)
    (heq : n = p + ∑ i, 2 ^ (a i)) : p ∈ Q := by
  set P := PP Q
  have hPodd : Odd P := Erdos10.E1.prod_odd_of_good Q hQ
  obtain ⟨a', ha'⟩ := exists_k_shift P hPodd j hj1 a k hjk
  -- Dens = 0 forces every shift to be a non-unit
  have hall : ∀ b : Fin k → Fin (ordTwo P), ¬ IsUnit ((n : ZMod P) - shift P b) := by
    intro b hb
    unfold Dens at hn
    have hT : (0:ℝ) < (ordTwo P : ℝ) ^ k := by
      have := ordTwo_pos P hPodd; positivity
    have hcard : 0 < (univ.filter fun b : Fin k → Fin (ordTwo P) => IsUnit ((n : ZMod P) - shift P b)).card :=
      card_pos.mpr ⟨b, by simp [hb]⟩
    have hc : (0:ℝ) < (univ.filter fun b : Fin k → Fin (ordTwo P) => IsUnit ((n : ZMod P) - shift P b)).card := by
      exact_mod_cast hcard
    have hV := VV_ne_zero Q hQ
    have : (VV Q)⁻¹ * (((ordTwo P : ℝ) ^ k)⁻¹ *
        ((univ.filter fun b : Fin k → Fin (ordTwo P) => IsUnit ((n : ZMod P) - shift P b)).card : ℝ)) ≠ 0 := by
      apply mul_ne_zero (inv_ne_zero hV)
      exact mul_ne_zero (inv_ne_zero hT.ne') hc.ne'
    exact this hn
  have h1 := hall a'
  rw [ha'] at h1
  have h2 : (n : ZMod P) - ∑ i, (2 : ZMod P) ^ (a i) = (p : ZMod P) := by
    rw [heq]; push_cast; ring
  rw [h2, ZMod.isUnit_iff_coprime, Nat.Prime.coprime_iff_not_dvd hp, not_not] at h1
  obtain ⟨q, hq, hpq⟩ := hp.prime.exists_mem_finset_dvd h1
  have := (Nat.prime_dvd_prime_iff_eq hp (hQ q hq).1).mp hpq
  rw [this]; exact hq

/-- exceptions are `o(X)`: `(π(2X) + C (log₂(2X) + 1)^k)/X → 0` -/
lemma exc_small (C : ℝ) (hC : 0 ≤ C) (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ X : ℕ in atTop, ((((Icc 1 (2 * X)).filter Nat.Prime).card : ℝ) +
      C * ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ k) / X ≤ δ := by
  set η : ℝ := 1 / (2 * (k + 1))
  have hη : 0 < η := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set D : ℝ := 1 / (η * Real.log 2) + 1
  have hD : 0 ≤ D := by positivity
  have t1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(1/2 : ℝ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have t2 : Tendsto (fun X : ℕ => (Real.log (2 * X))⁻¹) atTop (nhds 0) := by
    apply Tendsto.inv_tendsto_atTop
    apply Real.tendsto_log_atTop.comp
    exact tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have hlim : Tendsto (fun X : ℕ => Real.sqrt 2 * (X : ℝ) ^ (-(1/2 : ℝ)) + 4 * Real.log 4 * (Real.log (2 * X))⁻¹ +
      C * D ^ k * Real.sqrt 2 * (X : ℝ) ^ (-(1/2 : ℝ))) atTop (nhds 0) := by
    have := ((t1.const_mul (Real.sqrt 2)).add (t2.const_mul (4 * Real.log 4))).add (t1.const_mul (C * D ^ k * Real.sqrt 2))
    simpa using this
  filter_upwards [hlim.eventually (ge_mem_nhds hδ), eventually_ge_atTop 1] with X hX hX1
  refine le_trans ?_ hX
  have hXr : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hX0 : (0:ℝ) < X := by linarith
  have h2X : (2:ℝ) ≤ 2 * X := by linarith
  -- prime part
  have hpi := E7.ShortAP.pi_le (2 * X) (by omega)
  push_cast at hpi
  have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.mpr hX0
  have hrt : (X : ℝ) ^ (-(1/2 : ℝ)) = 1 / Real.sqrt X := by
    rw [Real.rpow_neg hX0.le, ← Real.sqrt_eq_rpow, one_div]
  have hsq : Real.sqrt (2 * X) / X = Real.sqrt 2 * (X : ℝ) ^ (-(1/2 : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), hrt, mul_one_div, div_eq_div_iff hX0.ne' hs0.ne', mul_assoc,
      Real.mul_self_sqrt hX0.le]
  have hpart1 : (((Icc 1 (2 * X)).filter Nat.Prime).card : ℝ) / X ≤
      Real.sqrt 2 * (X : ℝ) ^ (-(1/2 : ℝ)) + 4 * Real.log 4 * (Real.log (2 * X))⁻¹ := by
    have hl : 0 < Real.log (2 * X) := Real.log_pos (by linarith)
    calc (((Icc 1 (2 * X)).filter Nat.Prime).card : ℝ) / X
        ≤ (Real.sqrt (2 * X) + 2 * Real.log 4 * (2 * X) / Real.log (2 * X)) / X :=
          div_le_div_of_nonneg_right hpi hX0.le
      _ = Real.sqrt (2 * X) / X + 4 * Real.log 4 * (Real.log (2 * X))⁻¹ := by field_simp; ring
      _ = _ := by rw [hsq]
  -- polylog part
  have hB : ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ≤ D * (2 * (X : ℝ)) ^ η := by
    have h1 : (Nat.log 2 (2 * X) : ℝ) ≤ Real.logb 2 (2 * X) := by
      have := Real.natLog_le_logb (2 * X) 2; push_cast at this; exact this
    have h2 : Real.log (2 * X) ≤ (2 * (X : ℝ)) ^ η / η := Real.log_le_rpow_div (by linarith) hη
    have h3 : (1:ℝ) ≤ (2 * (X : ℝ)) ^ η := Real.one_le_rpow (by linarith) hη.le
    push_cast
    calc (Nat.log 2 (2 * X) : ℝ) + 1 ≤ Real.log (2 * X) / Real.log 2 + 1 := by
          rw [Real.logb] at h1; linarith
      _ ≤ (2 * (X : ℝ)) ^ η / η / Real.log 2 + 1 := by
          gcongr
      _ ≤ D * (2 * (X : ℝ)) ^ η := by
          simp only [D]
          have : (2 * (X : ℝ)) ^ η / η / Real.log 2 = 1 / (η * Real.log 2) * (2 * (X : ℝ)) ^ η := by
            field_simp
          rw [this]; nlinarith
  have hBk : ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ k ≤ D ^ k * (Real.sqrt 2 * Real.sqrt X) := by
    calc ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ k ≤ (D * (2 * (X : ℝ)) ^ η) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hB k
      _ = D ^ k * (2 * (X : ℝ)) ^ (η * k) := by
          rw [mul_pow, ← Real.rpow_natCast ((2 * (X : ℝ)) ^ η), ← Real.rpow_mul (by linarith)]
      _ ≤ D ^ k * (2 * (X : ℝ)) ^ (1 / 2 : ℝ) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply Real.rpow_le_rpow_of_exponent_le (by linarith)
          simp only [η]
          rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = D ^ k * (Real.sqrt 2 * Real.sqrt X) := by
          rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
  have hpart2 : C * ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ k / X ≤ C * D ^ k * Real.sqrt 2 * (X : ℝ) ^ (-(1/2 : ℝ)) := by
    have e : Real.sqrt X / X = (X : ℝ) ^ (-(1/2 : ℝ)) := by
      rw [hrt, div_eq_div_iff hX0.ne' hs0.ne', Real.mul_self_sqrt hX0.le, one_mul]
    calc C * ((Nat.log 2 (2 * X) + 1 : ℕ) : ℝ) ^ k / X ≤ C * (D ^ k * (Real.sqrt 2 * Real.sqrt X)) / X := by
          gcongr
      _ = C * D ^ k * Real.sqrt 2 * (Real.sqrt X / X) := by ring
      _ = _ := by rw [e]
  rw [add_div]
  linarith

/-- odd `n` in a fixed class modulo odd `P`: at least `X/(2P) − 1` of them in `(X, 2X]` -/
lemma count_class (P : ℕ) (hP : Odd P) (r : ZMod P) (X : ℕ) :
    (X : ℝ) / (2 * P) - 1 ≤ (((Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r)).card : ℝ) := by
  haveI : NeZero P := ⟨by rintro rfl; simp at hP⟩
  have hP0 : 0 < P := Nat.pos_of_ne_zero (NeZero.ne P)
  set v := if Odd r.val then r.val else r.val + P
  have hvodd : Odd v := by
    simp only [v]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd hP
  have hvr : ((v : ℕ) : ZMod P) = r := by
    simp only [v]; split_ifs
    · exact ZMod.natCast_zmod_val r
    · push_cast; rw [ZMod.natCast_self, add_zero]; exact ZMod.natCast_zmod_val r
  have hcop : Nat.Coprime 2 P := (Nat.coprime_two_left).mpr hP
  have hset : (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r) =
      (Ioc X (2 * X)).filter (fun n : ℕ => n ≡ v [MOD 2 * P]) := by
    ext n
    simp only [mem_filter]
    constructor
    · rintro ⟨hn, hodd, hr⟩
      refine ⟨hn, ?_⟩
      have h2 : n ≡ v [MOD 2] := by
        rw [Nat.ModEq, Nat.odd_iff.mp hodd, Nat.odd_iff.mp hvodd]
      have hP' : n ≡ v [MOD P] := by
        rw [← ZMod.natCast_eq_natCast_iff, hr, hvr]
      exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h2, hP'⟩
    · rintro ⟨hn, hm⟩
      refine ⟨hn, ?_, ?_⟩
      · have h2 : n ≡ v [MOD 2] := Nat.ModEq.of_mul_right P hm
        rw [Nat.odd_iff]; rw [Nat.ModEq] at h2; rw [h2]; exact Nat.odd_iff.mp hvodd
      · have hP' : n ≡ v [MOD P] := Nat.ModEq.of_mul_left 2 hm
        rw [← hvr]; exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hP'
  rw [hset]
  have hc := Nat.Ioc_filter_modEq_card X (2 * X) (show 0 < 2 * P by positivity) v
  have hcR : (((Ioc X (2 * X)).filter (fun n : ℕ => n ≡ v [MOD 2 * P])).card : ℝ) =
      ((max (⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) 0 : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hc
    rw [← this]; push_cast; rfl
  rw [hcR]
  have h1 : (((⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) : ℤ) : ℝ) ≥
      (X : ℝ) / (2 * P) - 1 := by
    have ha := Int.lt_floor_add_one (((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ))
    have hb := Int.floor_le (((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ))
    have hq : (((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)) - (((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)) =
        (X : ℚ) / (2 * P) := by push_cast; field_simp; ring
    have : ((X : ℚ) / (2 * P) - 1 : ℚ) ≤ ((⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ -
        ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ : ℤ) : ℚ) := by
      push_cast at ha hb hq ⊢; linarith
    have := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at this ⊢
    linarith
  have h2 := le_max_left ((⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ -
      ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋)) 0
  have h3 : ((max (⌊((2 * X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋ - ⌊((X : ℕ) - v : ℚ) / ((2 * P : ℕ) : ℚ)⌋) 0 : ℤ) : ℝ) ≥
      (X : ℝ) / (2 * P) - 1 := le_trans h1 (by exact_mod_cast h2)
  linarith

/-- **Theorem 8.3 (a), E1 interface conjunct 1.** For `k ≥ 2` and `ε > 0`, eventually
`π_cov(k) − ε ≤ |F_k(X)|/(X/2)`. -/
theorem fixedLocal_lower (k : ℕ) (hk : 2 ≤ k) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, Erdos10.E1.piCov k - ε ≤ Erdos10.E1.dyadicOddFailureDensity k X := by
  -- a finite head near the supremum
  obtain ⟨Q, hQ, hQlt⟩ : ∃ (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q),
      Erdos10.E1.piCov k - ε / 2 < @Erdos10.E1.finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩ := by
    have hne : {a | ∃ (Q : Finset ℕ) (hQ : ∀ q ∈ Q, q.Prime ∧ 2 < q),
        a = @Erdos10.E1.finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩}.Nonempty :=
      ⟨_, ∅, by simp, rfl⟩
    obtain ⟨a, ⟨Q, hQ, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne
      (show Erdos10.E1.piCov k - ε / 2 < Erdos10.E1.piCov k by linarith)
    exact ⟨Q, hQ, hlt⟩
  haveI hF : Fact (∀ q ∈ Q, q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
  set P := PP Q
  have hPodd : Odd P := Erdos10.E1.prod_odd_of_good Q hQ
  haveI : NeZero P := ⟨by rintro h; rw [h] at hPodd; simp at hPodd⟩
  have hP0 : (0:ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne P)
  set R := (univ : Finset (ZMod P)).filter (fun r => Dens Q k (ordTwo P) r = 0)
  have hfcp : @Erdos10.E1.finiteCoverProbability k Q hF = (R.card : ℝ) / P := rfl
  rw [hfcp] at hQlt
  set C : ℝ := (Q.card : ℝ) * k
  have hC : 0 ≤ C := by positivity
  have hRcard : ∀ᶠ X : ℕ in atTop, 2 * (R.card : ℝ) / X ≤ ε / 4 := by
    have : Tendsto (fun X : ℕ => 2 * (R.card : ℝ) / X) atTop (nhds 0) := by
      have := (tendsto_const_nhds (x := 2 * (R.card : ℝ))).div_atTop tendsto_natCast_atTop_atTop
      simpa using this
    exact this.eventually (ge_mem_nhds (by positivity))
  filter_upwards [exc_small C hC k (ε / 8) (by positivity), hRcard, eventually_ge_atTop 1] with X hexc hR hX1
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  set B := Nat.log 2 (2 * X) + 1
  -- the good set and the exceptions
  set G := (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) ∈ R)
  set E1set := (Ioc X (2 * X)).filter Nat.Prime
  set E2set := (Q ×ˢ ((Icc 1 k).sigma (fun j => Fintype.piFinset (fun _ : Fin j => range B)))).image
    (fun x => x.1 + ∑ i, 2 ^ (x.2.2 i))
  -- |G| ≥ |R|(X/(2P) − 1)
  have hG : (R.card : ℝ) * ((X : ℝ) / (2 * P) - 1) ≤ G.card := by
    have hfib := Finset.card_eq_sum_card_fiberwise (f := fun n : ℕ => (n : ZMod P)) (s := G) (t := R)
      (fun n hn => (mem_filter.mp hn).2.2)
    rw [hfib]; push_cast
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro r hr
    have : G.filter (fun n : ℕ => (n : ZMod P) = r) =
        (Ioc X (2 * X)).filter (fun n : ℕ => Odd n ∧ (n : ZMod P) = r) := by
      ext n; simp only [G, mem_filter]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h4⟩; exact ⟨h1, h2, h4⟩
      · rintro ⟨h1, h2, h4⟩; exact ⟨⟨h1, h2, h4 ▸ hr⟩, h4⟩
    rw [this]; exact count_class P hPodd r X
  -- exceptions
  have hE1 : (E1set.card : ℝ) ≤ ((Icc 1 (2 * X)).filter Nat.Prime).card := by
    have : E1set ⊆ (Icc 1 (2 * X)).filter Nat.Prime := by
      intro n hn; simp only [E1set, mem_filter, mem_Ioc, mem_Icc] at hn ⊢
      exact ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    exact_mod_cast card_le_card this
  have hE2 : (E2set.card : ℝ) ≤ C * (B : ℝ) ^ k := by
    have h1 : E2set.card ≤ Q.card * (k * B ^ k) := by
      refine card_image_le.trans ?_
      rw [card_product, card_sigma]
      apply Nat.mul_le_mul_left
      calc ∑ j ∈ Icc 1 k, (Fintype.piFinset (fun _ : Fin j => range B)).card
          = ∑ j ∈ Icc 1 k, B ^ j := by
            apply sum_congr rfl; intro j _; simp [Fintype.card_piFinset]
        _ ≤ ∑ _j ∈ Icc 1 k, B ^ k := by
            apply sum_le_sum; intro j hj
            exact Nat.pow_le_pow_right (by omega) (mem_Icc.mp hj).2
        _ = k * B ^ k := by simp
    have : ((Q.card * (k * B ^ k) : ℕ) : ℝ) = C * (B : ℝ) ^ k := by simp only [C]; push_cast; ring
    rw [← this]; exact_mod_cast h1
  -- G \ (E1 ∪ E2) ⊆ F_k(X)
  have hsub : G \ (E1set ∪ E2set) ⊆ Erdos10.E1.oddFailures k X := by
    intro n hn
    simp only [Finset.mem_sdiff, Finset.mem_union, not_or] at hn
    obtain ⟨hnG, hnE1, hnE2⟩ := hn
    simp only [G, mem_filter] at hnG
    obtain ⟨hnI, hnodd, hnR⟩ := hnG
    simp only [Erdos10.E1.oddFailures, mem_filter]
    refine ⟨hnI, hnodd, ?_⟩
    rintro ⟨p, j, hp, hpodd, hjk, a, heq⟩
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      apply hnE1
      simp only [E1set, mem_filter]
      refine ⟨hnI, ?_⟩
      simp at heq; rw [heq]; exact hp
    · have hDens : Dens Q k (ordTwo P) (n : ZMod P) = 0 := (mem_filter.mp hnR).2
      have hpQ := covered_forces Q hQ k n hDens p j hp hj hjk a heq
      apply hnE2
      simp only [E2set, mem_image, mem_product, mem_sigma, Fintype.mem_piFinset, mem_range, mem_Icc]
      refine ⟨(p, ⟨j, a⟩), ⟨hpQ, ⟨hj, hjk⟩, fun i => ?_⟩, heq.symm⟩
      show a i < B
      have h1 : 2 ^ (a i) ≤ n := by
        rw [heq]
        exact le_trans (Finset.single_le_sum (f := fun i => 2 ^ (a i)) (fun _ _ => Nat.zero_le _) (mem_univ i))
          (Nat.le_add_left _ _)
      have h2 : n ≤ 2 * X := (mem_Ioc.mp hnI).2
      have h3 : a i ≤ Nat.log 2 (2 * X) := Nat.le_log_of_pow_le (by norm_num) (h1.trans h2)
      simp only [B]; omega
  have hFcard : (G.card : ℝ) - E1set.card - E2set.card ≤ (Erdos10.E1.oddFailures k X).card := by
    have h1 := card_le_card hsub
    have h2 : G.card - (E1set ∪ E2set).card ≤ (G \ (E1set ∪ E2set)).card := le_card_sdiff _ _
    have h3 := card_union_le E1set E2set
    have : (G.card : ℝ) - (E1set ∪ E2set).card ≤ (G \ (E1set ∪ E2set)).card := by
      have := Nat.sub_le_iff_le_add.mp h2
      have : (G.card : ℝ) ≤ (G \ (E1set ∪ E2set)).card + (E1set ∪ E2set).card := by exact_mod_cast this
      linarith
    have h3r : ((E1set ∪ E2set).card : ℝ) ≤ E1set.card + E2set.card := by exact_mod_cast h3
    have h1r : ((G \ (E1set ∪ E2set)).card : ℝ) ≤ (Erdos10.E1.oddFailures k X).card := by exact_mod_cast h1
    linarith
  -- assemble
  unfold Erdos10.E1.dyadicOddFailureDensity
  have hexc' : (E1set.card : ℝ) + E2set.card ≤ ε / 8 * X := by
    have := (div_le_iff₀ hXr).mp hexc
    linarith
  have hmain : (R.card : ℝ) / P - ε / 2 ≤ 2 * ((Erdos10.E1.oddFailures k X).card : ℝ) / X := by
    rw [le_div_iff₀ hXr]
    have hR' : 2 * (R.card : ℝ) ≤ ε / 4 * X := by have := (div_le_iff₀ hXr).mp hR; linarith
    have e : (R.card : ℝ) * ((X : ℝ) / (2 * P) - 1) = (R.card : ℝ) / P * X / 2 - R.card := by
      field_simp
    nlinarith
  linarith

end E7.FixedLocal
