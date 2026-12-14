import E3.RSieveGen

/-!
# Theorem R, U1: the progression sieve bound from the β-sieve fundamental lemma

`sieveN_of_gen : BetaSieveFLGen → SieveNBound`: for `2 ∣ q` with all prime factors below `w`, a set `L`
of primes below `w` not dividing `q`, `3 ≤ w ≤ T/q` and `w ≤ N`, the number of primes `p ∈ [N, N+T)`
with `q ∣ p − 1` and `ℓ ∤ p − 1` (`ℓ ∈ L`) is at most `C (T/q) V(w) (q/φ(q)) ∏_{ℓ∈L}(1 − 1/(ℓ−1))`.

Proof: the upper β-sieve (dimension `2`, `β = 19`, level `D = X^{1/2}`, `X = T/q`) on the progression
`n ≡ 1 (q)`, sifting `n ≡ 0` mod `ℓ ∤ q` and also `n ≡ 1` mod `ℓ ∈ L`, by the primes below
`z' = min(w, X^{1/38})`; IK Lemma 6.3 for the main term; the remainder is at most `D/V`; Mertens for the
dimension condition on every interval and for `V ≫ (log X)^{-2}`. `X < 2^{38}` is trivial.
-/

namespace E3

namespace R

open Finset Real

lemma prod_two_inv_le (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
    (w₁ w₂ : ℝ) (S : Finset ℕ) (ω : ℕ → ℝ) (hw₁ : 2 ≤ w₁) (hw : w₁ ≤ w₂)
    (hS : S ⊆ primesIco w₁ w₂) (h3 : ∀ ℓ ∈ S, (3 : ℝ) ≤ ℓ) (hω : ∀ ℓ ∈ S, 0 ≤ ω ℓ ∧ ω ℓ ≤ 2) :
    ∏ ℓ ∈ S, (1 - ω ℓ / ℓ)⁻¹
      ≤ (Real.log w₂ / Real.log w₁) ^ 2 * Real.exp ((2 * (2 * |Cm| + 5) + 6) / Real.log w₁) := by
  have hl₁ : 0 < Real.log w₁ := Real.log_pos (by linarith)
  have hll : Real.log w₁ ≤ Real.log w₂ := Real.log_le_log (by linarith) hw
  have hpos : ∀ ℓ ∈ S, 0 < 1 - ω ℓ / ℓ := by
    intro ℓ hℓ
    have := h3 ℓ hℓ
    rw [sub_pos, div_lt_one (by linarith)]; linarith [(hω ℓ hℓ).2]
  have hfac : ∀ ℓ ∈ S, (1 - ω ℓ / ℓ)⁻¹ ≤ ((1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 * Real.exp (3 / (ℓ : ℝ) ^ 2) := by
    intro ℓ hℓ
    have h3' := h3 ℓ hℓ
    have hmono : (1 - ω ℓ / ℓ)⁻¹ ≤ (1 - 2 / (ℓ : ℝ))⁻¹ := by
      apply inv_anti₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
      have : ω ℓ / ℓ ≤ 2 / ℓ := div_le_div_of_nonneg_right (hω ℓ hℓ).2 (by linarith)
      linarith
    exact hmono.trans (factor_two_le ℓ h3')
  have hge1 : ∀ ℓ ∈ primesIco w₁ w₂, (1 : ℝ) ≤ (1 - 1 / (ℓ : ℝ))⁻¹ := by
    intro ℓ hℓ
    have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast ((mem_primesIco (by linarith)).1 hℓ).1.two_le
    rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
    have : 0 ≤ 1 / (ℓ : ℝ) := by positivity
    linarith
  have h1 : ∏ ℓ ∈ S, (1 - ω ℓ / ℓ)⁻¹
      ≤ (∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 * Real.exp (∑ ℓ ∈ S, 3 / (ℓ : ℝ) ^ 2) := by
    rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun ℓ hℓ => (inv_pos.2 (hpos ℓ hℓ)).le) hfac
  have h2 : ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))⁻¹ ≤ ∏ ℓ ∈ primesIco w₁ w₂, (1 - 1 / (ℓ : ℝ))⁻¹ :=
    prod_le_prod_of_subset_one_le hS (fun ℓ hℓ => hge1 ℓ hℓ)
  have h3m := mprod_inv_le Bm Cm hM w₁ w₂ hw₁ hw
  have h4 : ∑ ℓ ∈ S, 3 / (ℓ : ℝ) ^ 2 ≤ 6 / Real.log w₁ := by
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hS
      (fun ℓ _ _ => (by positivity : (0 : ℝ) ≤ 3 / (ℓ : ℝ) ^ 2))
    refine hs.trans ?_
    set N' := ⌈w₁⌉₊ with hN'
    have hN2 : 2 ≤ N' := by
      have : (2 : ℝ) ≤ N' := le_trans hw₁ (Nat.le_ceil _)
      exact_mod_cast this
    have hle : ∀ ℓ ∈ primesIco w₁ w₂, N' ≤ ℓ := fun ℓ hℓ =>
      Nat.ceil_le.2 ((mem_primesIco (by linarith)).1 hℓ).2.1
    have hb : ∑ ℓ ∈ primesIco w₁ w₂, 3 / (ℓ : ℝ) ^ 2
        ≤ ∑ ℓ ∈ primesIco w₁ w₂, 3 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
      apply Finset.sum_le_sum; intro ℓ hℓ
      have : (2 : ℝ) ≤ ℓ := by exact_mod_cast le_trans hN2 (hle ℓ hℓ)
      rw [div_le_iff₀ (by positivity)]
      have hl1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
      rw [show 3 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) * (ℓ : ℝ) ^ 2 = 3 * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) by
        field_simp]
      have : (1 : ℝ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    rw [← Finset.mul_sum] at hb
    have hc := E3.HU.sum_inv_mul_pred_le (primesIco w₁ w₂) N' hN2 hle
    have hd : 1 / ((N' : ℝ) - 1) ≤ 2 / w₁ := by
      have hNw : w₁ ≤ N' := Nat.le_ceil _
      have hNw' : (N' : ℝ) < w₁ + 1 := Nat.ceil_lt_add_one (by linarith)
      have hN2' : (2 : ℝ) ≤ N' := by exact_mod_cast hN2
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have he : 2 / w₁ ≤ 2 / Real.log w₁ := by
      apply div_le_div_of_nonneg_left (by norm_num) hl₁
      have := Real.log_le_sub_one_of_pos (show 0 < w₁ by linarith); linarith
    calc ∑ ℓ ∈ primesIco w₁ w₂, 3 / (ℓ : ℝ) ^ 2
        ≤ 3 * ∑ ℓ ∈ primesIco w₁ w₂, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := hb
      _ ≤ 3 * (1 / ((N' : ℝ) - 1)) := by linarith
      _ ≤ 3 * (2 / w₁) := by linarith
      _ ≤ 3 * (2 / Real.log w₁) := by linarith
      _ = 6 / Real.log w₁ := by ring
  have hP0 : 0 ≤ ∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))⁻¹ :=
    Finset.prod_nonneg (fun ℓ hℓ => by
      have h3' := h3 ℓ hℓ
      have : 0 < 1 - 1 / (ℓ : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
      positivity)
  have hsq : (∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2
      ≤ ((Real.log w₂ / Real.log w₁) * Real.exp ((2 * |Cm| + 5) / Real.log w₁)) ^ 2 :=
    pow_le_pow_left₀ hP0 (h2.trans h3m) 2
  have hexp : Real.exp (∑ ℓ ∈ S, 3 / (ℓ : ℝ) ^ 2) ≤ Real.exp (6 / Real.log w₁) := Real.exp_le_exp.2 h4
  have hfin : ((Real.log w₂ / Real.log w₁) * Real.exp ((2 * |Cm| + 5) / Real.log w₁)) ^ 2 *
      Real.exp (6 / Real.log w₁)
      = (Real.log w₂ / Real.log w₁) ^ 2 * Real.exp ((2 * (2 * |Cm| + 5) + 6) / Real.log w₁) := by
    rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  calc ∏ ℓ ∈ S, (1 - ω ℓ / ℓ)⁻¹
      ≤ (∏ ℓ ∈ S, (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 * Real.exp (∑ ℓ ∈ S, 3 / (ℓ : ℝ) ^ 2) := h1
    _ ≤ ((Real.log w₂ / Real.log w₁) * Real.exp ((2 * |Cm| + 5) / Real.log w₁)) ^ 2 *
        Real.exp (6 / Real.log w₁) := mul_le_mul hsq hexp (by positivity) (by positivity)
    _ = _ := hfin

lemma prod_one_sub_boole (Q : Finset ℕ) (Pr : ℕ → Prop) [DecidablePred Pr] :
    ∏ ℓ ∈ Q, (1 - (if Pr ℓ then (1 : ℝ) else 0)) = if ∀ ℓ ∈ Q, ¬ Pr ℓ then 1 else 0 := by
  have : ∀ ℓ, (1 - (if Pr ℓ then (1 : ℝ) else 0)) = if ¬ Pr ℓ then 1 else 0 := by
    intro ℓ; by_cases h : Pr ℓ <;> simp [h]
  simp_rw [this]
  exact Finset.prod_boole

/-- The bound of `sieve_N`, as a proposition. -/
def SieveNBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ (N T q : ℕ) (L : Finset ℕ) (w : ℝ),
    3 ≤ w → w ≤ (T : ℝ) / q → w ≤ N → 0 < q → 2 ∣ q → (∀ ℓ ∈ q.primeFactors, (ℓ : ℝ) < w) →
    (∀ ℓ ∈ L, ℓ.Prime ∧ ¬ ℓ ∣ q ∧ (ℓ : ℝ) < w) →
    (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
      ≤ C * ((T : ℝ) / q) * (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) *
        ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1))

/-- The old route (not used by `theoremR_lit'`): `SieveUpperHR` as stated is **not** a faithful transcription
of Halberstam–Richert Theorem 2.2 (its dimension condition is only on intervals ending at `z`). -/
theorem sieveNBound_of_HR (hS : SieveUpperHR) : SieveNBound := sieve_N hS


set_option maxHeartbeats 16000000 in
open Classical in
/-- **The progression sieve bound** from the β-sieve fundamental lemma (IK Lemma 6.3, dimension `2`). -/
theorem sieveN_of_gen (hG : MS.BetaSieveFLGen) : SieveNBound := by
  obtain ⟨Bm, Cm, hM⟩ := mertens2
  set K' : ℝ := 2 * (2 * |Cm| + 5) + 6 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  set A₂ : ℝ := K' * Real.exp (K' / Real.log 2) with hA₂
  set Kd : ℝ := max 1 A₂ with hKd
  have hKd1 : 1 ≤ Kd := le_max_left _ _
  have hA₂Kd : A₂ ≤ Kd := le_max_right _ _
  set c₀ : ℝ := (Real.log 3 / (38 * Real.log 2)) ^ 2 * Real.exp (-(K' / Real.log 3)) with hc₀def
  have hc₀ : 0 < c₀ := by positivity
  set C₂ : ℝ := 8 ^ 4 / (Real.log 3 ^ 4 * Real.exp (-(K' / Real.log 3)) ^ 2) with hC₂
  set C₁ : ℝ := (1 + (1 + Kd / Real.log 2) ^ 10) * (38 ^ 2 * Real.exp (K' / Real.log 2)) with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  have hC₂0 : 0 ≤ C₂ := by positivity
  set C : ℝ := max (2 / c₀) (C₁ + C₂) with hCdef
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun N T q L w hw3 hwX hwN hq hq2 hqw hL => ?_⟩
  set X : ℝ := (T : ℝ) / q with hXdef
  have hX3 : 3 ≤ X := le_trans hw3 hwX
  have hX0 : 0 < X := by linarith
  set P := (primesIco 0 w).filter (fun ℓ => ¬ ℓ ∣ q) with hP
  set Ω : ℕ → Finset ℕ := fun ℓ => if ℓ ∈ L then {0, 1} else {0} with hΩ
  set A := (Finset.Ico N (N + T)).filter (fun n => n % q = 1 % q) with hA
  have hPmem : ∀ ℓ ∈ P, ℓ.Prime ∧ (ℓ : ℝ) < w ∧ ¬ ℓ ∣ q ∧ 3 ≤ ℓ := by
    intro ℓ hℓ
    rw [hP, Finset.mem_filter, mem_primesIco le_rfl] at hℓ
    refine ⟨hℓ.1.1, hℓ.1.2.2, hℓ.2, ?_⟩
    have h2 := hℓ.1.1.two_le
    rcases eq_or_lt_of_le h2 with h | h
    · exact absurd (h ▸ hq2) hℓ.2
    · omega
  have hΩcard : ∀ ℓ ∈ P, ((Ω ℓ).card : ℝ) ≤ 2 ∧ 1 ≤ ((Ω ℓ).card : ℝ) := by
    intro ℓ _
    simp only [hΩ]; split_ifs <;> simp
  have hΩsub : ∀ ℓ ∈ P, Ω ℓ ⊆ Finset.range ℓ := by
    intro ℓ hℓ
    have h3 := (hPmem ℓ hℓ).2.2.2
    simp only [hΩ]; split_ifs
    · intro x hx; simp at hx; rcases hx with rfl | rfl <;> simp <;> omega
    · intro x hx; simp at hx; subst hx; simp; omega
  have hfpos : ∀ ℓ ∈ P, 0 < 1 - ((Ω ℓ).card : ℝ) / ℓ := by
    intro ℓ hℓ
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hPmem ℓ hℓ).2.2.2
    rw [sub_pos, div_lt_one (by linarith)]; linarith [(hΩcard ℓ hℓ).1]
  set VP : ℝ := ∏ ℓ ∈ P, (1 - ((Ω ℓ).card : ℝ) / ℓ) with hVPdef
  have hVPpos : 0 < VP := Finset.prod_pos hfpos
  -- lower bound for VP
  have hVPlow : (Real.log 3 / Real.log w) ^ 2 * Real.exp (-(K' / Real.log 3)) ≤ VP := by
    have hsub : P ⊆ primesIco 3 w := by
      intro ℓ hℓ
      rw [mem_primesIco (by norm_num)]
      exact ⟨(hPmem ℓ hℓ).1, by exact_mod_cast (hPmem ℓ hℓ).2.2.2, (hPmem ℓ hℓ).2.1⟩
    have h := prod_two_inv_le Bm Cm hM 3 w P (fun ℓ => ((Ω ℓ).card : ℝ)) (by norm_num) hw3 hsub
      (fun ℓ hℓ => by exact_mod_cast (hPmem ℓ hℓ).2.2.2)
      (fun ℓ hℓ => ⟨Nat.cast_nonneg _, (hΩcard ℓ hℓ).1⟩)
    rw [Finset.prod_inv_distrib] at h
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hB : 0 < (Real.log w / Real.log 3) ^ 2 * Real.exp (K' / Real.log 3) := by positivity
    have h2 := (inv_le_comm₀ hVPpos hB).1 h
    have e : ((Real.log w / Real.log 3) ^ 2 * Real.exp (K' / Real.log 3))⁻¹
        = (Real.log 3 / Real.log w) ^ 2 * Real.exp (-(K' / Real.log 3)) := by
      rw [mul_inv, ← Real.exp_neg, ← inv_pow, inv_div]
    rw [e] at h2
    exact h2
  -- the primes are sifted survivors
  have hsurv : ∀ Q ⊆ P, (Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)
      ⊆ A.filter (fun n => ∀ p ∈ Q, n % p ∉ Ω p) := by
    intro Q hQP p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpI, hpp, hqp, hLp⟩ := hp
    have hpN : (w : ℝ) ≤ p := le_trans hwN (by exact_mod_cast (Finset.mem_Ico.1 hpI).1)
    have hp1 : 1 ≤ p := hpp.one_lt.le
    rw [Finset.mem_filter, hA, Finset.mem_filter]
    refine ⟨⟨hpI, ?_⟩, fun ℓ hℓQ => ?_⟩
    · have := (Nat.modEq_iff_dvd' hp1).2 hqp
      exact this.symm
    · have hℓ := hQP hℓQ
      have hℓw := (hPmem ℓ hℓ).2.1
      have hℓp : ℓ < p := by exact_mod_cast (lt_of_lt_of_le hℓw hpN)
      simp only [hΩ]
      split_ifs with hL
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        constructor
        · intro h0
          have : ℓ ∣ p := Nat.dvd_of_mod_eq_zero h0
          have := (Nat.prime_dvd_prime_iff_eq (hPmem ℓ hℓ).1 hpp).1 this
          omega
        · intro h1
          apply hLp ℓ hL
          have : p % ℓ = 1 % ℓ := by rw [h1, Nat.mod_eq_of_lt (hPmem ℓ hℓ).1.one_lt]
          exact (Nat.modEq_iff_dvd' hp1).1 this.symm
      · simp only [Finset.mem_singleton]
        intro h0
        have : ℓ ∣ p := Nat.dvd_of_mod_eq_zero h0
        have := (Nat.prime_dvd_prime_iff_eq (hPmem ℓ hℓ).1 hpp).1 this
        omega
  -- evaluate the product
  have hLP : L ⊆ P := by
    intro ℓ hℓ
    rw [hP, Finset.mem_filter, mem_primesIco le_rfl]
    exact ⟨⟨(hL ℓ hℓ).1, by positivity, (hL ℓ hℓ).2.2⟩, (hL ℓ hℓ).2.1⟩
  have hprod : ∏ p ∈ P, (1 - ((Ω p).card : ℝ) / p)
      = (∏ p ∈ P, (1 - (1 : ℝ) / p)) * ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) := by
    have hfac : ∀ p ∈ P, (1 - ((Ω p).card : ℝ) / p)
        = (1 - (1 : ℝ) / p) * (if p ∈ L then (1 - (1 : ℝ) / ((p : ℝ) - 1)) else 1) := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hPmem p hp).2.2.2
      simp only [hΩ]
      split_ifs with hpL
      · rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
        push_cast
        have hp0 : (p : ℝ) ≠ 0 := by linarith
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp
        ring
      · simp
    rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_ite_mem, Finset.inter_eq_right.2 hLP]
  have hPV : ∏ p ∈ P, (1 - (1 : ℝ) / p) = (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) := by
    have hqsub : q.primeFactors ⊆ primesIco 0 w := by
      intro ℓ hℓ
      rw [mem_primesIco le_rfl]
      exact ⟨Nat.prime_of_mem_primeFactors hℓ, by positivity, hqw ℓ hℓ⟩
    have hsplit : primesIco 0 w = P ∪ q.primeFactors := by
      ext ℓ
      rw [Finset.mem_union, hP, Finset.mem_filter]
      constructor
      · intro h
        by_cases hd : ℓ ∣ q
        · exact Or.inr (Nat.mem_primeFactors.2 ⟨((mem_primesIco le_rfl).1 h).1, hd, hq.ne'⟩)
        · exact Or.inl ⟨h, hd⟩
      · rintro (h | h)
        · exact h.1
        · exact hqsub h
    have hdisj : Disjoint P q.primeFactors := by
      rw [Finset.disjoint_left]
      intro ℓ hℓ hℓq
      exact (hPmem ℓ hℓ).2.2.1 (Nat.dvd_of_mem_primeFactors hℓq)
    rw [hsplit, Finset.prod_union hdisj, ← totient_div_eq_prod q hq]
    have hφ : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    field_simp
  have hRHS : ((T : ℝ) / q) * (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) *
      ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) = X * VP := by
    rw [hVPdef, hprod, hPV]; ring
  rw [show C * ((T : ℝ) / q) * (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) *
      ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) = C * (X * VP) by rw [← hRHS]; ring]
  have hcntA : (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
      ≤ (A.card : ℝ) := by
    have h := Finset.card_le_card ((hsurv ∅ (Finset.empty_subset _)).trans (Finset.filter_subset _ _))
    exact_mod_cast h
  rcases lt_or_ge X (2 ^ 38) with hXs | hXl
  · -- small `X`
    have hfe : A.filter (fun n => ∀ ℓ ∈ (∅ : Finset ℕ), n % ℓ ∈ Ω ℓ) = A :=
      Finset.filter_true_of_mem (fun n _ ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ))
    have h := count_ap q N T hq Ω ∅ (fun ℓ hℓ => absurd hℓ (Finset.notMem_empty ℓ))
    rw [hfe, Finset.prod_empty, Finset.prod_empty, mul_one] at h
    have hA1 : (A.card : ℝ) ≤ X + 1 := by have := (abs_le.1 h).2; linarith
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlwX : Real.log w ≤ Real.log X := Real.log_le_log (by linarith) hwX
    have hlX38 : Real.log X < 38 * Real.log 2 := by
      have := Real.log_lt_log hX0 hXs
      rw [Real.log_pow] at this; push_cast at this; linarith
    have hVPc₀ : c₀ ≤ VP := by
      refine le_trans ?_ hVPlow
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply pow_le_pow_left₀ (by positivity)
      exact div_le_div_of_nonneg_left hl3.le hlw (by linarith)
    calc (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
        ≤ (A.card : ℝ) := hcntA
      _ ≤ X + 1 := hA1
      _ ≤ 2 * X := by linarith
      _ = (2 / c₀) * (X * c₀) := by field_simp
      _ ≤ (2 / c₀) * (X * VP) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hVPc₀ hX0.le) (by positivity)
      _ ≤ C * (X * VP) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · -- large `X`
    set z' : ℝ := min w (X ^ (1 / 38 : ℝ)) with hz'def
    set D : ℝ := X ^ (1 / 2 : ℝ) with hDdef
    have hX1 : 1 ≤ X := by linarith
    have hX38 : 2 ≤ X ^ (1 / 38 : ℝ) := by
      have h := Real.rpow_le_rpow (by norm_num) hXl (show (0 : ℝ) ≤ 1 / 38 by norm_num)
      rwa [show ((2 : ℝ) ^ 38) ^ (1 / 38 : ℝ) = 2 by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num] at h
    have hz'2 : 2 ≤ z' := le_min (by linarith) hX38
    have hz'w : z' ≤ w := min_le_left _ _
    have hz'X : z' ≤ X ^ (1 / 38 : ℝ) := min_le_right _ _
    have hz'pos : 0 < z' := by linarith
    have hD1 : 1 ≤ D := Real.one_le_rpow hX1 (by norm_num)
    have hz'D' : z' ≤ D := hz'X.trans (Real.rpow_le_rpow_of_exponent_le hX1 (by norm_num))
    have hz'19 : z' ^ (9 * (2 : ℝ) + 1) ≤ D := by
      calc z' ^ (9 * (2 : ℝ) + 1) ≤ (X ^ (1 / 38 : ℝ)) ^ (9 * (2 : ℝ) + 1) :=
            Real.rpow_le_rpow hz'pos.le hz'X (by norm_num)
        _ = D := by rw [hDdef, ← Real.rpow_mul hX0.le]; norm_num
    set P' := P.filter (fun ℓ : ℕ => (ℓ : ℝ) < z') with hP'def
    have hP'P : P' ⊆ P := Finset.filter_subset _ _
    have hP'mem : ∀ ℓ ∈ P', ℓ.Prime ∧ (ℓ : ℝ) < z' ∧ ¬ ℓ ∣ q ∧ 3 ≤ ℓ := by
      intro ℓ hℓ
      have h1 := Finset.mem_filter.1 hℓ
      exact ⟨(hPmem ℓ h1.1).1, h1.2, (hPmem ℓ h1.1).2.2.1, (hPmem ℓ h1.1).2.2.2⟩
    have hcount1 := Finset.card_le_card (hsurv P' hP'P)
    -- the pointwise bracket, summed over the progression
    set G := P'.powerset.filter (MS.GateOK (9 * (2 : ℝ) + 1) D D 0 0) with hGdef
    have hbr : ((A.filter (fun n => ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ)).card : ℝ) ≤
        ∑ S ∈ G, (-1 : ℝ) ^ S.card * ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ) := by
      have hpt : ∀ n ∈ A, (if ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ then (1 : ℝ) else 0) ≤
          ∑ S ∈ G, (-1 : ℝ) ^ S.card * (if ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ then (1 : ℝ) else 0) := by
        intro n _
        have h := upper_gated (9 * (2 : ℝ) + 1) D P' (fun ℓ => if n % ℓ ∈ Ω ℓ then (1 : ℝ) else 0)
          (fun ℓ => by split_ifs <;> norm_num)
        beta_reduce at h
        rw [prod_one_sub_boole] at h
        simp_rw [Finset.prod_boole] at h
        exact h
      have e1 : ((A.filter (fun n => ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ)).card : ℝ)
          = ∑ n ∈ A, (if ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ then (1 : ℝ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl
      have e2 : ∀ S : Finset ℕ, ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ)
          = ∑ n ∈ A, (if ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ then (1 : ℝ) else 0) := by
        intro S; rw [Finset.card_filter]; push_cast; rfl
      rw [e1]
      calc ∑ n ∈ A, (if ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ then (1 : ℝ) else 0)
          ≤ ∑ n ∈ A, ∑ S ∈ G, (-1 : ℝ) ^ S.card * (if ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ then (1 : ℝ) else 0) :=
            Finset.sum_le_sum hpt
        _ = ∑ S ∈ G, (-1 : ℝ) ^ S.card * ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl (fun S _ => ?_)
            rw [← Finset.mul_sum, e2]
    -- arithmetic-progression counts
    have hS_ok : ∀ S ∈ G, ∀ ℓ ∈ S, ℓ.Prime ∧ ¬ ℓ ∣ q ∧ Ω ℓ ⊆ Finset.range ℓ := by
      intro S hS ℓ hℓ
      have hSP' : S ⊆ P' := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
      have hℓP := hP'P (hSP' hℓ)
      exact ⟨(hPmem ℓ hℓP).1, (hPmem ℓ hℓP).2.2.1, hΩsub ℓ hℓP⟩
    have hcnt : ∑ S ∈ G, (-1 : ℝ) ^ S.card * ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ)
        ≤ X * ∑ S ∈ G, (-1 : ℝ) ^ S.card * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ
          + ∑ S ∈ G, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum (fun S hS => ?_)
      have h := count_ap q N T hq Ω S (hS_ok S hS)
      set c := ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ) with hc
      set pg := ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ with hpg
      have h1 : (-1 : ℝ) ^ S.card * (c - X * pg) ≤ |c - X * pg| := by
        calc (-1 : ℝ) ^ S.card * (c - X * pg) ≤ |(-1 : ℝ) ^ S.card * (c - X * pg)| := le_abs_self _
          _ = |c - X * pg| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have e : (-1 : ℝ) ^ S.card * (c - X * pg) = (-1 : ℝ) ^ S.card * c - X * ((-1 : ℝ) ^ S.card * pg) := by
        ring
      linarith
    -- the fundamental lemma
    have hgg : ∀ p ∈ P', 0 ≤ (fun ℓ : ℕ => ((Ω ℓ).card : ℝ) / ℓ) p ∧
        (fun ℓ : ℕ => ((Ω ℓ).card : ℝ) / ℓ) p < 1 := by
      intro p hp
      have h3 : (3 : ℝ) ≤ p := by exact_mod_cast (hP'mem p hp).2.2.2
      have hc := (hΩcard p (hP'P hp)).1
      show 0 ≤ ((Ω p).card : ℝ) / p ∧ ((Ω p).card : ℝ) / p < 1
      exact ⟨by positivity, by rw [div_lt_one (by linarith)]; linarith⟩
    have hdim' : ∀ w' z₁ : ℝ, 2 ≤ w' → w' < z₁ → z₁ ≤ z' →
        ∏ p ∈ P'.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
          (1 - (fun ℓ : ℕ => ((Ω ℓ).card : ℝ) / ℓ) p)⁻¹
          ≤ (Real.log z₁ / Real.log w') ^ (2 : ℝ) * (1 + Kd / Real.log w') := by
      intro w' z₁ hw' hw'z _
      have hsub : P'.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < z₁) ⊆ primesIco w' z₁ := by
        intro ℓ hℓ
        rw [Finset.mem_filter] at hℓ
        rw [mem_primesIco (by linarith)]
        exact ⟨(hP'mem ℓ hℓ.1).1, hℓ.2.1, hℓ.2.2⟩
      have h := prod_two_inv_le Bm Cm hM w' z₁ (P'.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < z₁))
        (fun ℓ => ((Ω ℓ).card : ℝ)) hw' hw'z.le hsub
        (fun ℓ hℓ => by exact_mod_cast (hP'mem ℓ (Finset.mem_filter.1 hℓ).1).2.2.2)
        (fun ℓ hℓ => ⟨Nat.cast_nonneg _, (hΩcard ℓ (hP'P (Finset.mem_filter.1 hℓ).1)).1⟩)
      have hl' : 0 < Real.log w' := Real.log_pos (by linarith)
      have hexpK : Real.exp (K' / Real.log w') ≤ 1 + Kd / Real.log w' := by
        have hl2' : Real.log 2 ≤ Real.log w' := Real.log_le_log (by norm_num) hw'
        have h1 := exp_le_one_add (K' / Real.log w') (K' / Real.log 2) (by positivity)
          (div_le_div_of_nonneg_left hK'0 hl2 hl2')
        have h2 : K' / Real.log w' * Real.exp (K' / Real.log 2) = A₂ / Real.log w' := by rw [hA₂]; ring
        have h3 : A₂ / Real.log w' ≤ Kd / Real.log w' := div_le_div_of_nonneg_right hA₂Kd hl'.le
        linarith
      have hlz : 0 < Real.log z₁ := Real.log_pos (by linarith)
      rw [Real.rpow_two]
      calc ∏ p ∈ P'.filter (fun p : ℕ => w' ≤ (p : ℝ) ∧ (p : ℝ) < z₁),
            (1 - (fun ℓ : ℕ => ((Ω ℓ).card : ℝ) / ℓ) p)⁻¹
          ≤ (Real.log z₁ / Real.log w') ^ 2 * Real.exp (K' / Real.log w') := h
        _ ≤ (Real.log z₁ / Real.log w') ^ 2 * (1 + Kd / Real.log w') :=
            mul_le_mul_of_nonneg_left hexpK (by positivity)
    have hIK := (hG 2 P' (fun ℓ : ℕ => ((Ω ℓ).card : ℝ) / ℓ) z' D Kd (by norm_num)
      (fun p hp => ⟨(hP'mem p hp).1, (hP'mem p hp).2.1⟩) hgg hz'2 hz'19 hKd1 hdim').1
    beta_reduce at hIK
    have hs19 : Real.exp (9 * 2 + 1 - Real.log D / Real.log z') ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have hlz : 0 < Real.log z' := Real.log_pos (by linarith)
      have h1 : (9 * (2 : ℝ) + 1) * Real.log z' ≤ Real.log D := by
        have := Real.log_le_log (by positivity) hz'19
        rwa [Real.log_rpow hz'pos] at this
      have : 9 * (2 : ℝ) + 1 ≤ Real.log D / Real.log z' := by rw [le_div_iff₀ hlz]; linarith
      linarith
    set VP' := ∏ p ∈ P', (1 - ((Ω p).card : ℝ) / p) with hVP'def
    have hVP'pos : 0 < VP' := Finset.prod_pos (fun p hp => hfpos p (hP'P hp))
    have hmain : ∑ S ∈ G, (-1 : ℝ) ^ S.card * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ ≤ (1 + (1 + Kd / Real.log 2) ^ 10) * VP' := by
      refine le_trans hIK ?_
      apply mul_le_mul_of_nonneg_right _ hVP'pos.le
      have : 0 ≤ (1 + Kd / Real.log 2) ^ 10 := by positivity
      nlinarith
    -- `V(P') ≤ 38² e^{K'/log 2} V(P)`
    have hratio : Real.log w / Real.log z' ≤ 38 := by
      have hlz : 0 < Real.log z' := Real.log_pos (by linarith)
      rw [div_le_iff₀ hlz]
      rcases min_cases w (X ^ (1 / 38 : ℝ)) with ⟨h1, _⟩ | ⟨h1, _⟩
      · rw [hz'def, h1]; have := Real.log_pos (show (1 : ℝ) < w by linarith); linarith
      · rw [hz'def, h1, Real.log_rpow hX0]
        have : Real.log w ≤ Real.log X := Real.log_le_log (by linarith) hwX
        linarith
    have hexp2 : Real.exp (K' / Real.log z') ≤ Real.exp (K' / Real.log 2) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_left hK'0 hl2 (Real.log_le_log (by norm_num) hz'2))
    have hVP'le : VP' ≤ 38 ^ 2 * Real.exp (K' / Real.log 2) * VP := by
      set R := ∏ p ∈ P.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z'), (1 - ((Ω p).card : ℝ) / p) with hR
      have hsplit : VP = VP' * R := by
        rw [hVPdef, hVP'def, hR, hP'def, Finset.prod_filter_mul_prod_filter_not]
      have hRpos : 0 < R := Finset.prod_pos (fun p hp => hfpos p (Finset.mem_filter.1 hp).1)
      have hrest : ∏ p ∈ P.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z'), (1 - ((Ω p).card : ℝ) / p)⁻¹
          ≤ (Real.log w / Real.log z') ^ 2 * Real.exp (K' / Real.log z') := by
        have hsub : P.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z') ⊆ primesIco z' w := by
          intro ℓ hℓ
          rw [Finset.mem_filter] at hℓ
          rw [mem_primesIco (by linarith)]
          exact ⟨(hPmem ℓ hℓ.1).1, not_lt.1 hℓ.2, (hPmem ℓ hℓ.1).2.1⟩
        exact prod_two_inv_le Bm Cm hM z' w _ (fun ℓ => ((Ω ℓ).card : ℝ)) hz'2 hz'w hsub
          (fun ℓ hℓ => by exact_mod_cast (hPmem ℓ (Finset.mem_filter.1 hℓ).1).2.2.2)
          (fun ℓ hℓ => ⟨Nat.cast_nonneg _, (hΩcard ℓ (Finset.mem_filter.1 hℓ).1).1⟩)
      have hRinv : R⁻¹ ≤ 38 ^ 2 * Real.exp (K' / Real.log 2) := by
        rw [hR, ← Finset.prod_inv_distrib]
        calc ∏ p ∈ P.filter (fun ℓ : ℕ => ¬ (ℓ : ℝ) < z'), (1 - ((Ω p).card : ℝ) / p)⁻¹
            ≤ (Real.log w / Real.log z') ^ 2 * Real.exp (K' / Real.log z') := hrest
          _ ≤ 38 ^ 2 * Real.exp (K' / Real.log 2) :=
              mul_le_mul (pow_le_pow_left₀ (by
                have := Real.log_pos (show (1 : ℝ) < w by linarith)
                have := Real.log_pos (show (1 : ℝ) < z' by linarith)
                positivity) hratio 2) hexp2 (by positivity) (by positivity)
      have e : VP' = VP * R⁻¹ := by rw [hsplit]; field_simp
      rw [e]
      calc VP * R⁻¹ ≤ VP * (38 ^ 2 * Real.exp (K' / Real.log 2)) :=
            mul_le_mul_of_nonneg_left hRinv hVPpos.le
        _ = 38 ^ 2 * Real.exp (K' / Real.log 2) * VP := by ring
    -- remainder
    have hrem : ∑ S ∈ G, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) ≤ D / VP := by
      have h1 : ∀ S ∈ G, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) ≤ D * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ := by
        intro S hS
        have hSP' : S ⊆ P' := Finset.mem_powerset.1 (Finset.mem_filter.1 hS).1
        have hgate := (Finset.mem_filter.1 hS).2
        have hprodS : ∏ ℓ ∈ S, (ℓ : ℝ) ≤ D := prod_le_of_gateOK (9 * (2 : ℝ) + 1) D (by norm_num) hD1 S
          (fun ℓ hℓ => by exact_mod_cast (hP'mem ℓ (hSP' hℓ)).1.one_lt.le)
          (fun ℓ hℓ => le_trans (hP'mem ℓ (hSP' hℓ)).2.1.le hz'D') hgate
        have e : ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) = (∏ ℓ ∈ S, (ℓ : ℝ)) * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl (fun ℓ hℓ => ?_)
          have : (ℓ : ℝ) ≠ 0 := by exact_mod_cast (hP'mem ℓ (hSP' hℓ)).1.ne_zero
          field_simp
        rw [e]
        exact mul_le_mul_of_nonneg_right hprodS (Finset.prod_nonneg (fun ℓ _ => by positivity))
      have h2 : ∑ S ∈ G, D * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ
          ≤ D * ∑ S ∈ P'.powerset, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun S _ _ => Finset.prod_nonneg (fun ℓ _ => by positivity))
      have h3 : ∑ S ∈ P'.powerset, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ
          = ∏ ℓ ∈ P', (1 + ((Ω ℓ).card : ℝ) / ℓ) := (Finset.prod_one_add P').symm
      have h4 : ∏ ℓ ∈ P', (1 + ((Ω ℓ).card : ℝ) / ℓ) ≤ ∏ ℓ ∈ P', (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ := by
        apply Finset.prod_le_prod₀ (fun ℓ _ => by positivity)
        intro ℓ hℓ
        have hp := hfpos ℓ (hP'P hℓ)
        rw [← one_div, le_div_iff₀ hp]
        nlinarith [sq_nonneg (((Ω ℓ).card : ℝ) / ℓ)]
      have h5 : ∏ ℓ ∈ P', (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ ≤ ∏ ℓ ∈ P, (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ :=
        prod_le_prod_of_subset_one_le hP'P (fun ℓ hℓ => by
          have hp := hfpos ℓ hℓ
          rw [one_le_inv₀ hp]
          have : 0 ≤ ((Ω ℓ).card : ℝ) / ℓ := by positivity
          linarith)
      have h6 : ∏ ℓ ∈ P, (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ = 1 / VP := by
        rw [Finset.prod_inv_distrib, hVPdef, one_div]
      calc ∑ S ∈ G, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ)
          ≤ ∑ S ∈ G, D * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ := Finset.sum_le_sum h1
        _ ≤ D * ∑ S ∈ P'.powerset, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ := h2
        _ = D * ∏ ℓ ∈ P', (1 + ((Ω ℓ).card : ℝ) / ℓ) := by rw [h3]
        _ ≤ D * ∏ ℓ ∈ P, (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ :=
            mul_le_mul_of_nonneg_left (h4.trans h5) (by linarith)
        _ = D / VP := by rw [h6]; ring
    -- `D/V ≤ C₂ X V`
    have hrem2 : D / VP ≤ C₂ * (X * VP) := by
      have hlX : Real.log w ≤ Real.log X := Real.log_le_log (by linarith) hwX
      have hlw : 0 < Real.log w := Real.log_pos (by linarith)
      have hlX0 : 0 < Real.log X := Real.log_pos (by linarith)
      have hVPlowX : Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3)) ≤ VP := by
        refine le_trans ?_ hVPlow
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hlw.le hlX 2)
      have hlogX : Real.log X ≤ 8 * X ^ (1 / 8 : ℝ) := by
        have := Real.log_le_rpow_div hX0.le (show (0 : ℝ) < 1 / 8 by norm_num)
        have e : X ^ (1 / 8 : ℝ) / (1 / 8) = 8 * X ^ (1 / 8 : ℝ) := by ring
        linarith
      have hlog4 : Real.log X ^ 4 ≤ 8 ^ 4 * D := by
        have h := pow_le_pow_left₀ hlX0.le hlogX 4
        have e : (8 * X ^ (1 / 8 : ℝ)) ^ 4 = 8 ^ 4 * D := by
          rw [hDdef, mul_pow, ← Real.rpow_natCast (X ^ (1 / 8 : ℝ)) 4, ← Real.rpow_mul hX0.le]; norm_num
        linarith
      have hDD : D * D = X := by rw [hDdef, ← Real.rpow_add hX0]; norm_num
      have hkey : D * Real.log X ^ 4 ≤ 8 ^ 4 * X := by
        calc D * Real.log X ^ 4 ≤ D * (8 ^ 4 * D) := mul_le_mul_of_nonneg_left hlog4 (by linarith)
          _ = 8 ^ 4 * (D * D) := by ring
          _ = 8 ^ 4 * X := by rw [hDD]
      have hVP2 : (Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2 ≤ VP ^ 2 :=
        pow_le_pow_left₀ (by positivity) hVPlowX 2
      have ha2 : (Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2 * C₂
          = 8 ^ 4 / Real.log X ^ 4 := by
        rw [hC₂]
        have : Real.exp (-(K' / Real.log 3)) ≠ 0 := (Real.exp_pos _).ne'
        field_simp
      have hlow : 8 ^ 4 * X / Real.log X ^ 4 ≤ C₂ * (X * VP) * VP := by
        have h1 : C₂ * X * (Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2
            ≤ C₂ * X * VP ^ 2 := mul_le_mul_of_nonneg_left hVP2 (by positivity)
        have h2 : C₂ * X * (Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2
            = 8 ^ 4 * X / Real.log X ^ 4 := by
          rw [show C₂ * X * (Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2
              = X * ((Real.log 3 ^ 2 / Real.log X ^ 2 * Real.exp (-(K' / Real.log 3))) ^ 2 * C₂) by ring,
            ha2]
          ring
        have h3 : C₂ * X * VP ^ 2 = C₂ * (X * VP) * VP := by ring
        linarith
      have hD' : D ≤ 8 ^ 4 * X / Real.log X ^ 4 := by
        rw [le_div_iff₀ (by positivity)]; linarith
      rw [div_le_iff₀ hVPpos]
      linarith
    -- conclusion
    have hfin1 : X * ((1 + (1 + Kd / Real.log 2) ^ 10) * VP') ≤ C₁ * (X * VP) := by
      calc X * ((1 + (1 + Kd / Real.log 2) ^ 10) * VP') = (X * (1 + (1 + Kd / Real.log 2) ^ 10)) * VP' := by ring
        _ ≤ (X * (1 + (1 + Kd / Real.log 2) ^ 10)) * (38 ^ 2 * Real.exp (K' / Real.log 2) * VP) :=
            mul_le_mul_of_nonneg_left hVP'le (by positivity)
        _ = C₁ * (X * VP) := by rw [hC₁]; ring
    calc (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
        ≤ ((A.filter (fun n => ∀ ℓ ∈ P', n % ℓ ∉ Ω ℓ)).card : ℝ) := by exact_mod_cast hcount1
      _ ≤ ∑ S ∈ G, (-1 : ℝ) ^ S.card * ((A.filter (fun n => ∀ ℓ ∈ S, n % ℓ ∈ Ω ℓ)).card : ℝ) := hbr
      _ ≤ X * ∑ S ∈ G, (-1 : ℝ) ^ S.card * ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) / ℓ
          + ∑ S ∈ G, ∏ ℓ ∈ S, ((Ω ℓ).card : ℝ) := hcnt
      _ ≤ X * ((1 + (1 + Kd / Real.log 2) ^ 10) * VP') + D / VP :=
          add_le_add (mul_le_mul_of_nonneg_left hmain hX0.le) hrem
      _ ≤ C₁ * (X * VP) + C₂ * (X * VP) := add_le_add hfin1 hrem2
      _ = (C₁ + C₂) * (X * VP) := by ring
      _ ≤ C * (X * VP) := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end R

end E3
