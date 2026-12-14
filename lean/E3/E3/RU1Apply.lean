import E3.RU1Mertens

/-!
# Theorem R, U1: the sieve bound on the progression

`sieve_N`: the number of primes `p ∈ [N, N+T)` with `q ∣ p − 1` and `ℓ ∤ p − 1` for `ℓ ∈ L` is at most
`C (T/q) V(w) (q/φ(q)) ∏_{ℓ∈L}(1 − 1/(ℓ−1))`, by the dimension-2 upper sieve (`SieveUpperHR`) on the
progression `n ≡ 1 (mod q)`, sifting `n ≡ 0` (all `ℓ < w`, `ℓ ∤ q`) and `n ≡ 1` (`ℓ ∈ L`).
-/

namespace E3

namespace R

open Finset Real

lemma totient_div_eq_prod (q : ℕ) (hq : 0 < q) :
    (Nat.totient q : ℝ) / q = ∏ ℓ ∈ q.primeFactors, (1 - (1 : ℝ) / ℓ) := by
  have h := Nat.totient_eq_mul_prod_factors q
  have h2 : ((Nat.totient q : ℚ) : ℝ) = ((q * ∏ p ∈ q.primeFactors, (1 - (p : ℚ)⁻¹) : ℚ) : ℝ) := by rw [h]
  push_cast at h2
  rw [h2]
  have hq' : (q : ℝ) ≠ 0 := by positivity
  field_simp

lemma prod_le_prod_of_subset_one_le {S T : Finset ℕ} {f : ℕ → ℝ} (hST : S ⊆ T) (hf : ∀ i ∈ T, 1 ≤ f i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ T, f i := by
  rw [← Finset.prod_sdiff hST]
  have h0 : 0 ≤ ∏ i ∈ S, f i := Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hST hi)))
  have h1 : 1 ≤ ∏ i ∈ T \ S, f i := by
    have h2 : ∏ _i ∈ T \ S, (1 : ℝ) ≤ ∏ i ∈ T \ S, f i :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.mem_sdiff.1 hi).1)
    rwa [Finset.prod_const_one] at h2
  nlinarith

lemma factor_two_le (ℓ : ℝ) (hℓ : 3 ≤ ℓ) :
    (1 - 2 / ℓ)⁻¹ ≤ ((1 - 1 / ℓ)⁻¹) ^ 2 * Real.exp (3 / ℓ ^ 2) := by
  have h1 : 0 < 1 - 2 / ℓ := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have h2 : 0 < 1 - 1 / ℓ := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  have hl0 : ℓ ≠ 0 := by linarith
  have hl1 : ℓ - 1 ≠ 0 := by linarith
  have hl2 : ℓ - 2 ≠ 0 := by linarith
  have e : (1 - 2 / ℓ)⁻¹ = ((1 - 1 / ℓ)⁻¹) ^ 2 * (1 + 1 / (ℓ * (ℓ - 2))) := by
    rw [show 1 - 2 / ℓ = (ℓ - 2) / ℓ by field_simp, show 1 - 1 / ℓ = (ℓ - 1) / ℓ by field_simp,
      inv_div, inv_div]
    field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h3 : 1 / (ℓ * (ℓ - 2)) ≤ 3 / ℓ ^ 2 := by
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]; nlinarith
  have := Real.add_one_le_exp (3 / ℓ ^ 2)
  linarith

lemma sieve_N (hS : SieveUpperHR) : ∃ C : ℝ, 0 < C ∧ ∀ (N T q : ℕ) (L : Finset ℕ) (w : ℝ),
    3 ≤ w → w ≤ (T : ℝ) / q → w ≤ N → 0 < q → 2 ∣ q → (∀ ℓ ∈ q.primeFactors, (ℓ : ℝ) < w) →
    (∀ ℓ ∈ L, ℓ.Prime ∧ ¬ ℓ ∣ q ∧ (ℓ : ℝ) < w) →
    (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
      ≤ C * ((T : ℝ) / q) * (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) *
        ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) := by
  obtain ⟨Bm, Cm, hM⟩ := mertens2
  set K' : ℝ := 2 * (2 * |Cm| + 5) + 6 with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set A₂ : ℝ := K' * Real.exp (K' / Real.log 2) with hA₂
  obtain ⟨C, hC, hsieve⟩ := hS 2 3 A₂ (by norm_num) (by norm_num) (by positivity)
  refine ⟨C, hC, fun N T q L w hw3 hwX hwN hq hq2 hqw hL => ?_⟩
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
  -- hypotheses of the sieve
  have hz2 : (2 : ℝ) ≤ w := by linarith
  have hΩ1 : ∀ ℓ ∈ P, ((Ω ℓ).card : ℝ) / ℓ ≤ 1 - 1 / 3 := by
    intro ℓ hℓ
    have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hPmem ℓ hℓ).2.2.2
    rw [div_le_iff₀ (by linarith)]; linarith [(hΩcard ℓ hℓ).1]
  have hdim : ∀ w' : ℝ, 2 ≤ w' → w' < w →
      ∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹
        ≤ (Real.log w / Real.log w') ^ (2 : ℝ) * (1 + A₂ / Real.log w') := by
    intro w' hw' hw'w
    have hl' : 0 < Real.log w' := Real.log_pos (by linarith)
    have hll : Real.log w' ≤ Real.log w := Real.log_le_log (by linarith) hw'w.le
    have hfac : ∀ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹
        ≤ ((1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 * Real.exp (3 / (ℓ : ℝ) ^ 2) := by
      intro ℓ hℓ
      have hℓP := (Finset.mem_filter.1 hℓ).1
      have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hPmem ℓ hℓP).2.2.2
      have hk := hΩcard ℓ hℓP
      have hmono : (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹ ≤ (1 - 2 / (ℓ : ℝ))⁻¹ := by
        apply inv_anti₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)
        have : ((Ω ℓ).card : ℝ) / ℓ ≤ 2 / ℓ := div_le_div_of_nonneg_right hk.1 (by linarith)
        linarith
      exact hmono.trans (factor_two_le ℓ h3)
    have hsub : P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)) ⊆ primesIco w' w := by
      intro ℓ hℓ
      have hℓP := Finset.mem_filter.1 hℓ
      rw [mem_primesIco (by linarith)]
      exact ⟨(hPmem ℓ hℓP.1).1, hℓP.2, (hPmem ℓ hℓP.1).2.1⟩
    have hge1 : ∀ ℓ ∈ primesIco w' w, (1 : ℝ) ≤ (1 - 1 / (ℓ : ℝ))⁻¹ := by
      intro ℓ hℓ
      have h2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast ((mem_primesIco (by linarith)).1 hℓ).1.two_le
      rw [one_le_inv₀ (by rw [sub_pos, div_lt_one (by linarith)]; linarith)]
      have : 0 ≤ 1 / (ℓ : ℝ) := by positivity
      linarith
    have h1 : ∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹
        ≤ (∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 *
          Real.exp (∑ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), 3 / (ℓ : ℝ) ^ 2) := by
      rw [← Finset.prod_pow, Real.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod₀ (fun ℓ hℓ => by
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hPmem ℓ (Finset.mem_filter.1 hℓ).1).2.2.2
        have : 0 < 1 - ((Ω ℓ).card : ℝ) / ℓ := by
          rw [sub_pos, div_lt_one (by linarith)]; linarith [(hΩcard ℓ (Finset.mem_filter.1 hℓ).1).1]
        positivity) hfac
    have h2 : ∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - 1 / (ℓ : ℝ))⁻¹
        ≤ ∏ ℓ ∈ primesIco w' w, (1 - 1 / (ℓ : ℝ))⁻¹ := by
      exact prod_le_prod_of_subset_one_le hsub (fun ℓ hℓ => hge1 ℓ hℓ)
    have h3 := mprod_inv_le Bm Cm hM w' w hw' hw'w.le
    have h4 : ∑ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), 3 / (ℓ : ℝ) ^ 2 ≤ 6 / Real.log w' := by
      have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun ℓ _ _ => (by positivity : (0 : ℝ) ≤ 3 / (ℓ : ℝ) ^ 2))
      refine hs.trans ?_
      set N' := ⌈w'⌉₊ with hN'
      have hN2 : 2 ≤ N' := by
        have : (2 : ℝ) ≤ N' := le_trans hw' (Nat.le_ceil _)
        exact_mod_cast this
      have hle : ∀ ℓ ∈ primesIco w' w, N' ≤ ℓ := fun ℓ hℓ =>
        Nat.ceil_le.2 ((mem_primesIco (by linarith)).1 hℓ).2.1
      have hb : ∑ ℓ ∈ primesIco w' w, 3 / (ℓ : ℝ) ^ 2 ≤ ∑ ℓ ∈ primesIco w' w, 3 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) := by
        apply Finset.sum_le_sum; intro ℓ hℓ
        have : (2 : ℝ) ≤ ℓ := by exact_mod_cast le_trans hN2 (hle ℓ hℓ)
        rw [div_le_iff₀ (by positivity)]
        have hl1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
        rw [show 3 * (1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1))) * (ℓ : ℝ) ^ 2 = 3 * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) by
          field_simp]
        have : (1 : ℝ) ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
        linarith
      rw [← Finset.mul_sum] at hb
      have hc := E3.HU.sum_inv_mul_pred_le (primesIco w' w) N' hN2 hle
      have hd : 1 / ((N' : ℝ) - 1) ≤ 2 / w' := by
        have hNw : w' ≤ N' := Nat.le_ceil _
        have hNw' : (N' : ℝ) < w' + 1 := Nat.ceil_lt_add_one (by linarith)
        have hN2' : (2 : ℝ) ≤ N' := by exact_mod_cast hN2
        rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
      have he : 2 / w' ≤ 2 / Real.log w' := by
        apply div_le_div_of_nonneg_left (by norm_num) hl'
        have := Real.log_le_sub_one_of_pos (show 0 < w' by linarith); linarith
      calc ∑ ℓ ∈ primesIco w' w, 3 / (ℓ : ℝ) ^ 2 ≤ 3 * ∑ ℓ ∈ primesIco w' w, 1 / ((ℓ : ℝ) * ((ℓ : ℝ) - 1)) := hb
        _ ≤ 3 * (1 / ((N' : ℝ) - 1)) := by linarith
        _ ≤ 3 * (2 / w') := by linarith
        _ ≤ 3 * (2 / Real.log w') := by linarith
        _ = 6 / Real.log w' := by ring
    -- combine
    have hP0 : 0 ≤ ∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - 1 / (ℓ : ℝ))⁻¹ :=
      Finset.prod_nonneg (fun ℓ hℓ => by
        have h3 : (3 : ℝ) ≤ ℓ := by exact_mod_cast (hPmem ℓ (Finset.mem_filter.1 hℓ).1).2.2.2
        have : 0 < 1 - 1 / (ℓ : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
        positivity)
    have hsq : (∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2
        ≤ ((Real.log w / Real.log w') * Real.exp ((2 * |Cm| + 5) / Real.log w')) ^ 2 :=
      pow_le_pow_left₀ hP0 (h2.trans h3) 2
    have hexp : Real.exp (∑ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), 3 / (ℓ : ℝ) ^ 2)
        ≤ Real.exp (6 / Real.log w') := Real.exp_le_exp.2 h4
    have hfin : ((Real.log w / Real.log w') * Real.exp ((2 * |Cm| + 5) / Real.log w')) ^ 2 *
        Real.exp (6 / Real.log w') = (Real.log w / Real.log w') ^ (2 : ℝ) * Real.exp (K' / Real.log w') := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, Real.rpow_two]
      congr 2; rw [hK']; push_cast; ring
    have hexpK : Real.exp (K' / Real.log w') ≤ 1 + A₂ / Real.log w' := by
      have hl2 : Real.log 2 ≤ Real.log w' := Real.log_le_log (by norm_num) hw'
      have h := exp_le_one_add (K' / Real.log w') (K' / Real.log 2) (by positivity)
        (div_le_div_of_nonneg_left hK'0 (Real.log_pos (by norm_num)) hl2)
      rw [hA₂]; rw [show K' * Real.exp (K' / Real.log 2) / Real.log w'
        = K' / Real.log w' * Real.exp (K' / Real.log 2) by ring]
      exact h
    calc ∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - ((Ω ℓ).card : ℝ) / ℓ)⁻¹
        ≤ (∏ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), (1 - 1 / (ℓ : ℝ))⁻¹) ^ 2 *
          Real.exp (∑ ℓ ∈ P.filter (fun ℓ : ℕ => w' ≤ (ℓ : ℝ)), 3 / (ℓ : ℝ) ^ 2) := h1
      _ ≤ ((Real.log w / Real.log w') * Real.exp ((2 * |Cm| + 5) / Real.log w')) ^ 2 *
          Real.exp (6 / Real.log w') := mul_le_mul hsq hexp (by positivity) (by positivity)
      _ = (Real.log w / Real.log w') ^ (2 : ℝ) * Real.exp (K' / Real.log w') := hfin
      _ ≤ (Real.log w / Real.log w') ^ (2 : ℝ) * (1 + A₂ / Real.log w') :=
          mul_le_mul_of_nonneg_left hexpK (Real.rpow_nonneg (div_nonneg (by linarith) hl'.le) _)
  have hcount : ∀ S ⊆ P, |((A.filter (fun n => ∀ p ∈ S, n % p ∈ Ω p)).card : ℝ)
      - (T : ℝ) / q * ∏ p ∈ S, ((Ω p).card : ℝ) / p| ≤ ∏ p ∈ S, ((Ω p).card : ℝ) := by
    intro S hSP
    exact count_ap q N T hq Ω S (fun ℓ hℓ => ⟨(hPmem ℓ (hSP hℓ)).1, (hPmem ℓ (hSP hℓ)).2.2.1, hΩsub ℓ (hSP hℓ)⟩)
  have hmain := hsieve A P Ω ((T : ℝ) / q) w hz2 hwX (fun p hp => ⟨(hPmem p hp).1, (hPmem p hp).2.1⟩)
    hΩsub hΩ1 hdim hcount
  -- the primes are sifted survivors
  have hsubset : (Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)
      ⊆ A.filter (fun n => ∀ p ∈ P, n % p ∉ Ω p) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    obtain ⟨hpI, hpp, hqp, hLp⟩ := hp
    have hpN : (w : ℝ) ≤ p := le_trans hwN (by exact_mod_cast (Finset.mem_Ico.1 hpI).1)
    have hp1 : 1 ≤ p := hpp.one_lt.le
    rw [Finset.mem_filter, hA, Finset.mem_filter]
    refine ⟨⟨hpI, ?_⟩, fun ℓ hℓ => ?_⟩
    · have := (Nat.modEq_iff_dvd' hp1).2 hqp
      exact this.symm
    · have hℓw := (hPmem ℓ hℓ).2.1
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
  have hcard := Finset.card_le_card hsubset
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
  calc (((Finset.Ico N (N + T)).filter (fun p => p.Prime ∧ q ∣ p - 1 ∧ ∀ ℓ ∈ L, ¬ ℓ ∣ p - 1)).card : ℝ)
      ≤ ((A.filter (fun n => ∀ p ∈ P, n % p ∉ Ω p)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ C * ((T : ℝ) / q) * ∏ p ∈ P, (1 - ((Ω p).card : ℝ) / p) := hmain
    _ = C * ((T : ℝ) / q) * (∏ ℓ ∈ primesIco 0 w, (1 - (1 : ℝ) / ℓ)) * ((q : ℝ) / Nat.totient q) *
        ∏ ℓ ∈ L, (1 - (1 : ℝ) / ((ℓ : ℝ) - 1)) := by rw [hprod, hPV]; ring

end R

end E3
