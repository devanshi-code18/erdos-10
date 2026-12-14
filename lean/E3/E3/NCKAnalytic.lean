import E3.NCKMain

/-!
# NC_K: analytic lemmas (Mertens consequences, counting primes of a given order)
-/

namespace E3

open Finset Real

lemma exp_neg_le_one_sub_inv (p : ℝ) (hp : 2 ≤ p) : Real.exp (-(1 / (p - 1))) ≤ 1 - 1 / p := by
  have hp1 : 0 < p - 1 := by linarith
  have h := Real.add_one_le_exp (1 / (p - 1))
  have e1 : 1 / (p - 1) + 1 = p / (p - 1) := by field_simp; ring
  rw [e1] at h
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  have : 1 - 1 / p = (p - 1) / p := by field_simp
  rw [this]
  calc (1 : ℝ) = (p - 1) / p * (p / (p - 1)) := by field_simp
    _ ≤ (p - 1) / p * Real.exp (1 / (p - 1)) :=
        mul_le_mul_of_nonneg_left h (div_nonneg hp1.le (by linarith))

lemma Vprod_ge (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    Real.exp (-∑ p ∈ S, 1 / ((p : ℝ) - 1)) ≤ Vprod S := by
  unfold Vprod
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p _ => (Real.exp_pos _).le)
    (fun p hp => exp_neg_le_one_sub_inv p (by exact_mod_cast hS p hp))

lemma prod_one_add_le_exp (S : Finset ℕ) :
    ∏ p ∈ S, (1 + 1 / (p : ℝ)) ≤ Real.exp (∑ p ∈ S, 1 / (p : ℝ)) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun p _ => by positivity)
    (fun p _ => by have := Real.add_one_le_exp (1 / (p : ℝ)); linarith)

lemma inv_sub_one_le (p : ℝ) (hp : 2 ≤ p) : 1 / (p - 1) ≤ 1 / p + 2 / p ^ 2 := by
  have hp1 : 0 < p - 1 := by linarith
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ hp1 (by positivity)]
  nlinarith

/-- `∑_{d ∈ [m, N]} 1/d² ≤ 1/(m-1) - 1/N` for `2 ≤ m ≤ N`. -/
lemma sum_inv_sq_Icc (m : ℕ) (hm : 2 ≤ m) :
    ∀ N : ℕ, m ≤ N → ∑ d ∈ Finset.Icc m N, 1 / (d : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) - 1 / N := by
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    rw [div_sub_div _ _ (by linarith) (by linarith), div_le_div_iff₀ (by positivity) (by nlinarith)]
    nlinarith
  | succ N hmN ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hN1 : (1 : ℝ) ≤ N := by
      have : 1 ≤ N := by omega
      exact_mod_cast this
    have key : 1 / ((N + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (N : ℝ) - 1 / ((N + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

/-- `∑_{d ∈ D} 1/d² ≤ 1/(m-1)` for a finite set `D` of integers `≥ m ≥ 2`. -/
lemma sum_inv_sq_le (D : Finset ℕ) (m : ℕ) (hm : 2 ≤ m) (hD : ∀ d ∈ D, m ≤ d) :
    ∑ d ∈ D, 1 / (d : ℝ) ^ 2 ≤ 1 / ((m : ℝ) - 1) := by
  set N := D.sup id + m with hN
  have hsub : D ⊆ Finset.Icc m N := by
    intro d hd
    rw [Finset.mem_Icc]
    refine ⟨hD d hd, ?_⟩
    have : d ≤ D.sup id := Finset.le_sup (f := id) hd
    omega
  calc ∑ d ∈ D, 1 / (d : ℝ) ^ 2 ≤ ∑ d ∈ Finset.Icc m N, 1 / (d : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ 1 / ((m : ℝ) - 1) - 1 / N := sum_inv_sq_Icc m hm N (by omega)
    _ ≤ 1 / ((m : ℝ) - 1) := by
        have : (0 : ℝ) ≤ 1 / N := by positivity
        linarith

lemma ord2_pos' {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : 0 < ord2 p := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  unfold ord2
  set u := ZMod.unitOfCoprime 2 hc
  have hu : ((u : (ZMod p)ˣ) : ZMod p) = 2 := by simp [u]
  rw [← hu, orderOf_units]
  exact orderOf_pos u

/-- At most `d` odd primes have `ord_p 2 = d` (they divide `2^d - 1`). -/
lemma card_ord_eq_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (d : ℕ) :
    (P.filter (fun p => ord2 p = d)).card ≤ d := by
  set F := P.filter (fun p => ord2 p = d) with hF
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have : F = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro p hp
      rw [hF, mem_filter] at hp
      have := ord2_pos' (hP p hp.1).1 (hP p hp.1).2
      omega
    rw [this]; simp
  have hdvd : ∀ p ∈ F, p ∣ 2 ^ d - 1 := by
    intro p hp
    rw [hF, mem_filter] at hp
    have hpp := (hP p hp.1).1
    have : Fact p.Prime := ⟨hpp⟩
    have h1 : (2 : ZMod p) ^ d = 1 := by rw [← hp.2]; exact pow_orderOf_eq_one _
    have h2 : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      push_cast [Nat.cast_sub this]
      rw [h1]; ring
    exact (ZMod.natCast_eq_zero_iff _ _).1 h2
  have hprod : ∏ p ∈ F, p ∣ 2 ^ d - 1 :=
    Finset.prod_primes_dvd _ (fun p hp => (hP p (mem_filter.1 hp).1).1.prime) hdvd
  have hle : ∏ p ∈ F, p ≤ 2 ^ d - 1 := Nat.le_of_dvd (by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega) hprod
  have hge : 2 ^ F.card ≤ ∏ p ∈ F, p := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod' (fun p hp => (hP p (mem_filter.1 hp).1).1.two_le)
  have : 2 ^ F.card < 2 ^ d := by
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  exact ((Nat.pow_lt_pow_iff_right (by norm_num)).1 this).le

/-- Primes of order at most `Z`: at most `(Z+1)²` of them. -/
lemma card_ord_le_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (Z : ℕ) :
    (P.filter (fun p => ord2 p ≤ Z)).card ≤ (Z + 1) ^ 2 := by
  have h := Finset.card_eq_sum_card_fiberwise (f := fun p => ord2 p) (s := P.filter (fun p => ord2 p ≤ Z))
    (t := Finset.range (Z + 1)) (fun p hp => by
      rw [Finset.mem_coe, mem_filter] at hp; rw [Finset.mem_coe, mem_range]; simp only; omega)
  rw [h]
  calc ∑ d ∈ range (Z + 1), ((P.filter (fun p => ord2 p ≤ Z)).filter (fun p => ord2 p = d)).card
      ≤ ∑ _d ∈ range (Z + 1), (Z + 1) := by
        refine sum_le_sum (fun d hd => ?_)
        rw [mem_range] at hd
        calc ((P.filter (fun p => ord2 p ≤ Z)).filter (fun p => ord2 p = d)).card
            ≤ (P.filter (fun p => ord2 p = d)).card :=
              Finset.card_le_card (fun p hp => by
                simp only [mem_filter] at hp ⊢; exact ⟨hp.1.1, hp.2⟩)
          _ ≤ d := card_ord_eq_le P hP d
          _ ≤ Z + 1 := by omega
    _ = (Z + 1) ^ 2 := by rw [sum_const, card_range, smul_eq_mul]; ring

/-- The Bonferroni bracket against the MS♮ constants:
`c f_r - κ A_odd - ε S ≥ c (∏(1-1/p) - e_{r+1}) - (κ/2 + ε) ∏(1+1/p)`. -/
lemma bracket_ge (T : Finset ℕ) (dep : ℕ) (hdep : Odd dep) (hT : ∀ p ∈ T, 2 ≤ p) (c κ ε : ℝ)
    (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hε : 0 ≤ ε)
    (he : esym (dep + 1) T (fun p => 1 / (p : ℝ)) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ))) :
    c * (∏ p ∈ T, (1 - 1 / (p : ℝ)) - esym (dep + 1) T (fun p => 1 / (p : ℝ)))
        - (κ / 2 + ε) * ∏ p ∈ T, (1 + 1 / (p : ℝ))
      ≤ c * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - ε * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0) := by
  set x : ℕ → ℝ := fun p => 1 / (p : ℝ) with hx
  have hx01 : ∀ p ∈ T, 0 ≤ x p ∧ x p ≤ 1 := by
    intro p hp
    have : (2 : ℝ) ≤ p := by exact_mod_cast hT p hp
    refine ⟨by rw [hx]; positivity, ?_⟩
    rw [hx]; simp only; rw [div_le_one (by linarith)]; linarith
  set Ao := ∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0
  set Sall := ∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0
  set B := bonf dep T x
  have hid : Sall - B = 2 * Ao := by
    unfold B bonf
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun J _ => ?_)
    rw [hx]; simp only
    rw [prod_inv_eq]
    by_cases hd : J.card ≤ dep
    · by_cases hev : Even J.card
      · simp [hd, hev, hev.neg_one_pow]
      · simp only [hd, hev, if_true, not_false_eq_true, and_self,
          (Nat.not_even_iff_odd.1 hev).neg_one_pow]
        ring
    · simp [hd]
  have hSall : Sall ≤ ∏ p ∈ T, (1 + x p) := by
    rw [Finset.prod_one_add]
    refine sum_le_sum (fun J hJ => ?_)
    have hxJ : 0 ≤ ∏ p ∈ J, x p :=
      Finset.prod_nonneg (fun p hp => (hx01 p (Finset.mem_powerset.1 hJ hp)).1)
    split_ifs
    · rw [hx]; simp only; rw [prod_inv_eq]
    · exact hxJ
  have hB : ∏ p ∈ T, (1 - x p) - esym (dep + 1) T x ≤ B := by
    have h1 := prod_le_bonf T x hx01 (dep + 1) (hdep.add_one)
    rw [bonf_succ, (hdep.add_one).neg_one_pow, one_mul] at h1
    unfold B; linarith
  have hBnn : 0 ≤ ∏ p ∈ T, (1 - x p) - esym (dep + 1) T x := by
    rw [hx]; simp only; linarith
  have hAo : Ao = (Sall - B) / 2 := by linarith
  rw [hAo]
  have h1 : c * (∏ p ∈ T, (1 - x p) - esym (dep + 1) T x)
      ≤ (c + κ / 2) * (∏ p ∈ T, (1 - x p) - esym (dep + 1) T x) := by nlinarith
  have h2 : (c + κ / 2) * (∏ p ∈ T, (1 - x p) - esym (dep + 1) T x) ≤ (c + κ / 2) * B :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have h3 : (κ / 2 + ε) * Sall ≤ (κ / 2 + ε) * ∏ p ∈ T, (1 + x p) :=
    mul_le_mul_of_nonneg_left hSall (by positivity)
  have e1 : c * B - κ * ((Sall - B) / 2) - ε * Sall = (c + κ / 2) * B - (κ / 2 + ε) * Sall := by ring
  rw [e1]
  rw [hx] at h1 h2 h3 ⊢
  simp only at h1 h2 h3 ⊢
  linarith

end E3
