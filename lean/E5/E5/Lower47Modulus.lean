import E5.Lower47Items

/-! # Size and totient estimates for the covering modulus -/

namespace E5.Lower.Cover47

open Finset

variable (S : Cover47)

lemma W0_pos : 0 < S.W₀ := prod_pos (fun p hp => (S.F_prime p hp).1.pos)
lemma W1_pos : 0 < S.W₁ := prod_pos (fun p hp => (S.item_prime ⟨p,hp⟩).pos)

lemma W0_dvd : S.W₀ ∣ 2^(2^S.m)-1 := by
  unfold W₀ F
  rw [Finset.prod_image S.gamma_injective.injOn,← prod_fermat,← Fin.prod_univ_eq_prod_range]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun j _ => S.gamma_dvd j

lemma W0_log_le (hK : 1 ≤ S.K) (hscale : S.K*2^S.m ≤ S.H)
    (hH : (S.H:ℝ) ≤ Real.log (S.X:ℝ)/Real.log 2) :
    Real.log (S.W₀:ℝ) ≤ Real.log (S.X:ℝ)/S.K := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk : (0:ℝ) < S.K := by exact_mod_cast hK
  have hnat : S.W₀ ≤ 2^(2^S.m) :=
    (Nat.le_of_dvd (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by positivity : 0 < 2^S.m).ne')) S.W0_dvd).trans (Nat.sub_le _ _)
  have hw : (0:ℝ) < S.W₀ := by exact_mod_cast S.W0_pos
  have hlog : Real.log (S.W₀:ℝ) ≤ ((2^S.m:ℕ):ℝ)*Real.log 2 := by
    have h : (S.W₀:ℝ) ≤ ((2^(2^S.m):ℕ):ℝ) := by exact_mod_cast hnat
    have hr := Real.log_le_log hw h
    simpa only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] using hr
  have hK2 : (S.K:ℝ)*((2^S.m:ℕ):ℝ) ≤ S.H := by exact_mod_cast hscale
  have h₂ := (le_div_iff₀ hl₂).1 hH
  apply (le_div_iff₀ hk).2
  have h₁ := mul_le_mul_of_nonneg_right hlog hk.le
  nlinarith only [h₁,h₂,mul_le_mul_of_nonneg_right hK2 hl₂.le]

lemma W_log_split : Real.log (S.W:ℝ) = Real.log 32+Real.log (S.W₀:ℝ)+Real.log (S.W₁:ℝ) := by
  rw [S.W_eq,Nat.cast_mul,Nat.cast_mul]
  have h0 : (S.W₀:ℝ) ≠ 0 := by exact_mod_cast S.W0_pos.ne'
  have h1 : (S.W₁:ℝ) ≠ 0 := by exact_mod_cast S.W1_pos.ne'
  rw [Real.log_mul (mul_ne_zero (by norm_num) h0) h1,Real.log_mul (by norm_num) h0]
  rfl

lemma primeFactors_W : S.W.primeFactors = insert 2 S.primeSet := by
  unfold W
  rw [Nat.primeFactors_mul (by decide) (prod_ne_zero_iff.mpr (fun p hp => (S.primeSet_prime p hp).1.ne_zero)),
    Nat.primeFactors_prod (fun p hp => (S.primeSet_prime p hp).1)]
  have h32 : (32:ℕ).primeFactors = {2} := by
    rw [show (32:ℕ) = 2^5 by decide, Nat.primeFactors_pow 2 (by decide),Nat.prime_two.primeFactors]
  simp [h32]

lemma gamma_ge_pow (s : Fin S.m) : 2^(s.val+1) ≤ S.gamma s := by
  have h := (fermat_prime_order s.val (S.gamma s) (S.gamma_prime s) (S.gamma_dvd s)).2
  by_contra! hlt
  rw [Nat.mod_eq_of_lt hlt] at h
  exact (S.gamma_prime s).ne_one h

private lemma geom47 (m : ℕ) : ∑ j ∈ range m, (1/2:ℝ)^(j+1) = 1 - (1/2:ℝ)^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rw [sum_range_succ,ih]
      simp only [pow_succ]
      ring

lemma fermat_recip_le : ∑ p ∈ S.F, 1/(p:ℝ) ≤ 1 := by
  unfold F
  rw [Finset.sum_image S.gamma_injective.injOn]
  calc
    _ ≤ ∑ s : Fin S.m, (1/2:ℝ)^(s.val+1) := by
      refine sum_le_sum fun s _ => ?_
      have h : ((2:ℝ)^(s.val+1)) ≤ S.gamma s := by exact_mod_cast S.gamma_ge_pow s
      simpa only [div_pow,one_pow] using one_div_le_one_div_of_le (by positivity) h
    _ = 1 - (1/2:ℝ)^S.m := (Fin.sum_univ_eq_sum_range (fun j : ℕ => (1/2:ℝ)^(j+1)) S.m).trans (geom47 S.m)
    _ ≤ _ := sub_le_self _ (by positivity)

lemma modulus_ratio_of_items (B : ℝ) (hB : ∑ p ∈ S.P, 1/(p:ℝ) ≤ B) :
    (S.W:ℝ)/Nat.totient S.W ≤ Real.exp (2*(3/2+B)) := by
  refine (ratio_totient_le S.W S.W_pos).trans (Real.exp_le_exp.mpr ?_)
  rw [S.primeFactors_W,sum_insert (fun h => (S.primeSet_prime 2 h).2 rfl)]
  unfold primeSet
  rw [sum_union S.F_disj_P]
  linarith only [S.fermat_recip_le,hB]

lemma primeFactors_card_le_log (n : ℕ) (hn : 0 < n) : (n.primeFactors.card:ℝ) ≤ Real.log (n:ℝ)/Real.log 2 := by
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp : 2^n.primeFactors.card ≤ ∏ p ∈ n.primeFactors, p := by
    rw [← prod_const]
    exact prod_le_prod' fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le
  have h := hp.trans (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))
  have hr : (2:ℝ)^n.primeFactors.card ≤ n := by exact_mod_cast h
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  exact (le_div_iff₀ hl₂).2 hh

end E5.Lower.Cover47
