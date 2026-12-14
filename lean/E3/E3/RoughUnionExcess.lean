import E3.RInterface
import E3.HeadBT

/-!
# Reciprocal mass of the excess primes

Use a dyadic reciprocal Brun–Titchmarsh bound, then expand the nonnegative
prime-factor weights one at a time. The excess modulus is coprime to all
factors in the expansion except the one removed explicitly.
-/

namespace E3.R

open Finset Filter
open scoped Topology

/-- An absolute constant for the reciprocal Brun–Titchmarsh bound. -/
noncomputable def excessBTConst : ℝ := 4 * (1 + Real.log 3) / Real.log 2

theorem excessBTConst_pos : 0 < excessBTConst := by
  unfold excessBTConst
  have h₂ : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h₃ : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
  positivity

/-- Reciprocal Brun–Titchmarsh in the progression `1` for any modulus at least two,
including composite moduli. The estimate holds on every subset of the progression. -/
theorem reciprocal_AP_le (hBT : E3.BrunTitchmarsh) (P : Finset ℕ) (m : ℕ) (X : ℝ)
    (hm : 2 ≤ m) (hX : 3 ≤ X)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ m ∣ p - 1) :
    (∑ p ∈ P, (1 : ℝ) / p) ≤ excessBTConst * (1 + Real.log (Real.log X)) / m.totient := by
  have hl2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hφ : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < m)
  let J := Nat.log 2 ⌊X⌋₊
  let jf := fun p : ℕ => Nat.log 2 (p / m)
  have hmod (p : ℕ) (hp : p ∈ P) : p % m = 1 := by
    have he := (Nat.modEq_of_dvd' (hP p hp).1.one_lt.le (hP p hp).2.2).symm
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (show 1 < m by omega)] using he
  have hk (p : ℕ) (hp : p ∈ P) : 1 ≤ p / m := by
    have h := Nat.div_add_mod p m
    rw [hmod p hp] at h
    by_contra hh
    have hz : p / m = 0 := Nat.eq_zero_of_not_pos (fun hpos => hh hpos)
    rw [hz, mul_zero, zero_add] at h
    exact (hP p hp).1.ne_one h.symm
  have hmaps : ∀ p ∈ P, jf p ∈ range (J + 1) := by
    intro p hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right ((Nat.div_le_self _ _).trans (Nat.le_floor (hP p hp).2.1))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hblock : ∀ j ∈ range (J + 1), ∑ p ∈ P.filter (fun p => jf p = j), (1 : ℝ) / p
      ≤ 4 / ((m.totient : ℝ) * (j + 1) * Real.log 2) := by
    intro j _
    let S := P.filter (fun p => jf p = j)
    let V : ℝ := (m : ℝ) * 2 ^ (j + 1)
    have hlower (p : ℕ) (hp : p ∈ S) : (m : ℝ) * 2 ^ j ≤ p := by
      obtain ⟨hpP, hj⟩ := mem_filter.mp hp
      have h₁ : 2 ^ j ≤ p / m := by
        rw [← hj]
        exact Nat.pow_log_le_self 2 (by have := hk p hpP; omega)
      have h₂ := Nat.div_add_mod p m
      rw [hmod p hpP] at h₂
      exact_mod_cast ((Nat.mul_le_mul_left m h₁).trans (by omega : m * (p / m) ≤ p))
    have hupper (p : ℕ) (hp : p ∈ S) : p ≤ m * 2 ^ (j + 1) := by
      obtain ⟨hpP, hj⟩ := mem_filter.mp hp
      have h₁ : p / m < 2 ^ (j + 1) := by
        rw [← hj]
        exact Nat.lt_pow_succ_log_self (by decide) _
      have h₂ := Nat.div_add_mod p m
      rw [hmod p hpP] at h₂
      have h₃ := Nat.mul_le_mul_left m (Nat.succ_le_of_lt h₁)
      rw [Nat.mul_succ] at h₃
      omega
    have hsub : S ⊆ (range (⌊V⌋₊ + 1)).filter (fun p => p.Prime ∧ p % m = 1 % m) := by
      intro p hp
      have hpP := (mem_filter.mp hp).1
      refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), (hP p hpP).1, ?_⟩
      · dsimp [V]; exact_mod_cast hupper p hp
      · rw [hmod p hpP, Nat.mod_eq_of_lt (show 1 < m by omega)]
    have hVm : (m : ℝ) < V := by
      have h₂ : (1 : ℝ) < 2 ^ (j + 1) := one_lt_pow₀ (by norm_num) (by omega)
      exact (lt_mul_iff_one_lt_right hm0).mpr h₂
    have hcount : (S.card : ℝ) ≤ 2 * V / (m.totient * Real.log (V / m)) :=
      (by exact_mod_cast card_le_card hsub : (S.card : ℝ) ≤ _).trans
        (hBT m 1 V (by omega) hVm (Nat.coprime_one_left m))
    have hlog : Real.log (V / m) = (j + 1) * Real.log 2 := by
      dsimp [V]
      rw [mul_div_cancel_left₀ _ hm0.ne', Real.log_pow]
      push_cast
      ring
    rw [hlog] at hcount
    calc
      (∑ p ∈ S, (1 : ℝ) / p) ≤ (S.card : ℝ) * (1 / ((m : ℝ) * 2 ^ j)) :=
        sum_le_card_mul (fun p hp => one_div_le_one_div_of_le (by positivity) (hlower p hp))
          (by positivity) le_rfl
      _ ≤ 2 * V / ((m.totient : ℝ) * ((j + 1) * Real.log 2)) * (1 / ((m : ℝ) * 2 ^ j)) :=
        mul_le_mul_of_nonneg_right hcount (by positivity)
      _ = _ := by dsimp [V]; rw [pow_succ]; field_simp; ring
  have hsum : ∑ j ∈ range (J + 1), ∑ p ∈ P.filter (fun p => jf p = j), (1 : ℝ) / p
      ≤ 4 / ((m.totient : ℝ) * Real.log 2) * (1 + Real.log ((J : ℝ) + 1)) := by
    calc
      _ ≤ ∑ j ∈ range (J + 1), 4 / ((m.totient : ℝ) * (j + 1) * Real.log 2) := sum_le_sum hblock
      _ = 4 / ((m.totient : ℝ) * Real.log 2) * ∑ j ∈ range (J + 1), (1 : ℝ) / (j + 1) := by
        rw [mul_sum]; exact sum_congr rfl (fun j _ => by field_simp)
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [Nat.cast_add, Nat.cast_one] using harmonic_real_le (J + 1)
  have hX0 : 0 < X := by linarith
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hJ1 : (J : ℝ) + 1 ≤ 3 * Real.log X := by
    have hfl : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    have h₁ : (2 : ℝ) ^ J ≤ (⌊X⌋₊ : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show ⌊X⌋₊ ≠ 0 by omega)
    have h₂ := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ J) (h₁.trans (Nat.floor_le hX0.le))
    rw [Real.log_pow] at h₂
    have h₃ : Real.log 2 ≥ 1 / 2 := by linarith [Real.log_two_gt_d9]
    have h₄ : (J : ℝ) ≤ 2 * Real.log X := by
      have h := mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg J)
      linarith only [h₂, h]
    linarith only [h₄, hlogX]
  have hlogJ : Real.log ((J : ℝ) + 1) ≤ Real.log 3 + Real.log (Real.log X) := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by positivity) hJ1
  have hloglog := Real.log_nonneg hlogX
  have hlog3 := Real.log_nonneg (show (1 : ℝ) ≤ 3 by norm_num)
  calc
    _ ≤ 4 / ((m.totient : ℝ) * Real.log 2) * (1 + Real.log ((J : ℝ) + 1)) := hsum
    _ ≤ 4 / ((m.totient : ℝ) * Real.log 2) * ((1 + Real.log 3) * (1 + Real.log (Real.log X))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [hlogJ, mul_nonneg hlog3 hloglog]
    _ = _ := by unfold excessBTConst; field_simp

/-- The first prime power of `ℓ` not dividing the small-prime modulus. -/
def excessPower (Y ℓ : ℕ) : ℕ := ℓ ^ ((Mlcm Y).factorization ℓ + 1)

private theorem mlcm_ne_zero (Y : ℕ) : Mlcm Y ≠ 0 := by
  unfold Mlcm
  intro h
  obtain ⟨n, hn, hn0⟩ := Finset.lcm_eq_zero_iff.mp h
  exact (by decide : ¬ 1 ≤ (0 : ℕ)) (hn0 ▸ (mem_Icc.mp hn).1)

private theorem dvd_mlcm {n Y : ℕ} (hn : 1 ≤ n) (hY : n ≤ Y) : n ∣ Mlcm Y :=
  Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hn, hY⟩)

/-- The excess power exceeds the modulus cutoff. -/
theorem excessPower_gt {Y ℓ : ℕ} (hℓ : ℓ.Prime) : Y < excessPower Y ℓ := by
  by_contra! h
  have h₁ : 1 ≤ excessPower Y ℓ := (pow_pos hℓ.pos _)
  have hdiv := dvd_mlcm h₁ h
  have hle := (hℓ.pow_dvd_iff_le_factorization (mlcm_ne_zero Y)).mp hdiv
  omega

/-- When `ℓ` itself is in the small-prime range, the excess power is at least its square. -/
theorem excessPower_sq_le {Y ℓ : ℕ} (hℓ : ℓ.Prime) (hY : ℓ ≤ Y) : ℓ ^ 2 ≤ excessPower Y ℓ := by
  have hp := hℓ.factorization_pos_of_dvd (mlcm_ne_zero Y) (dvd_mlcm hℓ.pos hY)
  exact Nat.pow_le_pow_right hℓ.pos (by omega)

/-- Expanding a further prime factor splits the weighted reciprocal sum into the
old sum and the same sum in the progression at the multiplied modulus. -/
theorem weighted_reciprocal_AP_le (hBT : E3.BrunTitchmarsh) (X : ℝ) (hX : 3 ≤ X)
    (k : ℕ → ℝ) (T : Finset ℕ) (hT : ∀ r ∈ T, r.Prime) (hk : ∀ r ∈ T, 0 ≤ k r)
    (P : Finset ℕ) (m : ℕ) (hm : 2 ≤ m) (hcop : ∀ r ∈ T, m.Coprime r)
    (hP : ∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ m ∣ p - 1) :
    (∑ p ∈ P, (∏ r ∈ T, (1 + if r ∣ p - 1 then k r else 0)) / (p : ℝ)) ≤
      excessBTConst * (1 + Real.log (Real.log X)) / m.totient *
        ∏ r ∈ T, (1 + k r / (r.totient : ℝ)) := by
  induction T using Finset.induction_on generalizing P m with
  | empty => simpa using reciprocal_AP_le hBT P m X hm hX hP
  | @insert r T hr ih =>
    have hrp := hT r (mem_insert_self _ _)
    have hrk := hk r (mem_insert_self _ _)
    have hrc := hcop r (mem_insert_self _ _)
    have hTp : ∀ s ∈ T, s.Prime := fun s hs => hT s (mem_insert_of_mem hs)
    have hTk : ∀ s ∈ T, 0 ≤ k s := fun s hs => hk s (mem_insert_of_mem hs)
    let V := P.filter (fun p => r ∣ p - 1)
    let f := fun p : ℕ => (∏ s ∈ T, (1 + if s ∣ p - 1 then k s else 0)) / (p : ℝ)
    let C := excessBTConst * (1 + Real.log (Real.log X))
    let B := ∏ s ∈ T, (1 + k s / (s.totient : ℝ))
    have hsplit : (∑ p ∈ P, (∏ s ∈ insert r T, (1 + if s ∣ p - 1 then k s else 0)) / (p : ℝ)) =
        (∑ p ∈ P, f p) + k r * ∑ p ∈ V, f p := by
      rw [mul_sum, sum_filter, ← sum_add_distrib]
      apply sum_congr rfl
      intro p _
      rw [prod_insert hr]
      by_cases h : r ∣ p - 1
      · simp [h, f]
        ring
      · simp [h, f]
    have hbase : (∑ p ∈ P, f p) ≤ C / m.totient * B :=
      ih hTp hTk P m hm (fun s hs => hcop s (mem_insert_of_mem hs)) hP
    have hmr : 2 ≤ m * r := hm.trans (by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left m (show 1 ≤ r from hrp.pos))
    have hnew : (∑ p ∈ V, f p) ≤ C / (m * r).totient * B := by
      apply ih hTp hTk V (m * r) hmr
      · intro s hs
        refine Nat.Coprime.mul_left (hcop s (mem_insert_of_mem hs)) ?_
        exact (Nat.coprime_primes hrp (hTp s hs)).mpr (fun he => hr (he.symm ▸ hs))
      · intro p hp
        obtain ⟨hpP, hpr⟩ := mem_filter.mp hp
        obtain ⟨hp', hpX, hpm⟩ := hP p hpP
        exact ⟨hp', hpX, hrc.mul_dvd_of_dvd_of_dvd hpm hpr⟩
    rw [hsplit, prod_insert hr]
    calc
      _ ≤ C / m.totient * B + k r * (C / (m * r).totient * B) :=
        add_le_add hbase (mul_le_mul_of_nonneg_left hnew hrk)
      _ = _ := by
        rw [Nat.totient_mul hrc, Nat.cast_mul]
        rw [← div_div]
        dsimp [C, B]
        ring

private noncomputable def thetaBase : ℝ := (1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹

private noncomputable def thetaIncrement (Q r : ℕ) : ℝ :=
  if Q < r then (r : ℝ) ^ (-(1 / 4 : ℝ)) / (1 - (r : ℝ) ^ (-(1 / 4 : ℝ))) else 0

private theorem quarter_two_lt_one : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := by
  simpa only [Real.one_rpow] using Real.rpow_lt_rpow_of_neg (by norm_num : 0 < (1 : ℝ))
    (by norm_num : (1 : ℝ) < 2) (by norm_num : -(1 / 4 : ℝ) < 0)

private theorem thetaBase_pos : 0 < thetaBase := by
  unfold thetaBase
  exact inv_pos.mpr (sub_pos.mpr quarter_two_lt_one)

private theorem one_le_thetaBase : 1 ≤ thetaBase := by
  unfold thetaBase
  have h : 0 < 1 - (2 : ℝ) ^ (-(1 / 4 : ℝ)) := sub_pos.mpr quarter_two_lt_one
  simpa only [inv_one] using inv_anti₀ h (sub_le_self 1 (by positivity : 0 ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ))))

private theorem theta_factor {r : ℕ} (hr : r.Prime) :
    0 < 1 - (r : ℝ) ^ (-(1 / 4 : ℝ)) ∧ (1 - (r : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ ≤ thetaBase := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have h := Real.rpow_le_rpow_of_nonpos (by norm_num : 0 < (2 : ℝ)) hr₂
    (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  exact ⟨sub_pos.mpr (h.trans_lt quarter_two_lt_one),
    inv_anti₀ (sub_pos.mpr quarter_two_lt_one) (sub_le_sub_left h 1)⟩

private theorem thetaIncrement_nonneg (Q : ℕ) {r : ℕ} (hr : r.Prime) : 0 ≤ thetaIncrement Q r := by
  unfold thetaIncrement
  split
  · exact div_nonneg (by positivity) (theta_factor hr).1.le
  · rfl

private theorem thetaIncrement_le (Q : ℕ) {r : ℕ} (hr : r.Prime) :
    thetaIncrement Q r ≤ thetaBase * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
  unfold thetaIncrement
  split
  · rw [div_eq_mul_inv, mul_comm thetaBase]
    exact mul_le_mul_of_nonneg_left (theta_factor hr).2 (by positivity)
  · have := thetaBase_pos
    positivity

private theorem thetaFactor_eq (Q : ℕ) {r : ℕ} (hr : r.Prime) :
    (if Q < r then (1 - (r : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1) = 1 + thetaIncrement Q r := by
  unfold thetaIncrement
  split_ifs
  · have h := (theta_factor hr).1.ne'
    field_simp
    ring
  · simp

private theorem theta_increment_totient_le (Q : ℕ) {r : ℕ} (hr : r.Prime) :
    thetaIncrement Q r / (r.totient : ℝ) ≤ 2 * thetaBase * (r : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hr₂ : (2 : ℝ) ≤ r := by exact_mod_cast hr.two_le
  have hr₀ : (0 : ℝ) < r := by linarith
  have htot : (r.totient : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.totient_prime hr, Nat.cast_sub hr.one_lt.le, Nat.cast_one]
  have hφ : (r : ℝ) / 2 ≤ r.totient := by rw [htot]; linarith
  have hθ := thetaBase_pos
  calc
    _ ≤ (thetaBase * (r : ℝ) ^ (-(1 / 4 : ℝ))) / (r.totient : ℝ) :=
      div_le_div_of_nonneg_right (thetaIncrement_le Q hr) (by positivity)
    _ ≤ (thetaBase * (r : ℝ) ^ (-(1 / 4 : ℝ))) / ((r : ℝ) / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hφ
    _ = 2 * thetaBase * ((r : ℝ) ^ (-(1 / 4 : ℝ)) / (r : ℝ)) := by ring
    _ = _ := by
      rw [show -(5 / 4 : ℝ) = -(1 / 4 : ℝ) - 1 by norm_num, Real.rpow_sub hr₀, Real.rpow_one]

private theorem theta_euler_bounded : ∃ B : ℝ, 0 < B ∧ ∀ Q : ℕ, ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime) → ∏ r ∈ T, (1 + thetaIncrement Q r / (r.totient : ℝ)) ≤ B := by
  let s := fun n : ℕ => (n : ℝ) ^ (-(5 / 4 : ℝ))
  have hs : Summable s := Real.summable_nat_rpow.mpr (by norm_num)
  refine ⟨Real.exp (2 * thetaBase * ∑' n : ℕ, s n), Real.exp_pos _, fun Q T hT => ?_⟩
  have hθ := thetaBase_pos
  calc
    _ ≤ ∏ r ∈ T, Real.exp (thetaIncrement Q r / (r.totient : ℝ)) := by
      apply prod_le_prod₀
      · intro r hr
        have h := thetaIncrement_nonneg Q (hT r hr)
        positivity
      · intro r _
        simpa only [add_comm] using Real.add_one_le_exp (thetaIncrement Q r / (r.totient : ℝ))
    _ = Real.exp (∑ r ∈ T, thetaIncrement Q r / (r.totient : ℝ)) := by rw [Real.exp_sum]
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      calc
        _ ≤ ∑ r ∈ T, 2 * thetaBase * s r := sum_le_sum (fun r hr => theta_increment_totient_le Q (hT r hr))
        _ = 2 * thetaBase * (∑ r ∈ T, s r) := by rw [mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left (hs.sum_le_tsum T (fun n _ => by dsimp [s]; positivity))
          (by positivity)

private theorem theta_eq_weight (Q M p : ℕ) (hM : M ≠ 0) (hp : p.Prime) :
    thetaR Q (Fp M p) = ∏ r ∈ M.primeFactors, (1 + if r ∣ p - 1 then thetaIncrement Q r else 0) := by
  have hpm : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have heq : (Fp M p).primeFactors = M.primeFactors.filter (fun r => r ∣ p - 1) := by
    rw [Fp, Nat.primeFactors_gcd hpm hM]
    ext r
    simp only [mem_inter, mem_filter, Nat.mem_primeFactors]
    tauto
  rw [thetaR, heq, prod_filter]
  refine prod_congr rfl (fun r hr => ?_)
  by_cases hd : r ∣ p - 1
  · rw [ite_eq_left hd, ite_eq_left hd]
    exact thetaFactor_eq Q (Nat.prime_of_mem_primeFactors hr)
  · simp [hd]

/-- The theta-weighted reciprocal bound in a prime-power progression, with an
absolute constant independent of the removed prime and its exponent. -/
theorem theta_reciprocal_AP_le (hBT : E3.BrunTitchmarsh) :
    ∃ A : ℝ, 0 < A ∧ ∀ (Q M ℓ n : ℕ) (P : Finset ℕ) (X : ℝ),
      ℓ ∈ M.primeFactors → 1 ≤ n → 3 ≤ X →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X ∧ ℓ ^ n ∣ p - 1) →
      (∑ p ∈ P, thetaR Q (Fp M p) / (p : ℝ)) ≤
        A * (1 + Real.log (Real.log X)) / (ℓ ^ n).totient := by
  obtain ⟨B, hB, hEuler⟩ := theta_euler_bounded
  have hθ := thetaBase_pos
  have hC := excessBTConst_pos
  refine ⟨thetaBase * B * excessBTConst, by positivity, fun Q M ℓ n P X hℓ hn hX hP => ?_⟩
  let T := M.primeFactors.erase ℓ
  have hℓp := Nat.prime_of_mem_primeFactors hℓ
  have hM := (Nat.mem_primeFactors.mp hℓ).2.2
  have hTp : ∀ r ∈ T, r.Prime := fun r hr => Nat.prime_of_mem_primeFactors (mem_of_mem_erase hr)
  have hcop : ∀ r ∈ T, (ℓ ^ n).Coprime r := fun r hr =>
    ((Nat.coprime_primes hℓp (hTp r hr)).mpr (ne_of_mem_erase hr).symm).pow_left n
  have hm : 2 ≤ ℓ ^ n := hℓp.two_le.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right hℓp.pos hn)
  have hlX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let C := excessBTConst * (1 + Real.log (Real.log X)) / ((ℓ ^ n).totient : ℝ)
  have hCn : 0 ≤ C := by
    have h := Real.log_nonneg hlX
    dsimp [C]
    positivity
  let g := fun p : ℕ => ∏ r ∈ T, (1 + if r ∣ p - 1 then thetaIncrement Q r else 0)
  have hpoint (p : ℕ) (hp : p ∈ P) : thetaR Q (Fp M p) ≤ thetaBase * g p := by
    rw [theta_eq_weight Q M p hM (hP p hp).1, ← prod_erase_mul _ _ hℓ]
    rw [mul_comm thetaBase]
    have hg : 0 ≤ g p := by
      apply prod_nonneg
      intro r hr
      have h := thetaIncrement_nonneg Q (hTp r hr)
      split <;> positivity
    apply mul_le_mul_of_nonneg_left _ hg
    by_cases hd : ℓ ∣ p - 1
    · rw [ite_eq_left hd, ← thetaFactor_eq Q hℓp]
      split
      · exact (theta_factor hℓp).2
      · exact one_le_thetaBase
    · rw [ite_eq_right hd, add_zero]
      exact one_le_thetaBase
  have hweighted := weighted_reciprocal_AP_le hBT X hX (thetaIncrement Q)
    T hTp (fun r hr => thetaIncrement_nonneg Q (hTp r hr)) P (ℓ ^ n) hm hcop hP
  calc
    _ ≤ thetaBase * ∑ p ∈ P, g p / (p : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum (fun p hp => ?_)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hpoint p hp) (by positivity)
    _ ≤ thetaBase * (C * ∏ r ∈ T, (1 + thetaIncrement Q r / (r.totient : ℝ))) :=
      mul_le_mul_of_nonneg_left hweighted hθ.le
    _ ≤ thetaBase * (C * B) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hEuler Q T hTp) hCn) hθ.le
    _ = _ := by dsimp [C]; ring

private theorem theta_nonneg (Q g : ℕ) : 0 ≤ thetaR Q g := by
  unfold thetaR
  apply prod_nonneg
  intro r hr
  split
  · exact inv_nonneg.mpr (theta_factor (Nat.prime_of_mem_primeFactors hr)).1.le
  · exact zero_le_one

private theorem excess_totient_ge_half {Y ℓ : ℕ} (hℓ : ℓ.Prime) :
    (excessPower Y ℓ : ℝ) / 2 ≤ (excessPower Y ℓ).totient := by
  unfold excessPower
  rw [Nat.totient_prime_pow_succ hℓ]
  push_cast [Nat.cast_sub hℓ.one_lt.le]
  rw [pow_succ]
  have h₂ : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem excess_totient_inv_le {Y ℓ : ℕ} (hY : 0 < Y) (hℓ : ℓ.Prime) (hℓY : ℓ ≤ Y) :
    (1 : ℝ) / (excessPower Y ℓ).totient ≤
      2 * (Y : ℝ) ^ (-(1 / 4 : ℝ)) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let q : ℝ := excessPower Y ℓ
  have hYp : (0 : ℝ) < Y := by exact_mod_cast hY
  have hYq : (Y : ℝ) ≤ q := by
    dsimp [q]
    exact_mod_cast (excessPower_gt hℓ : Y < excessPower Y ℓ).le
  have hqp := hYp.trans_le hYq
  have hℓq : (ℓ : ℝ) ^ 2 ≤ q := by
    dsimp [q]
    exact_mod_cast excessPower_sq_le hℓ hℓY
  have h₁ := Real.rpow_le_rpow_of_nonpos hYp hYq (by norm_num : -(1 / 4 : ℝ) ≤ 0)
  have h₂ : q ^ (-(3 / 4 : ℝ)) ≤ (ℓ : ℝ) ^ (-(3 / 2 : ℝ)) := calc
    _ ≤ ((ℓ : ℝ) ^ (2 : ℕ)) ^ (-(3 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by have := hℓ.pos; positivity) hℓq (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg ℓ)]
      norm_num
  calc
    _ ≤ 1 / (q / 2) := one_div_le_one_div_of_le (by positivity) (excess_totient_ge_half hℓ)
    _ = 2 * (q ^ (-(1 / 4 : ℝ)) * q ^ (-(3 / 4 : ℝ))) := by
      rw [← Real.rpow_add hqp, show -(1 / 4 : ℝ) + -(3 / 4 : ℝ) = -(1 : ℝ) by norm_num,
        Real.rpow_neg hqp.le, Real.rpow_one]
      ring
    _ ≤ 2 * ((Y : ℝ) ^ (-(1 / 4 : ℝ)) * (ℓ : ℝ) ^ (-(3 / 2 : ℝ))) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul h₁ h₂ (by positivity) (by positivity)
    _ = _ := by ring

open Classical in
/-- A uniform weighted excess bound at a fixed cutoff. The quarter power is
sufficient for the limit and avoids splitting the prime sum at a square root. -/
theorem excess_mass_le (hBT : E3.BrunTitchmarsh) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q Y : ℕ) (P : Finset ℕ) (X : ℝ), 0 < Y → 3 ≤ X →
      (∀ p ∈ P, p.Prime ∧ (p : ℝ) ≤ X) →
      (∑ p ∈ P.filter (fun p => ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Y ∧ excessPower Y ℓ ∣ p - 1),
        thetaR Q (Fp (Mlcm Y) p) / (p : ℝ)) ≤ C * (1 + Real.log (Real.log X)) * (Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  obtain ⟨A, hA, hAP⟩ := theta_reciprocal_AP_le hBT
  let u := fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))
  have hu : Summable u := Real.summable_nat_rpow.mpr (by norm_num)
  have hu₀ : ∀ n, 0 ≤ u n := fun n => by dsimp [u]; positivity
  let B := 1 + ∑' n : ℕ, u n
  have hB : 0 < B := by
    have h : 0 ≤ ∑' n : ℕ, u n := tsum_nonneg hu₀
    dsimp [B]
    positivity
  refine ⟨A * (2 * B), by positivity, fun Q Y P X hY hX hP => ?_⟩
  let G := (range (Y + 1)).filter Nat.Prime
  let t := fun p : ℕ => thetaR Q (Fp (Mlcm Y) p) / (p : ℝ)
  have ht (p : ℕ) : 0 ≤ t p := div_nonneg (theta_nonneg _ _) (by positivity)
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  let V := A * (1 + Real.log (Real.log X))
  have hV : 0 ≤ V := by
    have := Real.log_nonneg hlogX
    dsimp [V]
    positivity
  have hsum : ∑ ℓ ∈ G, (1 : ℝ) / (excessPower Y ℓ).totient ≤
      2 * (Y : ℝ) ^ (-(1 / 4 : ℝ)) * B := by
    calc
      _ ≤ ∑ ℓ ∈ G, 2 * (Y : ℝ) ^ (-(1 / 4 : ℝ)) * u ℓ := by
        apply sum_le_sum
        intro ℓ hℓ
        obtain ⟨hℓY, hℓp⟩ := mem_filter.mp hℓ
        exact excess_totient_inv_le hY hℓp (Nat.lt_succ_iff.mp (mem_range.mp hℓY))
      _ = 2 * (Y : ℝ) ^ (-(1 / 4 : ℝ)) * (∑ ℓ ∈ G, u ℓ) := by rw [mul_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (hu.sum_le_tsum G (fun n _ => hu₀ n)).trans (by dsimp [B]; linarith)
  change (∑ p ∈ P.filter _, t p) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ p ∈ P, ∑ ℓ ∈ G, if excessPower Y ℓ ∣ p - 1 then t p else 0 := by
      apply sum_le_sum
      intro p _
      have hn (ℓ : ℕ) : 0 ≤ if excessPower Y ℓ ∣ p - 1 then t p else 0 := by
        split
        · exact ht p
        · rfl
      by_cases hp : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Y ∧ excessPower Y ℓ ∣ p - 1
      · obtain ⟨ℓ, hℓ, hℓY, hdiv⟩ := hp
        have hg : ℓ ∈ G := mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hℓY), hℓ⟩
        have h := single_le_sum (fun r _ => hn r) hg
        simpa only [ite_eq_left (show ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Y ∧ excessPower Y ℓ ∣ p - 1 from
          ⟨ℓ, hℓ, hℓY, hdiv⟩), ite_eq_left hdiv] using h
      · rw [ite_eq_right hp]
        exact sum_nonneg (fun r _ => hn r)
    _ = ∑ ℓ ∈ G, ∑ p ∈ P.filter (fun p => excessPower Y ℓ ∣ p - 1), t p := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ ℓ ∈ G, V / (excessPower Y ℓ).totient := by
      apply sum_le_sum
      intro ℓ hℓ
      obtain ⟨hℓY, hℓp⟩ := mem_filter.mp hℓ
      have hℓY' := Nat.lt_succ_iff.mp (mem_range.mp hℓY)
      have hmem : ℓ ∈ (Mlcm Y).primeFactors := Nat.mem_primeFactors.mpr
        ⟨hℓp, dvd_mlcm hℓp.pos hℓY', mlcm_ne_zero Y⟩
      apply hAP Q (Mlcm Y) ℓ ((Mlcm Y).factorization ℓ + 1) _ X hmem (by omega) hX
      intro p hp
      obtain ⟨hpP, hdiv⟩ := mem_filter.mp hp
      exact ⟨(hP p hpP).1, (hP p hpP).2, hdiv⟩
    _ = V * (∑ ℓ ∈ G, (1 : ℝ) / (excessPower Y ℓ).totient) := by
      rw [mul_sum]
      exact sum_congr rfl (fun ℓ _ => by ring)
    _ ≤ V * (2 * (Y : ℝ) ^ (-(1 / 4 : ℝ)) * B) := mul_le_mul_of_nonneg_left hsum hV
    _ = _ := by dsimp [V]; ring

private theorem ypar_tendsto : Tendsto (fun E : ℕ => (Ypar E : ℝ)) atTop atTop := by
  have hnat : Tendsto (fun E : ℕ => (E : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hnat
  refine tendsto_atTop.mpr (fun y => ?_)
  filter_upwards [hlog.eventually_ge_atTop (4 * (y + 1))] with E hE
  have hf : Real.log (E : ℝ) / 4 < (Ypar E : ℝ) + 1 := Nat.lt_floor_add_one _
  change 4 * (y + 1) ≤ Real.log (E : ℝ) at hE
  linarith only [hE, hf]

open Classical in
/-- The U2 excess-prime mass tends to zero for fixed positive `c ≤ 1/100`. -/
theorem excess_mass_eventually_le (hBT : Erdos10.BrunTitchmarsh) (Q : ℕ) (ε c δ : ℝ)
    (hc : 0 < c) (hc₁ : c ≤ 1 / 100) (hδ : 0 < δ) :
    ∃ E₀ : ℝ, ∀ E : ℕ, E₀ ≤ E →
      (∑ p ∈ (UB E ε c).filter (fun p => ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Ypar E ∧
        ℓ ^ ((Mlcm (Ypar E)).factorization ℓ + 1) ∣ p - 1),
        thetaR Q (Fp (Mlcm (Ypar E)) p) / (p : ℝ)) ≤ δ := by
  classical
  obtain ⟨C, hC, hm⟩ := excess_mass_le (brunTitchmarsh_of_shared hBT)
  have hnat : Tendsto (fun E : ℕ => (E : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hz : ∀ᶠ E : ℕ in atTop, 3 ≤ (E : ℝ) ^ c :=
    ((tendsto_rpow_atTop hc).comp hnat).eventually_ge_atTop 3
  let W : ℝ := C * (2 + Real.log 8)
  have hlog8 : 0 ≤ Real.log (8 : ℝ) := Real.log_nonneg (by norm_num)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlim : Tendsto (fun E : ℕ => W * (Ypar E : ℝ) ^ (-(1 / 8 : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using (tendsto_const_nhds (x := W)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1 / 8 : ℝ))).comp ypar_tendsto)
  have hlogSmall : ∀ᶠ E : ℕ in atTop, Real.log (Ypar E : ℝ) ≤ (Ypar E : ℝ) ^ (1 / 8 : ℝ) := by
    have h := ypar_tendsto.eventually ((isLittleO_log_rpow_atTop
      (by norm_num : 0 < (1 / 8 : ℝ))).bound (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [h, ypar_tendsto.eventually_ge_atTop 1] with E hE hY
    simpa only [Real.norm_of_nonneg (Real.log_nonneg hY), Real.norm_of_nonneg
      (Real.rpow_nonneg (Nat.cast_nonneg (Ypar E)) _), one_mul] using hE
  have hev : ∀ᶠ E : ℕ in atTop,
      (∑ p ∈ (UB E ε c).filter (fun p => ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≤ Ypar E ∧ excessPower (Ypar E) ℓ ∣ p - 1),
        thetaR Q (Fp (Mlcm (Ypar E)) p) / (p : ℝ)) ≤ δ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ), ypar_tendsto.eventually_ge_atTop 1,
      hlogSmall, hz, hlim.eventually (Iio_mem_nhds hδ)] with E hE hY hls hz hsmall
    let Y : ℝ := Ypar E
    let z : ℝ := (E : ℝ) ^ c
    have hYp : 0 < Y := zero_lt_one.trans_le hY
    have hEpos : (0 : ℝ) < E := by exact_mod_cast (zero_lt_one.trans_le hE)
    have hEz : 0 < Real.log z := Real.log_pos (by dsimp [z]; linarith only [hz])
    have hfloor : Real.log (E : ℝ) / 4 < Y + 1 := Nat.lt_floor_add_one _
    have hlogE : Real.log (E : ℝ) ≤ 8 * Y := by linarith only [hfloor, hY]
    have hlogz : Real.log z ≤ Real.log (E : ℝ) := by
      dsimp [z]
      rw [Real.log_rpow hEpos]
      have hlogn : 0 ≤ Real.log (E : ℝ) := Real.log_nonneg (by exact_mod_cast hE)
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (by linarith : c ≤ 1) hlogn
    have hloglog := Real.log_le_log hEz (hlogz.trans hlogE)
    rw [Real.log_mul (by norm_num : (8 : ℝ) ≠ 0) hYp.ne'] at hloglog
    have hry : 1 ≤ Y ^ (1 / 8 : ℝ) := Real.one_le_rpow hY (by norm_num)
    have hplus : 1 + Real.log (Real.log z) ≤ (2 + Real.log 8) * Y ^ (1 / 8 : ℝ) := by
      have hconst := mul_le_mul_of_nonneg_right hry (show 0 ≤ 1 + Real.log 8 by positivity)
      nlinarith only [hloglog, hls, hconst]
    have hP (p : ℕ) (hp : p ∈ UB E ε c) : p.Prime ∧ (p : ℝ) ≤ z := by
      obtain ⟨hpR, hpP⟩ := mem_filter.mp hp
      exact ⟨hpP.1, ((Nat.le_floor_iff (by dsimp [z]; positivity)).mp
        (Nat.lt_succ_iff.mp (mem_range.mp hpR)))⟩
    have hY_nat : 0 < Ypar E := by exact_mod_cast (show (0 : ℝ) < (Ypar E : ℝ) from hYp)
    have hmass := hm Q (Ypar E) (UB E ε c) z hY_nat hz hP
    calc
      _ ≤ C * (1 + Real.log (Real.log z)) * Y ^ (-(1 / 4 : ℝ)) := hmass
      _ ≤ C * ((2 + Real.log 8) * Y ^ (1 / 8 : ℝ)) * Y ^ (-(1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hplus hC.le) (by positivity)
      _ = W * (Y ^ (1 / 8 : ℝ) * Y ^ (-(1 / 4 : ℝ))) := by dsimp [W]; ring
      _ = W * Y ^ (-(1 / 8 : ℝ)) := by
        rw [← Real.rpow_add hYp, show (1 / 8 : ℝ) + -(1 / 4 : ℝ) = -(1 / 8 : ℝ) by norm_num]
      _ ≤ δ := hsmall.le
  obtain ⟨E₀, hE₀⟩ := eventually_atTop.mp hev
  exact ⟨E₀, fun E hE => hE₀ E (by exact_mod_cast hE)⟩

end E3.R
