import E3.RU1Decomp
import E3.RU1Mertens
import ErdosE0.SurvivalBT
import ErdosE0.MertensProof
import ErdosE0.Analytic

/-!
# Theorem R, U1: Euler products, the Rankin merge and the `ℓ*`-sum

* `thl` bounds (`Q ≥ 16`): `1 ≤ θ_ℓ ≤ 2`, `θ_ℓ − 1 ≤ 2 ℓ^{-1/4}`.
* `sumT_small`: `Σ_{T ⊆ S} h(T)/∏_T(ℓ − 1) ≤ e^{16}`; `sumT_large`: `Σ_{∏T > g} h(T)/∏T ≤ g^{-1/4} ∏_S (1 + 2/ℓ)`.
* `rankin_merge`: `Σ_{d ∣ M_{<l}} d^σ θ(d)/φ(d) ∏_{ℓ<l, ℓ∤d}(1 − 1/(ℓ−1)) ≤ B₂` (`σ = 1/log l`, `B₂` absolute).
* `sum_theta_div`: `Σ_{d ∣ M_{<l}} θ(d)/d ≤ ∏_{ℓ<l}(1 + 4/ℓ)`.
* `lstar_sum`: `Σ_{7≤l≤Y} θ_l/(l−1) · e^{−a log Y/log l} ≤ C_H e^{−a}` (`a ≥ 1`).
-/

namespace E3.R.U1

open Finset Real

/-! ### `θ_ℓ` -/

theorem thl_ge_one {Q : ℕ} (hQ : 1 ≤ Q) (ℓ : ℕ) : 1 ≤ thl Q ℓ := by
  unfold thl
  split_ifs with h
  · have hℓ : (1 : ℝ) < ℓ := by exact_mod_cast (show 1 < ℓ by omega)
    have h0 : 0 < (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have h1 : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hℓ (by norm_num)
    rw [one_le_inv₀ (by linarith)]; linarith
  · exact le_rfl

theorem quarter_le_half {ℓ : ℕ} (hℓ : 16 ≤ ℓ) : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
  have h16 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [← h16]
  exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hℓ) (by norm_num)

theorem thl_sub_le {Q : ℕ} (hQ : 16 ≤ Q) (ℓ : ℕ) : thl Q ℓ - 1 ≤ 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by
  unfold thl
  split_ifs with h
  · have hu := quarter_le_half (ℓ := ℓ) (by omega)
    have hu0 : 0 ≤ (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    set u := (ℓ : ℝ) ^ (-(1 / 4 : ℝ))
    rw [inv_eq_one_div, div_sub_one (by linarith), div_le_iff₀ (by linarith)]
    nlinarith
  · simp only [sub_self]; positivity

theorem thl_le_two {Q : ℕ} (hQ : 16 ≤ Q) (ℓ : ℕ) : thl Q ℓ ≤ 2 := by
  unfold thl
  split_ifs with h
  · have hu := quarter_le_half (ℓ := ℓ) (by omega)
    have hu0 : 0 ≤ (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]; linarith
  · norm_num

theorem thl_sub_zero {Q ℓ : ℕ} (h : ℓ ≤ Q) : thl Q ℓ - 1 = 0 := by
  unfold thl; rw [if_neg (by omega), sub_self]

theorem thetaR_nonneg {Q : ℕ} (hQ : 1 ≤ Q) (g : ℕ) : 0 ≤ thetaR Q g :=
  Finset.prod_nonneg fun ℓ _ => le_trans zero_le_one (thl_ge_one hQ ℓ)

theorem thl_sub_div_le {Q : ℕ} (hQ : 16 ≤ Q) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (thl Q ℓ - 1) / ((ℓ : ℝ) - 1) ≤ 4 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 := thl_sub_le hQ ℓ
  have h0 : 0 ≤ thl Q ℓ - 1 := by linarith [thl_ge_one (by omega : 1 ≤ Q) ℓ]
  have e : (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) = (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) / ℓ := by
    rw [show (-(5 / 4 : ℝ)) = -(1 / 4) + (-1) by norm_num, Real.rpow_add (by linarith),
      Real.rpow_neg_one]; ring
  rw [e, div_le_iff₀ (by linarith)]
  have hq0 : 0 ≤ (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
  have : 4 * ((ℓ : ℝ) ^ (-(1 / 4 : ℝ)) / ℓ) * (ℓ - 1) ≥ 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [ge_iff_le, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith
  linarith

/-- `∏ (1 + x) ≤ exp (∑ x)`. -/
theorem prod_one_add_le_exp {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ 1 + x i) :
    ∏ i ∈ s, (1 + x i) ≤ Real.exp (∑ i ∈ s, x i) := by
  rw [Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun i hi => hx i hi) fun i _ => by
    linarith [Real.add_one_le_exp (x i)]

theorem sum_rpow_five_fourths (S : Finset ℕ) (hS : ∀ n ∈ S, 2 ≤ n) :
    ∑ n ∈ S, (n : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 := by
  have := Erdos10.E0.tail_rpow_five_fourths 1 le_rfl S (fun n hn => by have := hS n hn; omega)
  simpa using this

/-! ### Sums over sets `T` of large primes -/

/-- `h(T) = ∏_{ℓ∈T} (θ_ℓ − 1)`. -/
noncomputable def hT (Q : ℕ) (T : Finset ℕ) : ℝ := ∏ ℓ ∈ T, (thl Q ℓ - 1)

theorem hT_nonneg {Q : ℕ} (hQ : 1 ≤ Q) (T : Finset ℕ) : 0 ≤ hT Q T :=
  Finset.prod_nonneg fun ℓ _ => by linarith [thl_ge_one (by omega : 1 ≤ Q) ℓ]

/-- `∏_{ℓ∈S} θ_ℓ = ∑_{T ⊆ S} h(T)`. -/
theorem prod_thl_eq (Q : ℕ) (S : Finset ℕ) : ∏ ℓ ∈ S, thl Q ℓ = ∑ T ∈ S.powerset, hT Q T := by
  have : ∏ ℓ ∈ S, thl Q ℓ = ∏ ℓ ∈ S, (1 + (thl Q ℓ - 1)) := Finset.prod_congr rfl fun ℓ _ => by ring
  rw [this, Finset.prod_one_add]; rfl

theorem sumT_small {Q : ℕ} (hQ : 16 ≤ Q) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 2 ≤ ℓ) :
    ∑ T ∈ S.powerset, hT Q T / ∏ ℓ ∈ T, ((ℓ : ℝ) - 1) ≤ Real.exp 16 := by
  have e : ∑ T ∈ S.powerset, hT Q T / ∏ ℓ ∈ T, ((ℓ : ℝ) - 1) =
      ∏ ℓ ∈ S, (1 + (thl Q ℓ - 1) / ((ℓ : ℝ) - 1)) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun T _ => by unfold hT; rw [Finset.prod_div_distrib]
  rw [e]
  refine (prod_one_add_le_exp _ _ fun ℓ hℓ => by
    have := div_nonneg (by linarith [thl_ge_one (by omega : 1 ≤ Q) ℓ] : 0 ≤ thl Q ℓ - 1)
      (by have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hS ℓ hℓ
          linarith : (0 : ℝ) ≤ ℓ - 1)
    linarith).trans (Real.exp_le_exp.2 ?_)
  calc ∑ ℓ ∈ S, (thl Q ℓ - 1) / ((ℓ : ℝ) - 1) ≤ ∑ ℓ ∈ S, 4 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) :=
        Finset.sum_le_sum fun ℓ hℓ => thl_sub_div_le hQ (hS ℓ hℓ)
    _ ≤ 4 * 4 := by rw [← Finset.mul_sum]; linarith [sum_rpow_five_fourths S hS]
    _ = 16 := by norm_num

theorem rankin_quarter {P g : ℝ} (hP : 0 < P) (hg : 0 < g) (hgP : g < P) :
    1 / P ≤ g ^ (-(1 / 4 : ℝ)) * P ^ (-(3 / 4 : ℝ)) := by
  have h2 : g ^ (-(1 / 4 : ℝ)) * P ^ (-(3 / 4 : ℝ)) * P = (P / g) ^ (1 / 4 : ℝ) := by
    rw [Real.div_rpow hP.le hg.le, Real.rpow_neg hg.le, Real.rpow_neg hP.le]
    have key : P = P ^ (3 / 4 : ℝ) * P ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hP]; norm_num
    have h3 : 0 < P ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hP _
    have h4 : 0 < g ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hg _
    calc (g ^ (1 / 4 : ℝ))⁻¹ * (P ^ (3 / 4 : ℝ))⁻¹ * P
        = (g ^ (1 / 4 : ℝ))⁻¹ * (P ^ (3 / 4 : ℝ))⁻¹ * (P ^ (3 / 4 : ℝ) * P ^ (1 / 4 : ℝ)) := by
          rw [← key]
      _ = P ^ (1 / 4 : ℝ) / g ^ (1 / 4 : ℝ) := by field_simp
  have h3 : 1 ≤ (P / g) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow (by rw [le_div_iff₀ hg]; linarith) (by norm_num)
  rw [div_le_iff₀ hP, h2]; exact h3

theorem sumT_large {Q : ℕ} (hQ : 16 ≤ Q) (S : Finset ℕ) (hS : ∀ ℓ ∈ S, 2 ≤ ℓ) (g : ℝ) (hg : 0 < g) :
    ∑ T ∈ S.powerset.filter (fun T : Finset ℕ => g < ∏ ℓ ∈ T, (ℓ : ℝ)), hT Q T / ∏ ℓ ∈ T, (ℓ : ℝ) ≤
      g ^ (-(1 / 4 : ℝ)) * ∏ ℓ ∈ S, (1 + 2 / (ℓ : ℝ)) := by
  have hpos : ∀ T ∈ S.powerset, 0 < ∏ ℓ ∈ T, (ℓ : ℝ) := fun T hTm =>
    Finset.prod_pos fun ℓ hℓ => by
      have := hS ℓ (Finset.mem_powerset.1 hTm hℓ)
      exact_mod_cast (show 0 < ℓ by omega)
  have step : ∀ T ∈ S.powerset.filter (fun T : Finset ℕ => g < ∏ ℓ ∈ T, (ℓ : ℝ)),
      hT Q T / ∏ ℓ ∈ T, (ℓ : ℝ) ≤ g ^ (-(1 / 4 : ℝ)) * (hT Q T * ∏ ℓ ∈ T, (ℓ : ℝ) ^ (-(3 / 4 : ℝ))) := by
    intro T hTm
    obtain ⟨hT1, hT2⟩ := Finset.mem_filter.1 hTm
    have hP := hpos T hT1
    rw [← Erdos10.E0.prod_rpow_of_nonneg' T _ (fun ℓ _ => Nat.cast_nonneg _) _]
    have h1 := rankin_quarter hP hg hT2
    calc hT Q T / ∏ ℓ ∈ T, (ℓ : ℝ) = hT Q T * (1 / ∏ ℓ ∈ T, (ℓ : ℝ)) := by ring
      _ ≤ hT Q T * (g ^ (-(1 / 4 : ℝ)) * (∏ ℓ ∈ T, (ℓ : ℝ)) ^ (-(3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (hT_nonneg (by omega : 1 ≤ Q) T)
      _ = _ := by ring
  refine (Finset.sum_le_sum step).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hnn : ∀ T, 0 ≤ hT Q T * ∏ ℓ ∈ T, (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) := fun T =>
    mul_nonneg (hT_nonneg (by omega : 1 ≤ Q) T) (Finset.prod_nonneg fun _ _ => by positivity)
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun T _ _ => hnn T).trans ?_
  have e : ∑ T ∈ S.powerset, hT Q T * ∏ ℓ ∈ T, (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) =
      ∏ ℓ ∈ S, (1 + (thl Q ℓ - 1) * (ℓ : ℝ) ^ (-(3 / 4 : ℝ))) := by
    rw [Finset.prod_one_add]
    exact Finset.sum_congr rfl fun T _ => by unfold hT; rw [Finset.prod_mul_distrib]
  rw [e]
  refine Finset.prod_le_prod₀ (fun ℓ _ => by
    have h1 := thl_ge_one (by omega : 1 ≤ Q) ℓ
    have h2 : 0 ≤ (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
    have := mul_nonneg (sub_nonneg.2 h1) h2
    linarith) fun ℓ hℓ => ?_
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hS ℓ hℓ
  have h1 := thl_sub_le hQ ℓ
  have h0 : 0 ≤ (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) := by positivity
  have e2 : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) * (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / ℓ := by
    rw [← Real.rpow_add (by linarith)]; norm_num; rw [Real.rpow_neg_one, inv_eq_one_div]
  have := mul_le_mul_of_nonneg_right h1 h0
  have e3 : 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) * (ℓ : ℝ) ^ (-(3 / 4 : ℝ)) = 2 / ℓ := by
    rw [mul_assoc, e2]; ring
  linarith

/-! ### Euler products over divisors -/

/-- Primes below `l`. -/
def Lset (l : ℕ) : Finset ℕ := (Finset.range l).filter Nat.Prime

theorem mem_Lset {l ℓ : ℕ} : ℓ ∈ Lset l ↔ ℓ.Prime ∧ ℓ < l := by
  unfold Lset; rw [Finset.mem_filter, Finset.mem_range]; tauto

/-- `∏_{ℓ<l, ℓ∤d} (1 − 1/(ℓ − 1))`. -/
noncomputable def sieveProd (l d : ℕ) : ℝ :=
  ∏ ℓ ∈ (Lset l).filter (fun ℓ => ¬ ℓ ∣ d), (1 - 1 / ((ℓ : ℝ) - 1))

theorem sieve_factor_nonneg {ℓ : ℕ} (hℓ : 2 ≤ ℓ) : 0 ≤ 1 - 1 / ((ℓ : ℝ) - 1) := by
  have : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem sieveProd_nonneg (l d : ℕ) : 0 ≤ sieveProd l d :=
  Finset.prod_nonneg fun ℓ hℓ =>
    sieve_factor_nonneg (mem_Lset.1 (Finset.mem_filter.1 hℓ).1).1.two_le

theorem totient_real {d : ℕ} (hd : d ≠ 0) :
    (d.totient : ℝ) = ∏ ℓ ∈ d.primeFactors, ((ℓ : ℝ) ^ (d.factorization ℓ - 1) * ((ℓ : ℝ) - 1)) := by
  rw [Nat.totient_eq_prod_factorization hd, Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod]
  refine Finset.prod_congr rfl fun ℓ hℓ => ?_
  have := (Nat.prime_of_mem_primeFactors hℓ).one_le
  push_cast [Nat.cast_sub this]; ring

theorem prod_pow_real {d : ℕ} (hd : d ≠ 0) :
    ∏ ℓ ∈ d.primeFactors, (ℓ : ℝ) ^ d.factorization ℓ = d := by
  have := Erdos10.E0.prod_pow_factorization_of_subset hd (subset_refl d.primeFactors)
  exact_mod_cast this

theorem fact_zero_of_not_mem {d ℓ : ℕ} (h : ℓ ∉ d.primeFactors) : d.factorization ℓ = 0 :=
  Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])

theorem fact_ne_zero_of_mem {d ℓ : ℕ} (h : ℓ ∈ d.primeFactors) : d.factorization ℓ ≠ 0 :=
  Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])

/-- Euler factor of the Rankin merge. -/
noncomputable def fR (Q : ℕ) (σ : ℝ) (ℓ k : ℕ) : ℝ :=
  if k = 0 then 1 - 1 / ((ℓ : ℝ) - 1) else thl Q ℓ * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) * ((ℓ : ℝ) ^ σ / ℓ) ^ k

theorem fR_pos_k {Q : ℕ} {σ : ℝ} {ℓ k : ℕ} (hℓ : 2 ≤ ℓ) (hk : k ≠ 0) :
    fR Q σ ℓ k = thl Q ℓ * ((ℓ : ℝ) ^ k) ^ σ / ((ℓ : ℝ) ^ (k - 1) * ((ℓ : ℝ) - 1)) := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  unfold fR
  have key : ((ℓ : ℝ) ^ (j + 1)) ^ σ = ((ℓ : ℝ) ^ σ) ^ (j + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith),
      ← Real.rpow_mul (by linarith), mul_comm]
  rw [if_neg hk, Nat.add_sub_cancel, key, div_pow, pow_succ]
  have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (ℓ : ℝ) ≠ 0 := by linarith
  field_simp
  ring

theorem rankin_identity (Q : ℕ) (σ : ℝ) {L : Finset ℕ} (hL : ∀ ℓ ∈ L, ℓ.Prime) {d : ℕ} (hd : d ≠ 0)
    (hsub : d.primeFactors ⊆ L) :
    (d : ℝ) ^ σ * thetaR Q d / d.totient * ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ∣ d), (1 - 1 / ((ℓ : ℝ) - 1)) =
      ∏ ℓ ∈ L, fR Q σ ℓ (d.factorization ℓ) := by
  rw [← Finset.prod_sdiff hsub]
  have e1 : L \ d.primeFactors = L.filter (fun ℓ => ¬ ℓ ∣ d) := by
    ext ℓ
    simp only [Finset.mem_sdiff, Finset.mem_filter, Nat.mem_primeFactors, not_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun h => h2 (hL ℓ h1) h hd⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ h _ => h2 h⟩
  have e2 : ∏ ℓ ∈ L \ d.primeFactors, fR Q σ ℓ (d.factorization ℓ) =
      ∏ ℓ ∈ L.filter (fun ℓ => ¬ ℓ ∣ d), (1 - 1 / ((ℓ : ℝ) - 1)) := by
    rw [e1]
    refine Finset.prod_congr rfl fun ℓ hℓ => ?_
    have : ℓ ∉ d.primeFactors := by rw [← e1] at hℓ; exact (Finset.mem_sdiff.1 hℓ).2
    unfold fR; rw [fact_zero_of_not_mem this, if_pos rfl]
  have e3 : ∏ ℓ ∈ d.primeFactors, fR Q σ ℓ (d.factorization ℓ) = thetaR Q d * (d : ℝ) ^ σ / d.totient := by
    rw [Finset.prod_congr rfl fun ℓ hℓ =>
      fR_pos_k (Nat.prime_of_mem_primeFactors hℓ).two_le (fact_ne_zero_of_mem hℓ),
      Finset.prod_div_distrib, Finset.prod_mul_distrib, ← thetaR_eq, totient_real hd,
      ← Erdos10.E0.prod_rpow_of_nonneg' _ _ (fun ℓ _ => by positivity), prod_pow_real hd]
  rw [e2, e3]; ring

theorem geom_tail (c θ z : ℝ) (hθ : 0 ≤ θ) (hz0 : 0 ≤ z) (hz1 : z < 1) (hc : 0 ≤ c) (E : ℕ) :
    ∑ k ∈ Finset.range E, (if k = 0 then c else θ * z ^ k) ≤ c + θ * z / (1 - z) := by
  rcases E with _ | E
  · simp only [Finset.range_zero, Finset.sum_empty]; have : 0 ≤ θ * z / (1 - z) := by
      apply div_nonneg (mul_nonneg hθ hz0); linarith
    linarith
  · rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true]
    have hg : ∑ k ∈ Finset.range E, z ^ k ≤ 1 / (1 - z) := by
      have hz1' : z - 1 ≠ 0 := by linarith
      have hz2' : 1 - z ≠ 0 := by linarith
      rw [geom_sum_eq hz1.ne, show (z ^ E - 1) / (z - 1) = (1 - z ^ E) / (1 - z) by
        field_simp; ring]
      apply div_le_div_of_nonneg_right _ (by linarith)
      have := pow_nonneg hz0 E; linarith
    have e : ∑ k ∈ Finset.range E, θ * z ^ (k + 1) = θ * z * ∑ k ∈ Finset.range E, z ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hg (mul_nonneg hθ hz0)
    rw [mul_one_div] at this
    linarith

theorem fR_nonneg {Q : ℕ} (hQ : 1 ≤ Q) (σ : ℝ) (ℓ k : ℕ) : 0 ≤ fR Q σ ℓ k := by
  unfold fR
  split_ifs with hk
  · rcases Nat.lt_or_ge ℓ 2 with h | h
    · interval_cases ℓ <;> norm_num
    · exact sieve_factor_nonneg h
  · have h1 := thl_ge_one hQ ℓ
    have h2 : 0 ≤ (ℓ : ℝ) / ((ℓ : ℝ) - 1) := by
      rcases Nat.lt_or_ge ℓ 2 with h | h
      · interval_cases ℓ <;> norm_num
      · have : (2 : ℝ) ≤ ℓ := by exact_mod_cast h
        apply div_nonneg <;> linarith
    have h3 : 0 ≤ ((ℓ : ℝ) ^ σ / ℓ) ^ k := pow_nonneg (div_nonneg (by positivity) (by positivity)) k
    exact mul_nonneg (mul_nonneg (by linarith) h2) h3

/-- Bound for the local Euler sum. -/
noncomputable def Bbeta (Q : ℕ) (σ : ℝ) (ℓ : ℕ) : ℝ :=
  (1 - 1 / ((ℓ : ℝ) - 1)) + thl Q ℓ * ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) * ((ℓ : ℝ) ^ σ / ℓ) / (1 - (ℓ : ℝ) ^ σ / ℓ)

theorem quarter_root_two : (2 : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 17 / 20 := by
  by_contra h
  push_neg at h
  have h4 := pow_lt_pow_left₀ h (by norm_num) (by norm_num : (4 : ℕ) ≠ 0)
  have e : ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) = 1 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [e] at h4; norm_num at h4

theorem r_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3 / 4) :
    (ℓ : ℝ) ^ σ / ℓ ≤ 17 / 20 := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (ℓ : ℝ) ^ σ ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
  have h2 : (ℓ : ℝ) ^ (3 / 4 : ℝ) / ℓ = (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_sub_one (by linarith)]; norm_num
  have h3 : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by norm_num) hℓ' (by norm_num)
  calc (ℓ : ℝ) ^ σ / ℓ ≤ (ℓ : ℝ) ^ (3 / 4 : ℝ) / ℓ := div_le_div_of_nonneg_right h1 (by linarith)
    _ ≤ 17 / 20 := by rw [h2]; exact h3.trans quarter_root_two

theorem local_sum_le {Q : ℕ} (hQ : 1 ≤ Q) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3 / 4)
    (E : ℕ) : ∑ k ∈ Finset.range E, fR Q σ ℓ k ≤ Bbeta Q σ ℓ := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hr := r_le hℓ hσ0 hσ
  have hr0 : 0 ≤ (ℓ : ℝ) ^ σ / ℓ := div_nonneg (by positivity) (by positivity)
  have := geom_tail (1 - 1 / ((ℓ : ℝ) - 1)) (thl Q ℓ * ((ℓ : ℝ) / ((ℓ : ℝ) - 1))) ((ℓ : ℝ) ^ σ / ℓ)
    (mul_nonneg (by linarith [thl_ge_one hQ ℓ]) (div_nonneg (by linarith) (by linarith))) hr0
    (by linarith) (sieve_factor_nonneg hℓ) E
  unfold Bbeta
  convert this using 1
  rfl

theorem Bbeta_nonneg {Q : ℕ} (hQ : 1 ≤ Q) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ 3 / 4) :
    0 ≤ Bbeta Q σ ℓ :=
  le_trans (Finset.sum_nonneg fun k _ => fR_nonneg hQ σ ℓ k) (local_sum_le hQ hℓ hσ0 hσ 0)

theorem Bbeta_sub_eq {Q : ℕ} {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {σ : ℝ} (hr : (ℓ : ℝ) ^ σ / ℓ < 1) :
    Bbeta Q σ ℓ - 1 = (thl Q ℓ * (ℓ : ℝ) ^ σ / (1 - (ℓ : ℝ) ^ σ / ℓ) - 1) / ((ℓ : ℝ) - 1) := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (ℓ : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (ℓ : ℝ) ≠ 0 := by linarith
  have h3 : 1 - (ℓ : ℝ) ^ σ / ℓ ≠ 0 := by linarith
  unfold Bbeta
  field_simp
  ring

theorem Bbeta_sub_le_coarse {Q : ℕ} (hQ : 16 ≤ Q) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ 3 / 4) : Bbeta Q σ ℓ - 1 ≤ 28 := by
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hr := r_le hℓ hσ0 hσ
  set s := (ℓ : ℝ) ^ σ with hs
  have hs1 : s ≤ ℓ := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (ℓ : ℝ)) (by linarith) (by linarith : σ ≤ 1)
    rwa [Real.rpow_one] at this
  have hs0 : 0 ≤ s := by positivity
  rw [Bbeta_sub_eq hℓ (by linarith)]
  have hθ := thl_le_two hQ ℓ
  have hθ1 := thl_ge_one (by omega : 1 ≤ Q) ℓ
  have h1 : thl Q ℓ * s ≤ 2 * ℓ := by nlinarith
  have h2 : thl Q ℓ * s / (1 - s / ℓ) ≤ 2 * ℓ * (20 / 3) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  rw [div_le_iff₀ (by linarith)]
  nlinarith

theorem Bbeta_sub_le_fine {Q : ℕ} (hQ : 16 ≤ Q) {ℓ : ℕ} (hℓ : 7 ≤ ℓ) {σ : ℝ} (hσ0 : 0 ≤ σ)
    (ht : σ * Real.log ℓ ≤ 1) :
    Bbeta Q σ ℓ - 1 ≤ 2 * Real.exp 1 * (σ * Real.log ℓ) / ℓ +
      (4 * Real.exp 1 + 8 * Real.exp 1 ^ 2) * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
  have hℓ' : (7 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  set e := Real.exp 1 with he
  have he3 : e < 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : 2 < e := by have := Real.exp_one_gt_d9; linarith
  set t := σ * Real.log ℓ
  have ht0 : 0 ≤ t := mul_nonneg hσ0 (Real.log_nonneg (by linarith))
  set s := (ℓ : ℝ) ^ σ with hs
  have hst : s = Real.exp t := by
    rw [hs, Real.rpow_def_of_pos hℓ0, mul_comm]
  have hs1 : s ≤ 1 + t * e := by rw [hst]; exact exp_le_one_add t 1 ht0 ht
  have hse : s ≤ e := by rw [hst]; exact Real.exp_le_exp.2 ht
  have hs_ge : 1 ≤ s := by rw [hst]; exact Real.one_le_exp ht0
  set r := s / ℓ with hr
  have hr0 : 0 ≤ r := div_nonneg (by linarith) hℓ0.le
  have hre : r ≤ e / ℓ := div_le_div_of_nonneg_right hse hℓ0.le
  have hr12 : r ≤ 1 / 2 := by
    refine hre.trans ?_
    rw [div_le_div_iff₀ hℓ0 (by norm_num)]; linarith
  rw [Bbeta_sub_eq (by omega) (by linarith)]
  have hθ := thl_le_two hQ ℓ
  have hθ1 := thl_ge_one (by omega : 1 ≤ Q) ℓ
  have hθs := thl_sub_le hQ ℓ
  -- 1/(1 − r) ≤ 1 + 2r
  have hinv : thl Q ℓ * s / (1 - r) ≤ thl Q ℓ * s * (1 + 2 * r) := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ thl Q ℓ * s := by nlinarith
    have hrr : 1 ≤ (1 + 2 * r) * (1 - r) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hrr this]
  have hN : thl Q ℓ * s / (1 - r) - 1 ≤ t * e + (thl Q ℓ - 1) * e + 4 * e ^ 2 / ℓ := by
    have h1 : thl Q ℓ * s * (2 * r) ≤ 4 * e ^ 2 / ℓ := by
      have : thl Q ℓ * s * (2 * r) ≤ 2 * e * (2 * (e / ℓ)) := by
        apply mul_le_mul (mul_le_mul hθ hse (by linarith) (by norm_num)) (by linarith) (by positivity)
          (by positivity)
      calc thl Q ℓ * s * (2 * r) ≤ 2 * e * (2 * (e / ℓ)) := this
        _ = 4 * e ^ 2 / ℓ := by ring
    have h2 : thl Q ℓ * s - 1 ≤ t * e + (thl Q ℓ - 1) * e := by
      have : thl Q ℓ * s - 1 = (thl Q ℓ - 1) * s + (s - 1) := by ring
      rw [this]
      have : (thl Q ℓ - 1) * s ≤ (thl Q ℓ - 1) * e := mul_le_mul_of_nonneg_left hse (by linarith)
      linarith
    nlinarith
  have hN0 : 0 ≤ thl Q ℓ * s / (1 - r) - 1 := by
    rw [sub_nonneg, le_div_iff₀ (by linarith)]; nlinarith
  have hstep : (thl Q ℓ * s / (1 - r) - 1) / ((ℓ : ℝ) - 1) ≤ 2 * (thl Q ℓ * s / (1 - r) - 1) / ℓ := by
    rw [div_le_div_iff₀ (by linarith) hℓ0]; nlinarith
  refine hstep.trans ?_
  have hq1 : 2 * ((thl Q ℓ - 1) * e) / ℓ ≤ 4 * e * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have e5 : (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) = (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) / ℓ := by
      rw [show (-(5 / 4 : ℝ)) = -(1 / 4) + (-1) by norm_num, Real.rpow_add hℓ0, Real.rpow_neg_one]; ring
    rw [e5]
    have : (thl Q ℓ - 1) * e ≤ 2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) * e := mul_le_mul_of_nonneg_right hθs (by linarith)
    rw [div_le_iff₀ hℓ0]
    calc 2 * ((thl Q ℓ - 1) * e) ≤ 2 * (2 * (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) * e) := by linarith
      _ = 4 * e * ((ℓ : ℝ) ^ (-(1 / 4 : ℝ)) / ℓ) * ℓ := by field_simp; try ring
  have hq2 : 2 * (4 * e ^ 2 / ℓ) / ℓ ≤ 8 * e ^ 2 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have h5 : (ℓ : ℝ) ^ (-(2 : ℝ)) ≤ (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have e2 : (ℓ : ℝ) ^ (-(2 : ℝ)) = 1 / ℓ ^ 2 := by
      rw [Real.rpow_neg hℓ0.le, inv_eq_one_div]; norm_cast
    rw [e2] at h5
    calc 2 * (4 * e ^ 2 / ℓ) / ℓ = 8 * e ^ 2 * (1 / ℓ ^ 2) := by field_simp; try ring
      _ ≤ 8 * e ^ 2 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := mul_le_mul_of_nonneg_left h5 (by positivity)
  calc 2 * (thl Q ℓ * s / (1 - r) - 1) / ℓ ≤ 2 * (t * e + (thl Q ℓ - 1) * e + 4 * e ^ 2 / ℓ) / ℓ :=
        div_le_div_of_nonneg_right (by linarith) hℓ0.le
    _ = 2 * e * t / ℓ + 2 * ((thl Q ℓ - 1) * e) / ℓ + 2 * (4 * e ^ 2 / ℓ) / ℓ := by ring
    _ ≤ 2 * e * t / ℓ + 4 * e * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) + 8 * e ^ 2 * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by linarith
    _ = _ := by ring

theorem log_seven_ge : (4 / 3 : ℝ) ≤ Real.log 7 := by
  have h := Real.log_two_gt_d9
  have e : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h4 : Real.log 4 ≤ Real.log 7 := Real.log_le_log (by norm_num) (by norm_num)
  linarith

theorem sum_log_div_le {l : ℕ} (hl : 2 ≤ l) :
    ∑ ℓ ∈ Lset l, Real.log ℓ / ℓ ≤ Real.log l + Real.log 4 := by
  have e : Lset l = Nat.primesLE (l - 1) := by
    unfold Lset Nat.primesLE Nat.primesBelow; rw [Nat.sub_add_cancel (by omega)]
  rw [e]
  have h1 := Erdos10.MertensProof.S_le (l - 1) (by omega)
  unfold Erdos10.MertensProof.S at h1
  have h2 : Real.log ((l - 1 : ℕ) : ℝ) ≤ Real.log l :=
    Real.log_le_log (by exact_mod_cast (show 0 < l - 1 by omega)) (by exact_mod_cast Nat.sub_le l 1)
  linarith

/-- **Rankin merge** over `g` (fixed `ℓ* = l`, `σ = 1/log l`): an absolute bound. -/
theorem rankin_merge {Q : ℕ} (hQ : 16 ≤ Q) {l : ℕ} (hl7 : 7 ≤ l) (D : Finset ℕ)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ d.primeFactors ⊆ Lset l) :
    ∑ d ∈ D, (d : ℝ) ^ (1 / Real.log l) * thetaR Q d / d.totient * sieveProd l d ≤ Real.exp 400 := by
  set σ := 1 / Real.log l with hσ
  have hlog7 := log_seven_ge
  have hll : Real.log 7 ≤ Real.log l := Real.log_le_log (by norm_num) (by exact_mod_cast hl7)
  have hlpos : 0 < Real.log l := by linarith
  have hσ0 : 0 < σ := by positivity
  have hσ34 : σ ≤ 3 / 4 := by rw [hσ, div_le_iff₀ hlpos]; linarith
  have hQ1 : 1 ≤ Q := by omega
  have hL : ∀ ℓ ∈ Lset l, ℓ.Prime := fun ℓ h => (mem_Lset.1 h).1
  have e : ∀ d ∈ D, (d : ℝ) ^ σ * thetaR Q d / d.totient * sieveProd l d =
      ∏ ℓ ∈ Lset l, fR Q σ ℓ (d.factorization ℓ) :=
    fun d hd => rankin_identity Q σ hL (hD d hd).1 (hD d hd).2
  rw [Finset.sum_congr rfl e]
  refine (Erdos10.E0.euler_bound (Lset l) D hD (fR Q σ) (fR_nonneg hQ1 σ) (Bbeta Q σ)
    (fun ℓ hℓ E => local_sum_le hQ1 (hL ℓ hℓ).two_le hσ0.le hσ34 E)).trans ?_
  have e2 : ∏ ℓ ∈ Lset l, Bbeta Q σ ℓ = ∏ ℓ ∈ Lset l, (1 + (Bbeta Q σ ℓ - 1)) :=
    Finset.prod_congr rfl fun _ _ => by ring
  rw [e2]
  refine (prod_one_add_le_exp _ _ fun ℓ hℓ => by
    linarith [Bbeta_nonneg hQ1 (hL ℓ hℓ).two_le hσ0.le hσ34]).trans (Real.exp_le_exp.2 ?_)
  rw [← Finset.sum_filter_add_sum_filter_not (Lset l) (· < 7)]
  have hsmall : ∑ ℓ ∈ (Lset l).filter (· < 7), (Bbeta Q σ ℓ - 1) ≤ 84 := by
    have hc : ((Lset l).filter (· < 7)).card ≤ 3 := by
      have : (Lset l).filter (· < 7) = (Lset l).filter (· ≤ 6) := Finset.filter_congr fun x _ => by omega
      rw [this]; exact card_small_primes le_rfl hL
    calc _ ≤ ∑ ℓ ∈ (Lset l).filter (· < 7), (28 : ℝ) := Finset.sum_le_sum fun ℓ hℓ =>
          Bbeta_sub_le_coarse hQ (hL ℓ (Finset.mem_filter.1 hℓ).1).two_le hσ0.le hσ34
      _ = 28 * ((Lset l).filter (· < 7)).card := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 28 * 3 := by
          have : (((Lset l).filter (· < 7)).card : ℝ) ≤ 3 := by exact_mod_cast hc
          linarith
      _ = 84 := by norm_num
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  have hlarge : ∑ ℓ ∈ (Lset l).filter (¬ · < 7), (Bbeta Q σ ℓ - 1) ≤
      4 * e + (4 * e + 8 * e ^ 2) * 4 := by
    have hfine : ∀ ℓ ∈ (Lset l).filter (¬ · < 7), Bbeta Q σ ℓ - 1 ≤
        2 * e * σ * (Real.log ℓ / ℓ) + (4 * e + 8 * e ^ 2) * (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) := by
      intro ℓ hℓ
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hℓ
      obtain ⟨hp, hlt⟩ := mem_Lset.1 h1
      have ht : σ * Real.log ℓ ≤ 1 := by
        rw [hσ, one_div_mul_eq_div, div_le_one hlpos]
        exact Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast hlt.le)
      have := Bbeta_sub_le_fine hQ (by omega) hσ0.le ht
      calc _ ≤ _ := this
        _ = _ := by ring
    refine (Finset.sum_le_sum hfine).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : ∑ ℓ ∈ (Lset l).filter (¬ · < 7), Real.log ℓ / ℓ ≤ Real.log l + Real.log 4 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ℓ _ _ =>
        div_nonneg (Real.log_natCast_nonneg ℓ) (Nat.cast_nonneg ℓ)).trans (sum_log_div_le (by omega))
    have h2 : ∑ ℓ ∈ (Lset l).filter (¬ · < 7), (ℓ : ℝ) ^ (-(5 / 4 : ℝ)) ≤ 4 :=
      sum_rpow_five_fourths _ fun ℓ hℓ => (hL ℓ (Finset.mem_filter.1 hℓ).1).two_le
    have hl4 : Real.log 4 ≤ Real.log l := Real.log_le_log (by norm_num) (by exact_mod_cast (show 4 ≤ l by omega))
    have h3 : σ * (Real.log l + Real.log 4) ≤ 2 := by
      rw [hσ, one_div_mul_eq_div, div_le_iff₀ hlpos]; linarith
    have hσe : 0 ≤ 2 * e * σ := by positivity
    have h4 := mul_le_mul_of_nonneg_left h1 hσe
    have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * e + 8 * e ^ 2 by positivity)
    have h6 : 2 * e * σ * (Real.log l + Real.log 4) ≤ 4 * e := by nlinarith
    linarith
  have he1 : e < 2.7182818286 := Real.exp_one_lt_d9
  have he2 : e ^ 2 < 7.39 := by nlinarith
  nlinarith

/-- `Σ_{d} θ(d)/d ≤ ∏_{ℓ ∈ L} (1 + 4/ℓ)` over divisors with prime factors in `L`. -/
theorem sum_theta_div {Q : ℕ} (hQ : 16 ≤ Q) (L D : Finset ℕ) (hL : ∀ ℓ ∈ L, ℓ.Prime)
    (hD : ∀ d ∈ D, d ≠ 0 ∧ d.primeFactors ⊆ L) :
    ∑ d ∈ D, thetaR Q d / d ≤ ∏ ℓ ∈ L, (1 + 4 / (ℓ : ℝ)) := by
  have hQ1 : 1 ≤ Q := by omega
  set f : ℕ → ℕ → ℝ := fun ℓ k => if k = 0 then 1 else thl Q ℓ * (1 / (ℓ : ℝ)) ^ k
  have hf0 : ∀ ℓ k, 0 ≤ f ℓ k := by
    intro ℓ k; simp only [f]; split_ifs
    · norm_num
    · exact mul_nonneg (by linarith [thl_ge_one hQ1 ℓ]) (by positivity)
  have hid : ∀ d ∈ D, thetaR Q d / d = ∏ ℓ ∈ L, f ℓ (d.factorization ℓ) := by
    intro d hd
    obtain ⟨hd0, hsub⟩ := hD d hd
    rw [← Finset.prod_subset hsub (fun ℓ _ hℓ => by simp only [f, fact_zero_of_not_mem hℓ, if_true])]
    rw [Finset.prod_congr rfl fun ℓ hℓ => (show f ℓ (d.factorization ℓ) =
      thl Q ℓ * (1 / (ℓ : ℝ)) ^ d.factorization ℓ by simp only [f, fact_ne_zero_of_mem hℓ, if_false])]
    rw [Finset.prod_mul_distrib, ← thetaR_eq, div_eq_mul_inv]
    congr 1
    rw [← prod_pow_real hd0, ← Finset.prod_inv_distrib]
    simp [one_div, inv_pow]
  rw [Finset.sum_congr rfl hid]
  refine Erdos10.E0.euler_bound L D hD f hf0 _ fun ℓ hℓ E => ?_
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast (hL ℓ hℓ).two_le
  have hz : 1 / (ℓ : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h := geom_tail 1 (thl Q ℓ) (1 / (ℓ : ℝ)) (by linarith [thl_ge_one hQ1 ℓ]) (by positivity) hz
    (by norm_num) E
  refine h.trans ?_
  have hθ := thl_le_two hQ ℓ
  have e : thl Q ℓ * (1 / (ℓ : ℝ)) / (1 - 1 / ℓ) = thl Q ℓ / ((ℓ : ℝ) - 1) := by
    field_simp
  rw [e]
  have : thl Q ℓ / ((ℓ : ℝ) - 1) ≤ 4 / ℓ := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith [thl_ge_one hQ1 ℓ]
  linarith

end E3.R.U1
