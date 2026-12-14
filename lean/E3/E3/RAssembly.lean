import E3.RInterface
import E3.HUIter
import E3.NCKMertens

/-!
# Theorem R: assembly from the pieces

`theoremR_of : HeadLawR → TailSieveR → CondUpperR → UBAtomR → CompMassR → URestR → U1MassR → TheoremR`.

Choices: `ε₁ = min(1/12, 1/(100 Λ (C_U + 1)))` with `Λ = 1.01 e^{C/100}(2/ρ + 1)`; `K` even above the
head, atom, tail-sieve and upper-sieve thresholds; `c ≤ min(c_T, c_C, 1/100)`; `E = ⌊log₂(n/(4K))⌋`;
roughness exponent `c/2`.
-/

namespace E3

namespace R

open Finset Real

lemma thetaP_ge_one' (Q ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    (1 : ℝ) ≤ (if Q < ℓ then (1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1) := by
  split_ifs
  · have h1 : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < ℓ by omega)) (by norm_num)
    have h0 : 0 < (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos (by positivity) _
    rw [one_le_inv₀ (by linarith)]; linarith
  · exact le_rfl

lemma prod_le_prod_subset_one_le' {S T : Finset ℕ} {f : ℕ → ℝ} (hST : S ⊆ T) (hf : ∀ i ∈ T, 1 ≤ f i) :
    ∏ i ∈ S, f i ≤ ∏ i ∈ T, f i := by
  rw [← Finset.prod_sdiff hST]
  have h0 : 0 ≤ ∏ i ∈ S, f i := Finset.prod_nonneg (fun i hi => le_trans zero_le_one (hf i (hST hi)))
  have h1 : 1 ≤ ∏ i ∈ T \ S, f i := by
    have h2 : ∏ _i ∈ T \ S, (1 : ℝ) ≤ ∏ i ∈ T \ S, f i :=
      Finset.prod_le_prod₀ (fun _ _ => zero_le_one) (fun i hi => hf i (Finset.mem_sdiff.1 hi).1)
    rwa [Finset.prod_const_one] at h2
  nlinarith

lemma thetaR_ge_one (Q g : ℕ) : 1 ≤ thetaR Q g := by
  unfold thetaR
  have h := prod_le_prod_subset_one_le' (S := ∅) (T := g.primeFactors)
    (f := fun ℓ => if Q < ℓ then (1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1) (Finset.empty_subset _)
    (fun ℓ hℓ => thetaP_ge_one' Q ℓ (Nat.prime_of_mem_primeFactors hℓ).two_le)
  simpa using h

lemma thetaR_mono_asm (Q d m : ℕ) (hdm : d ∣ m) (hm : m ≠ 0) : thetaR Q d ≤ thetaR Q m :=
  prod_le_prod_subset_one_le' (Nat.primeFactors_mono hdm hm)
    (fun ℓ hℓ => thetaP_ge_one' Q ℓ (Nat.prime_of_mem_primeFactors hℓ).two_le)

lemma Mlcm_pos' (Y : ℕ) : 1 ≤ Mlcm Y := by
  have : Mlcm Y ≠ 0 := by
    unfold Mlcm; rw [Ne, Finset.lcm_eq_zero_iff]; simp
  omega

/-- Head primes see only `β`. -/
lemma head_shift {K : ℕ} (q M : ℕ) (hq : ord2 q ∣ M) (β j : Fin K → ℕ) :
    (∑ i, 2 ^ (β i + 1 + M * j i)) % q = (∑ i, 2 ^ (β i + 1)) % q := by
  rw [← ZMod.natCast_eq_natCast_iff']
  push_cast
  congr 1
  funext i
  have h1 : (2 : ZMod q) ^ M = 1 := orderOf_dvd_iff_pow_eq_one.1 hq
  rw [pow_add, pow_mul, h1, one_pow, mul_one]

lemma not_dvd_of_mod_ne {n s p : ℕ} (hs : s ≤ n) (h : s % p ≠ n % p) : ¬ p ∣ n - s := by
  intro hdvd
  apply h
  have := (Nat.modEq_iff_dvd' hs).2 hdvd
  exact this

lemma probJ_nonneg_asm {K : ℕ} (J : ℕ) (ev : (Fin K → ℕ) → Prop) [DecidablePred ev] : 0 ≤ probJ J ev := by
  unfold probJ; positivity

/-- Pointwise inequality of indicators gives the inequality of `j`-probabilities. -/
lemma probJ_sub_le {K : ℕ} (J : ℕ) (A B : (Fin K → ℕ) → Prop) [DecidablePred A] [DecidablePred B]
    (U : Finset ℕ) (C : ℕ → (Fin K → ℕ) → Prop) [∀ p, DecidablePred (C p)]
    (h : ∀ j, (if B j then (1 : ℝ) else 0) - ∑ p ∈ U, (if C p j then (1 : ℝ) else 0) ≤ if A j then 1 else 0) :
    probJ J B - ∑ p ∈ U, probJ J (C p) ≤ probJ J A := by
  unfold probJ
  have hJ : (0 : ℝ) ≤ (J : ℝ) ^ K := by positivity
  simp only [Finset.card_filter]
  push_cast
  rw [← Finset.sum_div, div_sub_div_same]
  apply div_le_div_of_nonneg_right _ hJ
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum (fun j _ => h j)

lemma tail_count_small (B c : ℝ) (hc0 : 0 < c) (hc : c ≤ 1 / 100) : ∃ EV : ℝ, ∀ E : ℕ, EV ≤ E →
    3 ≤ (E : ℝ) ^ c ∧ ((E : ℝ) ^ c + 1) * (E : ℝ) ^ (-(1 / 5 : ℝ))
      ≤ 1 / 100 * (Real.exp (-B) / (c * Real.log E)) := by
  set L₀ : ℝ := max (2 / c) ((Real.log 20 + |B|) / (9 / 100)) + 1 with hL₀
  refine ⟨Real.exp L₀, fun E hE => ?_⟩
  have hEpos : (0 : ℝ) < E := lt_of_lt_of_le (Real.exp_pos _) hE
  have hlE : L₀ ≤ Real.log E := by rw [← Real.exp_le_exp, Real.exp_log hEpos]; exact hE
  have hl1 : 2 / c ≤ Real.log E := by
    have := le_max_left (2 / c) ((Real.log 20 + |B|) / (9 / 100)); linarith
  have hl2 : (Real.log 20 + |B|) / (9 / 100) ≤ Real.log E := by
    have := le_max_right (2 / c) ((Real.log 20 + |B|) / (9 / 100)); linarith
  have hlpos : 0 < Real.log E := lt_of_lt_of_le (by positivity) hl1
  have hE1 : (1 : ℝ) ≤ E := by
    have := Real.add_one_le_exp (Real.log E); rw [Real.exp_log hEpos] at this; linarith
  have hpow : ∀ x : ℝ, (E : ℝ) ^ x = Real.exp (x * Real.log E) := fun x => by
    rw [Real.rpow_def_of_pos hEpos, mul_comm]
  have h3 : 3 ≤ (E : ℝ) ^ c := by
    rw [hpow]
    have : Real.log 3 ≤ c * Real.log E := by
      have h1 : Real.log 3 ≤ 2 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
      have h2 : 2 ≤ c * Real.log E := by
        have := (div_le_iff₀ hc0).1 hl1; linarith [mul_comm c (Real.log E)]
      linarith
    calc (3 : ℝ) = Real.exp (Real.log 3) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.2 this
  refine ⟨h3, ?_⟩
  have hEc1 : 1 ≤ (E : ℝ) ^ c := by linarith
  have hlogE : Real.log E ≤ (E : ℝ) ^ (1 / 10 : ℝ) / (1 / 10) :=
    Real.log_le_rpow_div hEpos.le (by norm_num)
  -- LHS ≤ 2 E^{c - 1/5}
  have hL : ((E : ℝ) ^ c + 1) * (E : ℝ) ^ (-(1 / 5 : ℝ)) ≤ 2 * ((E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ))) := by
    have : 0 ≤ (E : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
    nlinarith
  rw [show (1 / 100 : ℝ) * (Real.exp (-B) / (c * Real.log E)) = Real.exp (-B) / (100 * c * Real.log E) by
    field_simp]
  rw [le_div_iff₀ (by positivity)]
  have hprod : (E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ)) * (E : ℝ) ^ (1 / 10 : ℝ) ≤ (E : ℝ) ^ (-(9 / 100 : ℝ)) := by
    rw [← Real.rpow_add hEpos, ← Real.rpow_add hEpos]
    exact Real.rpow_le_rpow_of_exponent_le hE1 (by linarith)
  have hexpB : 20 * (E : ℝ) ^ (-(9 / 100 : ℝ)) ≤ Real.exp (-B) := by
    rw [hpow]
    have h1 : Real.log 20 + |B| ≤ 9 / 100 * Real.log E := by
      rw [div_le_iff₀ (by norm_num)] at hl2; linarith
    have h2 : Real.log 20 + (-(9 / 100) * Real.log E) ≤ -B := by
      have := le_abs_self B; linarith
    calc 20 * Real.exp (-(9 / 100) * Real.log E) = Real.exp (Real.log 20 + -(9 / 100) * Real.log E) := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
      _ ≤ Real.exp (-B) := Real.exp_le_exp.2 h2
  have hc1 : 100 * c ≤ 1 := by linarith
  have hEcm : 0 ≤ (E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ)) := by positivity
  calc ((E : ℝ) ^ c + 1) * (E : ℝ) ^ (-(1 / 5 : ℝ)) * (100 * c * Real.log E)
      ≤ 2 * ((E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ))) * (100 * c * Real.log E) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
    _ ≤ 2 * ((E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ))) * (1 * ((E : ℝ) ^ (1 / 10 : ℝ) / (1 / 10))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul hc1 hlogE hlpos.le (by norm_num)
    _ = 20 * ((E : ℝ) ^ c * (E : ℝ) ^ (-(1 / 5 : ℝ)) * (E : ℝ) ^ (1 / 10 : ℝ)) := by ring
    _ ≤ 20 * (E : ℝ) ^ (-(9 / 100 : ℝ)) := by linarith
    _ ≤ Real.exp (-B) := hexpB

/-- Pointwise step: on the head event, avoiding `P` and `U` is implied by avoiding `P` and no
union-bound prime being hit while `P'_p` is avoided. -/
lemma pw_bound {K : ℕ} (J : ℕ) (G : Prop) [Decidable G] (AP : (Fin K → ℕ) → Prop) [DecidablePred AP]
    (U : Finset ℕ) (hit Pp : ℕ → (Fin K → ℕ) → Prop) [∀ p, DecidablePred (hit p)]
    [∀ p, DecidablePred (Pp p)] (hPp : ∀ p ∈ U, ∀ j, AP j → Pp p j) :
    (if G then (1 : ℝ) else 0) * (probJ J AP - ∑ p ∈ U, probJ J (fun j => hit p j ∧ Pp p j))
      ≤ probJ J (fun j => G ∧ AP j ∧ ∀ p ∈ U, ¬ hit p j) := by
  split_ifs with hG
  · rw [one_mul]
    apply probJ_sub_le
    intro j
    have hs0 : 0 ≤ ∑ p ∈ U, (if hit p j ∧ Pp p j then (1 : ℝ) else 0) :=
      Finset.sum_nonneg (fun _ _ => by split_ifs <;> norm_num)
    by_cases hAP : AP j
    · by_cases hAU : ∀ p ∈ U, ¬ hit p j
      · rw [if_pos hAP, if_pos ⟨hG, hAP, hAU⟩]; linarith
      · push_neg at hAU
        obtain ⟨p, hpU, hph⟩ := hAU
        have h1 : (1 : ℝ) ≤ ∑ p ∈ U, (if hit p j ∧ Pp p j then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun p => (if hit p j ∧ Pp p j then (1 : ℝ) else 0))
            (fun _ _ => by split_ifs <;> norm_num) hpU
          simp only [if_pos (show hit p j ∧ Pp p j from ⟨hph, hPp p hpU j hAP⟩)] at this
          exact this
        rw [if_pos hAP]
        have : (0 : ℝ) ≤ if (G ∧ AP j ∧ ∀ p ∈ U, ¬ hit p j) then 1 else 0 := by split_ifs <;> norm_num
        linarith
    · rw [if_neg hAP]
      have : (0 : ℝ) ≤ if (G ∧ AP j ∧ ∀ p ∈ U, ¬ hit p j) then 1 else 0 := by split_ifs <;> norm_num
      linarith
  · rw [zero_mul]; exact probJ_nonneg_asm J _

/-- The averaged inequality, in abstract form. -/
lemma avg_bound {ι : Type} [Fintype ι] (ν : ι → ℝ) (hν0 : ∀ β, 0 ≤ ν β) (hν1 : ∑ β, ν β = 1)
    (g : ι → ℝ) (hg : ∀ β, 0 ≤ g β ∧ g β ≤ 1) (hνG : 1 / 2 ≤ ∑ β, ν β * g β)
    (U : Finset ℕ) (a good : ι → ℝ) (b h : ι → ℕ → ℝ) (V δ lam : ℝ) (Vp H : ℕ → ℝ)
    (hpw : ∀ β, g β * (a β - ∑ p ∈ U, b β p) ≤ good β)
    (ha : ∀ β, 99 / 100 * V ≤ a β) (hV : 0 ≤ V)
    (hb0 : ∀ β p, 0 ≤ b β p) (hb : ∀ β, ∀ p ∈ U, b β p ≤ 101 / 100 * Vp p * h β p + δ)
    (hh0 : ∀ β p, 0 ≤ h β p) (hH : ∀ p ∈ U, ∑ β, ν β * h β p ≤ H p)
    (hVp : ∀ p ∈ U, Vp p ≤ lam * V) (hVp0 : ∀ p ∈ U, 0 ≤ Vp p) :
    1 / 2 * (99 / 100 * V) - ∑ p ∈ U, (101 / 100 * (lam * V) * H p + δ) ≤ ∑ β, ν β * good β := by
  have h1 : ∀ β, ν β * g β * (99 / 100 * V) - ν β * ∑ p ∈ U, b β p ≤ ν β * good β := by
    intro β
    have hsum0 : 0 ≤ ∑ p ∈ U, b β p := Finset.sum_nonneg (fun p _ => hb0 β p)
    have h2 : g β * (99 / 100 * V) - ∑ p ∈ U, b β p ≤ good β := by
      have h3 := mul_le_mul_of_nonneg_left (ha β) (hg β).1
      have h4 : g β * ∑ p ∈ U, b β p ≤ ∑ p ∈ U, b β p := by nlinarith [(hg β).2]
      nlinarith [hpw β]
    have := mul_le_mul_of_nonneg_left h2 (hν0 β)
    nlinarith
  have h2 := Finset.sum_le_sum (fun β (_ : β ∈ Finset.univ) => h1 β)
  rw [Finset.sum_sub_distrib] at h2
  have hG : 1 / 2 * (99 / 100 * V) ≤ ∑ β, ν β * g β * (99 / 100 * V) := by
    rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hνG (by positivity)
  have hU : ∑ β, ν β * ∑ p ∈ U, b β p ≤ ∑ p ∈ U, (101 / 100 * (lam * V) * H p + δ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum (fun p hp => ?_)
    calc ∑ β, ν β * b β p ≤ ∑ β, ν β * (101 / 100 * Vp p * h β p + δ) :=
          Finset.sum_le_sum (fun β _ => mul_le_mul_of_nonneg_left (hb β p hp) (hν0 β))
      _ = 101 / 100 * Vp p * ∑ β, ν β * h β p + δ := by
          simp_rw [mul_add, Finset.sum_add_distrib]
          rw [← Finset.sum_mul, hν1, one_mul, Finset.mul_sum]
          congr 1
          exact Finset.sum_congr rfl (fun β _ => by ring)
      _ ≤ 101 / 100 * (lam * V) * H p + δ := by
          have hs0 : 0 ≤ ∑ β, ν β * h β p := Finset.sum_nonneg (fun β _ => mul_nonneg (hν0 β) (hh0 β p))
          have hH0 : 0 ≤ H p := le_trans hs0 (hH p hp)
          have := mul_le_mul (hVp p hp) (hH p hp) hs0 (by nlinarith [hVp0 p hp, hVp p hp])
          nlinarith [hVp0 p hp]
  linarith

lemma two_dvd_sum_pow {K : ℕ} (a : Fin K → ℕ) (ha : ∀ i, 1 ≤ a i) : 2 ∣ ∑ i, 2 ^ a i := by
  apply Finset.dvd_sum
  intro i _
  exact dvd_pow_self 2 (by have := ha i; omega)

set_option maxHeartbeats 4000000 in
open Classical in
/-- **Theorem R** from the pieces. -/
theorem theoremR_of (hHL : HeadLawR) (hTS : TailSieveR) (hCU : CondUpperR) (hUBA : UBAtomR)
    (hCM : CompMassR) (hUR : URestR) (hU1 : U1MassR) : TheoremR := by
  obtain ⟨Q, ρ, KQ, hQ16, hρ, hHL'⟩ := hHL
  obtain ⟨CU, hCU0, hU1'⟩ := hU1
  obtain ⟨CM, hCM0, hCM'⟩ := hCM
  obtain ⟨KA, CA, hCA, hUBA'⟩ := hUBA
  obtain ⟨Bm, Cm, hMert⟩ := mertens2
  set Λ : ℝ := 101 / 100 * Real.exp (CM / 100) * (2 / ρ + 1) with hΛ
  have hΛpos : 0 < Λ := by positivity
  set ε₁ : ℝ := min (1 / 12) (1 / (100 * Λ * (CU + 1))) with hε₁
  have hε₁pos : 0 < ε₁ := lt_min (by norm_num) (by positivity)
  have hε₁12 : ε₁ ≤ 1 / 12 := min_le_left _ _
  have hε₁Λ : Λ * (CU * ε₁) ≤ 1 / 100 := by
    have h1 : ε₁ ≤ 1 / (100 * Λ * (CU + 1)) := min_le_right _ _
    have h2 : CU * ε₁ ≤ CU * (1 / (100 * Λ * (CU + 1))) := mul_le_mul_of_nonneg_left h1 hCU0
    have h3 : Λ * (CU * (1 / (100 * Λ * (CU + 1)))) = CU / (100 * (CU + 1)) := by
      have : Λ ≠ 0 := hΛpos.ne'
      have : CU + 1 ≠ 0 := by linarith
      field_simp
    have h4 : CU / (100 * (CU + 1)) ≤ 1 / 100 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc Λ * (CU * ε₁) ≤ Λ * (CU * (1 / (100 * Λ * (CU + 1)))) := mul_le_mul_of_nonneg_left h2 hΛpos.le
      _ = CU / (100 * (CU + 1)) := h3
      _ ≤ 1 / 100 := h4
  obtain ⟨KT, hKT⟩ := hTS ε₁ hε₁pos hε₁12
  obtain ⟨KC, hKC⟩ := hCU ε₁ hε₁pos hε₁12
  set K := 2 * (KQ + KA + KT + KC + 1) with hKdef
  have hKe : Even K := ⟨KQ + KA + KT + KC + 1, by omega⟩
  have hK1 : 1 ≤ K := by omega
  have h4K1 : (1 : ℝ) ≤ 4 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  obtain ⟨cT, hcT, hTS'⟩ := hKT K (by omega) hKe
  obtain ⟨cC, hcC, hCU'⟩ := hKC K (by omega) hKe
  set c : ℝ := min (min cT cC) (1 / 100) with hcdef
  have hc0 : 0 < c := lt_min (lt_min hcT hcC) (by norm_num)
  have hcT' : c ≤ cT := le_trans (min_le_left _ _) (min_le_left _ _)
  have hcC' : c ≤ cC := le_trans (min_le_left _ _) (min_le_right _ _)
  have hc100 : c ≤ 1 / 100 := min_le_right _ _
  obtain ⟨ET, hET⟩ := hTS' c hc0 hcT'
  obtain ⟨EC, hEC⟩ := hCU' c hc0 hcC'
  obtain ⟨EM, hEM⟩ := hCM' ε₁ hε₁pos hε₁12 c hc0 hc100
  obtain ⟨ER, hER⟩ := hUR ε₁ hε₁pos hε₁12 Q K CA c (1 / (100 * Λ)) hCA hc0 hc100 (by positivity)
  obtain ⟨EU, hEU⟩ := hU1' ε₁ hε₁pos hε₁12 Q hQ16 c hc0 hc100
  obtain ⟨EV, hEV⟩ := tail_count_small (Bm + |Cm| + 2) c hc0 hc100
  set E₀ : ℝ := max (max (max ET EC) (max EM ER)) (max (max EU EV) (Real.log (4 * K) + 3)) with hE₀
  set e₀ : ℕ := ⌈E₀⌉₊ with he₀
  refine ⟨K, c / 2, by positivity, 4 * K * 2 ^ e₀, fun n hn hodd => ?_⟩
  -- the scale E
  set E := Nat.log 2 (n / (4 * K)) with hEdef
  have h4K : 0 < 4 * K := by omega
  have hnK : 2 ^ e₀ ≤ n / (4 * K) := by
    rw [Nat.le_div_iff_mul_le h4K]; linarith [Nat.mul_comm (4 * K) (2 ^ e₀)]
  have hEe₀ : e₀ ≤ E := Nat.le_log_of_pow_le (by norm_num) hnK
  have hE₀E : E₀ ≤ (E : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hEe₀)
  have hET' : ET ≤ (E : ℝ) := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hE₀E
  have hEC' : EC ≤ (E : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hE₀E
  have hEM' : EM ≤ (E : ℝ) := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hE₀E
  have hER' : ER ≤ (E : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hE₀E
  have hEU' : EU ≤ (E : ℝ) := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hE₀E
  have hEV' : EV ≤ (E : ℝ) := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hE₀E
  have hEL : Real.log (4 * K) + 3 ≤ (E : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hE₀E
  have hEpow : 2 ^ E ≤ n / (4 * K) := Nat.pow_log_le_self 2 (by
    have : 0 < n / (4 * K) := lt_of_lt_of_le (by positivity) hnK
    omega)
  set M := Mlcm (Ypar E) with hMdef
  set J := Jlen E with hJdef
  have hM1 : 1 ≤ M := Mlcm_pos' _
  obtain ⟨ν, hν0, hν1, hνG, hνD⟩ := hHL' K (by omega) hKe M n hM1
  set P := Ptail E ε₁ c with hPdef
  set U := UB E ε₁ c with hUdef
  set V := Vprod P with hVdef
  have hEV2 := hEV E hEV'
  -- V > 0 and V ≥ e^{-(B+|C|+2)}/(c log E)
  have hPprime : ∀ p ∈ P, p.Prime := by
    intro p hp; rw [hPdef, Ptail, Finset.mem_filter] at hp; exact hp.2.1
  have hPle : ∀ p ∈ P, (p : ℝ) ≤ (E : ℝ) ^ c := by
    intro p hp; rw [hPdef, Ptail, Finset.mem_filter, Finset.mem_range] at hp
    have : p ≤ ⌊(E : ℝ) ^ c⌋₊ := by omega
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
  have hVlow : Real.exp (-(Bm + |Cm| + 2)) / (c * Real.log E) ≤ V := by
    have hX3 := hEV2.1
    have hbig : ((P.filter (fun p : ℕ => (E : ℝ) ^ c < (p : ℝ))).card : ℝ) ≤ 0 := by
      have : P.filter (fun p : ℕ => (E : ℝ) ^ c < (p : ℝ)) = ∅ := by
        rw [Finset.filter_eq_empty_iff]; intro p hp; exact not_lt.2 (hPle p hp)
      rw [this]; simp
    have h := Pi_ge Bm Cm hMert P ((E : ℝ) ^ c) 0 hX3 hPprime hbig
    have hEpos : (0 : ℝ) < E := by
      have : 0 ≤ Real.log (4 * K) := Real.log_nonneg h4K1
      linarith
    have hlog : Real.log ((E : ℝ) ^ c) = c * Real.log E := Real.log_rpow hEpos c
    have hlpos : 0 < c * Real.log E := by
      rw [← hlog]; exact Real.log_pos (by linarith)
    refine le_trans (le_of_eq ?_) h
    rw [hlog, show -(Real.log (c * Real.log E) + Bm + |Cm| + 2 + 2 * 0 / (E : ℝ) ^ c)
        = -(Bm + |Cm| + 2) - Real.log (c * Real.log E) by ring, Real.exp_sub, Real.exp_log hlpos]
  have hVpos : 0 < V := by
    refine lt_of_lt_of_le ?_ hVlow
    have hX3 := hEV2.1
    have hlpos : 0 < c * Real.log E := by
      have hEpos : (0 : ℝ) < E := by
        have : 0 ≤ Real.log (4 * K) := Real.log_nonneg h4K1
        linarith
      have : Real.log ((E : ℝ) ^ c) = c * Real.log E := Real.log_rpow hEpos c
      rw [← this]; exact Real.log_pos (by linarith)
    positivity
  -- per-β facts
  have hT : ∀ β : Fin K → Fin M, 99 / 100 * V ≤
      probJ J (fun j => ∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) :=
    fun β => hET E hET' n (fun i => (β i : ℕ))
  have hJ1 : 1 ≤ J := by
    by_contra hJ0
    push_neg at hJ0
    have hJ0' : J = 0 := by omega
    have h := hT (fun _ => ⟨0, by omega⟩)
    have hbox : box K 0 = ∅ := by
      unfold box
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      rw [Fintype.mem_piFinset] at hx
      have := hx ⟨0, by omega⟩
      simp at this
    unfold probJ at h
    rw [hJ0', hbox] at h
    simp at h
    have : 0 < 99 / 100 * V := by positivity
    linarith
  -- per-prime averaged bound
  have hA : ∀ p ∈ U, ∑ β, ν β * probJ J (fun j => hitR p n M (fun i => (β i : ℕ)) j)
      ≤ 2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ) := by
    intro p hp
    have hp' : p ∈ U := hp
    rw [hUdef, UB, Finset.mem_filter] at hp'
    exact hUBA' K (by omega) hKe Q ρ M J n ν hρ hM1 hJ1 hν0 hν1 hνD p hp'.2.1 hp'.2.2.1 hp'.2.2.2.1
  have hVP : ∀ p ∈ U, Vprod (Pprime E ε₁ c p) ≤ Real.exp (CM / 100) * V := by
    intro p hp
    refine le_trans (hEM E hEM' p hp) (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (le_of_lt hVpos))
    have := mul_le_mul_of_nonneg_left hc100 hCM0
    linarith
  -- the main lower bound
  have hS := avg_bound ν hν0 hν1
    (fun β => if headGood M n (fun i => (β i : ℕ)) then (1 : ℝ) else 0)
    (fun β => by split_ifs <;> norm_num)
    (by
      have : ∑ β, ν β * (if headGood M n (fun i => (β i : ℕ)) then (1 : ℝ) else 0)
          = ∑ β, (if headGood M n (fun i => (β i : ℕ)) then ν β else 0) :=
        Finset.sum_congr rfl (fun β _ => by split_ifs <;> ring)
      rw [this]; exact hνG)
    U (fun β => probJ J (fun j => ∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j))
    (fun β => probJ J (fun j => headGood M n (fun i => (β i : ℕ)) ∧
      (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧ ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j))
    (fun β p => probJ J (fun j => hitR p n M (fun i => (β i : ℕ)) j ∧
      ∀ q ∈ Pprime E ε₁ c p, ¬ hitR q n M (fun i => (β i : ℕ)) j))
    (fun β p => probJ J (fun j => hitR p n M (fun i => (β i : ℕ)) j))
    V ((E : ℝ) ^ (-(1 / 5 : ℝ))) (Real.exp (CM / 100))
    (fun p => Vprod (Pprime E ε₁ c p))
    (fun p => 2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ))
    (fun β => pw_bound J _ _ U (fun p j => hitR p n M (fun i => (β i : ℕ)) j)
      (fun p j => ∀ q ∈ Pprime E ε₁ c p, ¬ hitR q n M (fun i => (β i : ℕ)) j)
      (fun p _ j hAP q hq => hAP q (Finset.mem_filter.1 hq).1))
    hT hVpos.le (fun β p => probJ_nonneg_asm J _)
    (fun β p hp => hEC E hEC' n (fun i => (β i : ℕ)) p hp)
    (fun β p => probJ_nonneg_asm J _) hA hVP
    (fun p _ => le_of_lt (by
      unfold Vprod
      exact Finset.prod_pos (fun q hq => by
        have hq2 := (hPprime q (Finset.mem_filter.1 hq).1).two_le
        have : (2 : ℝ) ≤ q := by exact_mod_cast hq2
        rw [sub_pos, div_lt_one (by linarith)]; linarith)))
  -- the subtracted sum is small
  have hUsub : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ ¬ ord2 p ∣ M ∧ (p : ℝ) ≤ (E : ℝ) ^ c := by
    intro p hp
    have hp' := hp
    rw [hUdef, UB, Finset.mem_filter, Finset.mem_range] at hp'
    refine ⟨hp'.2.1, hp'.2.2.1, hp'.2.2.2.1, ?_⟩
    have : p ≤ ⌊(E : ℝ) ^ c⌋₊ := by omega
    exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
  have hθg : ∀ p ∈ U, thetaR Q (Nat.gcd (ord2 p) M) ≤ thetaR Q (Fp M p) := by
    intro p hp
    obtain ⟨hpp, hp2, -, -⟩ := hUsub p hp
    apply thetaR_mono_asm
    · exact Nat.gcd_dvd_gcd_of_dvd_left _ (E3.HU.ord2_dvd_sub_one hpp hp2)
    · unfold Fp; exact Nat.gcd_ne_zero_right (by omega)
  have hURest := hER E hER'
  have hU1b := hEU E hEU'
  rw [← hMdef, ← hJdef, ← hUdef] at hURest
  rw [← hMdef] at hU1b
  set X1 := ∑ p ∈ U1set E ε₁ c, thetaR Q (Fp M p) / p with hX1
  set X2 := ∑ p ∈ U \ U1set E ε₁ c, thetaR Q (Fp M p) / p with hX2
  set X3 := ∑ p ∈ U, thetaR Q (Nat.gcd (ord2 p) M) *
      (CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J)) with hX3
  set X4 := ∑ p ∈ U, 2 * K * (ord2 p : ℝ) / J with hX4
  have hU1U : U1set E ε₁ c ⊆ U := Finset.filter_subset _ _
  have hX12 : ∑ p ∈ U, thetaR Q (Fp M p) / p = X1 + X2 := by
    rw [hX1, hX2, add_comm, Finset.sum_sdiff hU1U]
  have hX1le : X1 ≤ CU * ε₁ := by
    refine le_trans hU1b ?_
    have : Real.exp (-(1 / (4 * ε₁))) ≤ 1 := Real.exp_le_one_iff.2 (by
      have : 0 < 1 / (4 * ε₁) := by positivity
      linarith)
    have h0 : 0 ≤ CU * ε₁ := by positivity
    nlinarith
  have hX2n : 0 ≤ X2 := Finset.sum_nonneg (fun p _ => div_nonneg (le_trans zero_le_one (thetaR_ge_one _ _))
    (Nat.cast_nonneg _))
  have hX3n : 0 ≤ X3 := Finset.sum_nonneg (fun p _ => mul_nonneg (le_trans zero_le_one (thetaR_ge_one _ _))
    (by positivity))
  have hX4n : 0 ≤ X4 := Finset.sum_nonneg (fun p _ => by positivity)
  have hX1n : 0 ≤ X1 := Finset.sum_nonneg (fun p _ => div_nonneg (le_trans zero_le_one (thetaR_ge_one _ _))
    (Nat.cast_nonneg _))
  have hrest : X2 + X3 + X4 ≤ 1 / (100 * Λ) := hURest
  have hHsum : ∑ p ∈ U, (2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ))
      ≤ (2 / ρ + 1) * (CU * ε₁ + 1 / (100 * Λ)) := by
    have h1 : ∀ p ∈ U, 2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ)
        ≤ 2 / ρ * (thetaR Q (Fp M p) / p) + 2 / ρ * (thetaR Q (Nat.gcd (ord2 p) M) *
            (CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))) + 2 * K * (ord2 p : ℝ) / J := by
      intro p hp
      have hθ := hθg p hp
      have hp0 : (0 : ℝ) ≤ 1 / p := by positivity
      have h2 : thetaR Q (Nat.gcd (ord2 p) M) * (1 / p) ≤ thetaR Q (Fp M p) / p := by
        rw [mul_one_div]; exact div_le_div_of_nonneg_right hθ (Nat.cast_nonneg _)
      have hρ2 : 0 ≤ 2 / ρ := by positivity
      have e : 2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          = 2 / ρ * (thetaR Q (Nat.gcd (ord2 p) M) * (1 / p)) + 2 / ρ * (thetaR Q (Nat.gcd (ord2 p) M) *
            (CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left h2 hρ2
      linarith
    have h2 := Finset.sum_le_sum h1
    have e : ∑ p ∈ U, (2 / ρ * (thetaR Q (Fp M p) / p) + 2 / ρ * (thetaR Q (Nat.gcd (ord2 p) M) *
            (CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))) + 2 * K * (ord2 p : ℝ) / J)
        = 2 / ρ * (X1 + X2) + 2 / ρ * X3 + X4 := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hX12]
    rw [e] at h2
    have hρ2 : 0 ≤ 2 / ρ := by positivity
    have h3 : 2 / ρ * (X1 + X2) + 2 / ρ * X3 + X4 ≤ (2 / ρ + 1) * (CU * ε₁ + 1 / (100 * Λ)) := by
      have h4 : 2 / ρ * (X1 + X2) + 2 / ρ * X3 + X4 ≤ (2 / ρ + 1) * (X1 + X2 + X3 + X4) := by nlinarith
      have h5 : X1 + X2 + X3 + X4 ≤ CU * ε₁ + 1 / (100 * Λ) := by linarith
      nlinarith
    linarith
  have hcard : ((U.card : ℕ) : ℝ) ≤ (E : ℝ) ^ c + 1 := by
    have h1 : U ⊆ Finset.range (⌊(E : ℝ) ^ c⌋₊ + 1) := Finset.filter_subset _ _
    have h2 := Finset.card_le_card h1
    rw [Finset.card_range] at h2
    have h3 : ((⌊(E : ℝ) ^ c⌋₊ + 1 : ℕ) : ℝ) ≤ (E : ℝ) ^ c + 1 := by
      push_cast; linarith [Nat.floor_le (show (0 : ℝ) ≤ (E : ℝ) ^ c by positivity)]
    exact le_trans (by exact_mod_cast h2) h3
  have hδsum : ∑ p ∈ U, (E : ℝ) ^ (-(1 / 5 : ℝ)) ≤ V / 100 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := hEV2.2
    have h2 : (U.card : ℝ) * (E : ℝ) ^ (-(1 / 5 : ℝ)) ≤ ((E : ℝ) ^ c + 1) * (E : ℝ) ^ (-(1 / 5 : ℝ)) :=
      mul_le_mul_of_nonneg_right hcard (by positivity)
    linarith
  have hfinal : 0 < ∑ β, ν β * probJ J (fun j => headGood M n (fun i => (β i : ℕ)) ∧
      (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧ ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j) := by
    refine lt_of_lt_of_le ?_ hS
    have e : ∑ p ∈ U, (101 / 100 * (Real.exp (CM / 100) * V) * (2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ)) + (E : ℝ) ^ (-(1 / 5 : ℝ)))
        = 101 / 100 * (Real.exp (CM / 100) * V) * ∑ p ∈ U, (2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ)) + ∑ p ∈ U, (E : ℝ) ^ (-(1 / 5 : ℝ)) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    rw [e]
    have h1 : 101 / 100 * (Real.exp (CM / 100) * V) * ((2 / ρ + 1) * (CU * ε₁ + 1 / (100 * Λ)))
        = V * (Λ * (CU * ε₁)) + V / 100 := by
      rw [hΛ]; field_simp
    have h2 : 101 / 100 * (Real.exp (CM / 100) * V) * ∑ p ∈ U, (2 / ρ * thetaR Q (Nat.gcd (ord2 p) M) *
          (1 / p + CA * (ord2 p : ℝ) ^ (-(6 : ℝ)) + 2 * K * ord2 p / ((M : ℝ) * J))
          + 2 * K * ord2 p / (J : ℝ))
        ≤ 101 / 100 * (Real.exp (CM / 100) * V) * ((2 / ρ + 1) * (CU * ε₁ + 1 / (100 * Λ))) :=
      mul_le_mul_of_nonneg_left hHsum (by positivity)
    have h3 : V * (Λ * (CU * ε₁)) ≤ V / 100 := by nlinarith
    nlinarith
  -- extract β and j
  obtain ⟨β, -, hβ⟩ : ∃ β ∈ (Finset.univ : Finset (Fin K → Fin M)), 0 < ν β * probJ J (fun j =>
      headGood M n (fun i => (β i : ℕ)) ∧ (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧
        ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j) := by
    by_contra hcon
    push_neg at hcon
    have := Finset.sum_nonpos hcon
    linarith
  have hprob : 0 < probJ J (fun j => headGood M n (fun i => (β i : ℕ)) ∧
      (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧ ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j) := by
    by_contra hcon; push_neg at hcon
    have := mul_le_mul_of_nonneg_left hcon (hν0 β)
    linarith
  obtain ⟨j, hjbox, hG, hjP, hjU⟩ : ∃ j ∈ box K J, headGood M n (fun i => (β i : ℕ)) ∧
      (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧ ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j := by
    by_contra hcon
    push_neg at hcon
    have : ((box K J).filter (fun j => headGood M n (fun i => (β i : ℕ)) ∧
        (∀ p ∈ P, ¬ hitR p n M (fun i => (β i : ℕ)) j) ∧ ∀ p ∈ U, ¬ hitR p n M (fun i => (β i : ℕ)) j)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x hx ⟨h1, h2, h3⟩
      obtain ⟨p, hp, hpx⟩ := hcon x hx h1 h2
      exact h3 p hp hpx
    unfold probJ at hprob
    rw [this] at hprob
    simp at hprob
  -- the exponents
  refine ⟨fun i => (β i : ℕ) + 1 + M * j i, fun i => by show 1 ≤ (β i : ℕ) + 1 + M * j i; omega, ?_, ?_⟩
  · have hMJ : M * J ≤ E := by rw [hJdef, Jlen, ← hMdef]; exact Nat.mul_div_le E M
    have hai : ∀ i, (β i : ℕ) + 1 + M * j i ≤ E := by
      intro i
      have hb := (β i).2
      have hj : j i < J := by
        have := hjbox; unfold box at this
        rw [Fintype.mem_piFinset] at this
        exact Finset.mem_range.1 (this i)
      have : M * j i + M ≤ M * J := by nlinarith
      omega
    have hsum : ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) ≤ K * 2 ^ E := by
      calc ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) ≤ ∑ _i : Fin K, 2 ^ E :=
            Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by norm_num) (hai i))
        _ = K * 2 ^ E := by simp
    have h4 : 4 * K * 2 ^ E ≤ n := by
      have := Nat.mul_le_mul_left (4 * K) hEpow
      exact le_trans this (Nat.mul_div_le n (4 * K))
    nlinarith
  · intro p hp hpz
    have hsle : ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) ≤ n := by
      have hMJ : M * J ≤ E := by rw [hJdef, Jlen, ← hMdef]; exact Nat.mul_div_le E M
      have hai : ∀ i, (β i : ℕ) + 1 + M * j i ≤ E := by
        intro i
        have hb := (β i).2
        have hj : j i < J := by
          have := hjbox; unfold box at this
          rw [Fintype.mem_piFinset] at this
          exact Finset.mem_range.1 (this i)
        have : M * j i + M ≤ M * J := by nlinarith
        omega
      have hsum : ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) ≤ K * 2 ^ E := by
        calc ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) ≤ ∑ _i : Fin K, 2 ^ E :=
              Finset.sum_le_sum (fun i _ => Nat.pow_le_pow_right (by norm_num) (hai i))
          _ = K * 2 ^ E := by simp
      have h4 : 4 * K * 2 ^ E ≤ n := by
        have := Nat.mul_le_mul_left (4 * K) hEpow
        exact le_trans this (Nat.mul_div_le n (4 * K))
      nlinarith
    -- p ≤ E^c
    have hn1 : 1 ≤ n := by have := hodd.pos; omega
    have hlogn : Real.log n ≤ (E : ℝ) ^ 2 := by
      have hlt : n / (4 * K) < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
      have hn' : n < 4 * K * 2 ^ (E + 1) := by
        have := Nat.lt_mul_div_succ n h4K
        have h2 : n / (4 * K) + 1 ≤ 2 ^ (E + 1) := hlt
        nlinarith
      have hnR : (n : ℝ) < 4 * K * 2 ^ (E + 1) := by exact_mod_cast hn'
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1 : Real.log n < Real.log (4 * K) + (E + 1) * Real.log 2 := by
        have := Real.log_lt_log hnpos hnR
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at this
        push_cast at this ⊢; linarith
      have hl2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
      have hE3 : (3 : ℝ) ≤ E := by
        have : 0 ≤ Real.log (4 * K) := Real.log_nonneg h4K1
        linarith
      have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      nlinarith
    have hpE : (p : ℝ) ≤ (E : ℝ) ^ c := by
      have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
      calc (p : ℝ) ≤ Real.log n ^ (c / 2) := hpz
        _ ≤ ((E : ℝ) ^ 2) ^ (c / 2) := Real.rpow_le_rpow hlog0 hlogn (by positivity)
        _ = (E : ℝ) ^ c := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
    have hprange : p ∈ Finset.range (⌊(E : ℝ) ^ c⌋₊ + 1) := by
      rw [Finset.mem_range]; have := Nat.le_floor hpE; omega
    by_cases hp2 : p = 2
    · subst hp2
      intro hdvd
      have hev : 2 ∣ ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) := two_dvd_sum_pow _ (fun i => by omega)
      have h := Nat.dvd_add hdvd hev
      have e : n - ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) + ∑ i, 2 ^ ((β i : ℕ) + 1 + M * j i) = n :=
        Nat.sub_add_cancel hsle
      rw [e] at h
      have := Nat.odd_iff.1 hodd
      omega
    · by_cases hhead : ord2 p ∣ M
      · apply not_dvd_of_mod_ne hsle
        rw [head_shift p M hhead]
        exact hG p hp hp2 hhead
      · by_cases hPp : p ∈ P
        · exact not_dvd_of_mod_ne hsle (hjP p hPp)
        · have hpU : p ∈ U := by
            rw [hUdef, UB, Finset.mem_filter]
            exact ⟨hprange, hp, hp2, hhead, hPp⟩
          exact not_dvd_of_mod_ne hsle (hjU p hpU)

end R

end E3
