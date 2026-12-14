import E6.Romanoff

/-!
# Corollary 8.12 (`cor:fixed-cantelli`, "Corollary 1"): the covering measure tends to zero

* `DeltaK K = Σ_{e > 1 odd squarefree} c_e Σ_{supp ξ = e} |φ_e(ξ)|^{2K}` is finite for `K ≥ 1`
  (`summable_deltaTerm`, from Thm 8.11's bound and Romanoff), antitone in `K`, and tends to `0`.
* Finite level (Cantelli): for every finite set `Q` of odd primes, `Pr_r(D_Q(r) = 0) ≤ Δ_K/(1+Δ_K)`.
* Hence `π_cov(K) = sup_y Pr(D_y = 0) ≤ Δ_K/(1 + Δ_K)`.
-/

open Finset Filter
open scoped Classical

namespace Erdos10.Variance

/-- The `e`-term of `Δ_K` (zero unless `e > 1` is odd and squarefree). -/
noncomputable def deltaTerm (K e : ℕ) : ℝ :=
  if Odd e ∧ Squarefree e ∧ 1 < e then
    cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K)
  else 0

/-- `Δ_K = Σ_{e > 1 odd squarefree} c_e Σ_{supp ξ = e} |φ_e(ξ)|^{2K}`. -/
noncomputable def DeltaK (K : ℕ) : ℝ := ∑' e, deltaTerm K e

lemma cc_nonneg (e : ℕ) : 0 ≤ cc e := by
  unfold cc; apply prod_nonneg; intro q _; positivity

lemma deltaTerm_nonneg (K e : ℕ) : 0 ≤ deltaTerm K e := by
  unfold deltaTerm; split_ifs
  · exact mul_nonneg (cc_nonneg e) (sum_nonneg (fun _ _ => by positivity))
  · exact le_rfl

lemma ww_nonneg {e : ℕ} (he : Odd e) : 0 ≤ ww e := by
  unfold ww; apply prod_nonneg; intro q hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  have hqp := Nat.prime_of_mem_primeFactors hq
  have : q ≠ 2 := by rintro rfl; exact (Nat.not_even_iff_odd.2 he) (even_iff_two_dvd.2 hqd)
  have h3 : (3 : ℝ) ≤ q := by have := hqp.two_le; exact_mod_cast (by omega : 3 ≤ q)
  have : (0 : ℝ) < q - 2 := by linarith
  positivity

lemma deltaTerm_le (K e : ℕ) (hK : 1 ≤ K) :
    deltaTerm K e ≤ if Odd e ∧ Squarefree e then ww e / ordTwo e else 0 := by
  unfold deltaTerm
  by_cases h1 : Odd e ∧ Squarefree e ∧ 1 < e
  · rw [if_pos h1, if_pos ⟨h1.1, h1.2.1⟩]
    have := eterm_le h1.1 h1.2.1 K hK
    have hη0 : 0 ≤ etaE e := by
      unfold etaE; split_ifs with h
      · obtain ⟨m, hm⟩ := h; exact (norm_nonneg _).trans (Finset.le_sup' (fun m : ℕ => ‖phi e (m : ZMod e)‖) hm)
      · exact le_rfl
    have hη1 := etaE_le_one h1.1
    have hT : (0 : ℝ) < ordTwo e := by exact_mod_cast ordTwo_pos h1.1
    calc _ ≤ ww e * etaE e ^ (2 * K - 2) / ordTwo e := this
      _ ≤ ww e * 1 / ordTwo e := by
          apply div_le_div_of_nonneg_right _ hT.le
          exact mul_le_mul_of_nonneg_left (pow_le_one₀ hη0 hη1) (ww_nonneg h1.1)
      _ = ww e / ordTwo e := by ring
  · rw [if_neg h1]
    split_ifs with h2
    · exact div_nonneg (ww_nonneg h2.1) (Nat.cast_nonneg _)
    · exact le_rfl

/-- `Δ_K < ∞` for `K ≥ 1`. -/
theorem summable_deltaTerm (K : ℕ) (hK : 1 ≤ K) : Summable (deltaTerm K) :=
  Summable.of_nonneg_of_le (deltaTerm_nonneg K) (fun e => deltaTerm_le K e hK) romanoff_summable

lemma deltaTerm_antitone (K e : ℕ) : deltaTerm (K + 1) e ≤ deltaTerm K e := by
  unfold deltaTerm
  split_ifs with h
  · apply mul_le_mul_of_nonneg_left _ (cc_nonneg e)
    apply sum_le_sum
    intro m _
    apply pow_le_pow_of_le_one (norm_nonneg _) (norm_phi_le_one h.1 _) (by omega)
  · exact le_rfl

/-- `Δ_K` is antitone in `K ≥ 1`. -/
theorem DeltaK_antitone (K : ℕ) (hK : 1 ≤ K) : DeltaK (K + 1) ≤ DeltaK K :=
  Summable.tsum_le_tsum (fun e => deltaTerm_antitone K e) (summable_deltaTerm (K + 1) (by omega))
    (summable_deltaTerm K hK)

lemma DeltaK_nonneg (K : ℕ) : 0 ≤ DeltaK K := tsum_nonneg (deltaTerm_nonneg K)

/-! ## `|φ_e(ξ)| < 1` for `ξ ≠ 0` -/

lemma norm_phi_lt_one {e : ℕ} (he : Odd e) (he1 : 1 < e) {ξ : ZMod e} (hξ : ξ ≠ 0) :
    ‖phi e ξ‖ < 1 := by
  haveI : NeZero e := ⟨by omega⟩
  set T := ordTwo e
  have hT : 0 < T := ordTwo_pos he
  have hT2 : 2 ≤ T := by
    by_contra h
    have hT1 : T = 1 := by omega
    have h2 : (2 : ZMod e) = 1 := by
      have := pow_orderOf_eq_one (2 : ZMod e)
      rw [show orderOf (2 : ZMod e) = T from rfl, hT1, pow_one] at this
      exact this
    have h1 : ((1 : ℕ) : ZMod e) = 0 := by
      rw [Nat.cast_one]
      calc (1 : ZMod e) = 2 - 1 := by ring
        _ = 1 - 1 := by rw [h2]
        _ = 0 := sub_self 1
    rw [ZMod.natCast_eq_zero_iff] at h1
    have := Nat.le_of_dvd one_pos h1; omega
  set z : ℕ → ℂ := fun j => ee e (ξ * 2 ^ j)
  have hz : ∀ j, ‖z j‖ = 1 := fun j => norm_ee _
  have hne : z 0 ≠ z 1 := by
    intro h
    simp only [z, pow_zero, mul_one, pow_one, ee_eq_stdAddChar] at h
    have h' : ZMod.toCircle ξ = ZMod.toCircle (ξ * 2) := by
      apply Subtype.ext; rw [← ZMod.stdAddChar_apply, ← ZMod.stdAddChar_apply]; exact h
    have := ZMod.injective_toCircle h'
    apply hξ
    linear_combination (-1 : ZMod e) * this
  have hstrict : ‖z 0 + z 1‖ < 2 := by
    have hns : ¬ SameRay ℝ (z 0) (z 1) := by
      intro hs
      apply hne
      have := (sameRay_iff_inv_norm_smul_eq_of_ne (by rw [← norm_ne_zero_iff, hz]; norm_num)
        (by rw [← norm_ne_zero_iff, hz]; norm_num)).1 hs
      simpa [hz] using this
    have := norm_add_lt_of_not_sameRay hns
    rwa [hz, hz, show (1 : ℝ) + 1 = 2 by norm_num] at this
  have hsum : ‖∑ j ∈ range T, z j‖ < T := by
    have hsplit : ∑ j ∈ range T, z j = (z 0 + z 1) + ∑ j ∈ Ico 2 T, z j := by
      rw [range_eq_Ico, ← Finset.sum_Ico_consecutive _ (show 0 ≤ 2 by norm_num) hT2]
      congr 1
      rw [← Finset.range_eq_Ico, Finset.sum_range_succ, Finset.sum_range_one]
    rw [hsplit]
    calc ‖(z 0 + z 1) + ∑ j ∈ Ico 2 T, z j‖ ≤ ‖z 0 + z 1‖ + ‖∑ j ∈ Ico 2 T, z j‖ := norm_add_le _ _
      _ ≤ ‖z 0 + z 1‖ + (T - 2) := by
          gcongr
          refine (norm_sum_le _ _).trans ?_
          simp only [hz, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
          rw [Nat.cast_sub hT2]; norm_num
      _ < 2 + (T - 2) := by linarith
      _ = T := by ring
  unfold phi
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  rw [inv_mul_lt_iff₀ hT', mul_one]
  exact hsum

/-- `Δ_K → 0` as `K → ∞`. -/
theorem DeltaK_tendsto_zero : Tendsto DeltaK atTop (nhds 0) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun K e => deltaTerm K e)
    (g := fun _ => (0 : ℝ)) (bound := fun e => if Odd e ∧ Squarefree e then ww e / ordTwo e else 0)
    romanoff_summable ?_ ?_
  · have h' := h
    simp only [tsum_zero] at h'
    exact h'
  · intro e
    unfold deltaTerm
    split_ifs with he
    · have : Tendsto (fun K : ℕ => ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
          ‖phi e (m : ZMod e)‖ ^ (2 * K)) atTop (nhds 0) := by
        rw [show (0 : ℝ) = ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), (0 : ℝ) by simp]
        apply tendsto_finsetSum
        intro m hm
        simp only [mem_filter, mem_range] at hm
        haveI : NeZero e := ⟨by omega⟩
        have hm0 : (m : ZMod e) ≠ 0 := by
          intro h
          rw [ZMod.natCast_eq_zero_iff] at h
          have : e ∣ Nat.gcd m e := Nat.dvd_gcd h dvd_rfl
          rw [hm.2] at this; have := Nat.le_of_dvd one_pos this; omega
        have hlt := norm_phi_lt_one he.1 he.2.2 hm0
        have h1 : Tendsto (fun K : ℕ => (‖phi e (m : ZMod e)‖ ^ 2) ^ K) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
            (by have := norm_nonneg (phi e (m : ZMod e)); nlinarith)
        simpa [pow_mul] using h1
      simpa using this.const_mul (cc e)
    · exact tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop 1] with K hK e
    rw [Real.norm_eq_abs, abs_of_nonneg (deltaTerm_nonneg K e)]
    exact deltaTerm_le K e hK

/-! ## Finite level: Cantelli -/

/-- Cantelli for a nonnegative function on a finite set with mean `1`. -/
lemma cantelli_finite {α : Type*} [Fintype α] [Nonempty α] (D : α → ℝ) (hD : ∀ a, 0 ≤ D a)
    (hmean : (Fintype.card α : ℝ)⁻¹ * ∑ a, D a = 1) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hvar : (Fintype.card α : ℝ)⁻¹ * ∑ a, D a ^ 2 ≤ 1 + Δ) :
    (Fintype.card α : ℝ)⁻¹ * ((univ.filter fun a => D a = 0).card : ℝ) ≤ Δ / (1 + Δ) := by
  set n := (Fintype.card α : ℝ)
  have hn : 0 < n := by simp only [n]; exact_mod_cast Fintype.card_pos
  have hS : ∑ a, D a = n := by field_simp at hmean; linarith
  have hS2 : ∑ a, D a ^ 2 ≤ n * (1 + Δ) := by
    rw [inv_mul_le_iff₀ hn] at hvar; linarith
  -- Cauchy–Schwarz on the support
  have hcs : (∑ a, D a) ^ 2 ≤ ((univ.filter fun a => 0 < D a).card : ℝ) * ∑ a, D a ^ 2 := by
    have h1 : ∑ a, D a = ∑ a ∈ univ.filter (fun a => 0 < D a), D a := by
      rw [sum_filter_of_ne]; intro a _ ha; exact lt_of_le_of_ne (hD a) (Ne.symm ha)
    have h2 : ∑ a ∈ univ.filter (fun a => 0 < D a), D a ^ 2 ≤ ∑ a, D a ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    rw [h1]
    have cs := Finset.sum_mul_sq_le_sq_mul_sq (univ.filter fun a => 0 < D a) (fun _ => (1 : ℝ)) D
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
    exact cs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  set p := ((univ.filter fun a => 0 < D a).card : ℝ)
  set z := ((univ.filter fun a => D a = 0).card : ℝ)
  have hpz : p + z = n := by
    have := card_filter_add_card_filter_not (s := (univ : Finset α)) (fun a => 0 < D a)
    have h2 : (univ.filter fun a => ¬ 0 < D a) = univ.filter fun a => D a = 0 := by
      ext a; simp only [mem_filter, mem_univ, true_and, not_lt]
      exact ⟨fun h => le_antisymm h (hD a), fun h => h.le⟩
    rw [h2, card_univ] at this
    simp only [p, z, n]; exact_mod_cast this
  rw [hS] at hcs
  have hp : n * n ≤ p * (n * (1 + Δ)) := by nlinarith [hcs, hS2, show 0 ≤ p by positivity]
  have hp' : n ≤ p * (1 + Δ) := by
    have := hp; nlinarith
  rw [inv_mul_le_iff₀ hn, div_eq_mul_inv, ← mul_assoc]
  rw [show z = n - p by linarith]
  have h1Δ : 0 < 1 + Δ := by linarith
  rw [le_mul_inv_iff₀ h1Δ]
  nlinarith

variable (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)]

lemma squarefree_PP : Squarefree (PP Q) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime ?_ (fun q hq => (hQ.out q hq).squarefree)
  intro q hq q' hq' hne
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hQ.out q hq) (hQ.out q' hq')).2 hne)

lemma Dens_nonneg (K T : ℕ) (r : ZMod (PP Q)) (hodd : ∀ q ∈ Q, q ≠ 2) : 0 ≤ Dens Q K T r := by
  unfold Dens
  have := VV_pos Q hodd
  positivity

/-- `E D_Q² - 1 ≤ Δ_K` (the finite sum over `e | P` is part of the series). -/
lemma variance_le_DeltaK (hodd : ∀ q ∈ Q, q ≠ 2) (K T : ℕ) (hK : 1 ≤ K) (hT : 0 < T)
    (h2 : (2 : ZMod (PP Q)) ^ T = 1) :
    ((PP Q : ℝ))⁻¹ * ∑ r, Dens Q K T r ^ 2 - 1 ≤ DeltaK K := by
  rw [(thm_fixed_variance Q hodd K T hT h2).2]
  have hsub : ∀ e ∈ (PP Q).divisors.filter (1 < ·),
      cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K) =
        deltaTerm K e := by
    intro e he
    simp only [mem_filter, Nat.mem_divisors] at he
    have hodde : Odd e := by
      by_contra hev
      rw [Nat.not_odd_iff_even] at hev
      obtain ⟨q, hq, hqe⟩ : ∃ q ∈ Q, 2 ∣ q := by
        have h2P : 2 ∣ PP Q := (even_iff_two_dvd.1 hev).trans he.1.1
        exact (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h2P
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ.out q hq)).1 hqe
      exact hodd q hq this.symm
    have hsqe : Squarefree e := (squarefree_PP Q).squarefree_of_dvd he.1.1
    simp [deltaTerm, hodde, hsqe, he.2]
  rw [sum_congr rfl hsub]
  exact (summable_deltaTerm K hK).sum_le_tsum _ (fun e _ => deltaTerm_nonneg K e)

/-- **Finite-level Cantelli.** For every finite set `Q` of odd primes, every period `T` and
`K ≥ 1`: `Pr_r(D_Q(r) = 0) ≤ Δ_K / (1 + Δ_K)`. -/
theorem prob_zero_le (hodd : ∀ q ∈ Q, q ≠ 2) (K T : ℕ) (hK : 1 ≤ K) (hT : 0 < T)
    (h2 : (2 : ZMod (PP Q)) ^ T = 1) :
    ((PP Q : ℝ))⁻¹ * ((univ.filter fun r : ZMod (PP Q) => Dens Q K T r = 0).card : ℝ) ≤
      DeltaK K / (1 + DeltaK K) := by
  have hcard : (Fintype.card (ZMod (PP Q)) : ℝ) = PP Q := by rw [ZMod.card]
  have := cantelli_finite (Dens Q K T) (fun r => Dens_nonneg Q K T r hodd)
    (by rw [hcard]; exact (thm_fixed_variance Q hodd K T hT h2).1) (DeltaK_nonneg K)
    (by rw [hcard]; linarith [variance_le_DeltaK Q hodd K T hK hT h2])
  rwa [hcard] at this

/-! ## `π_cov(K) ≤ Δ_K / (1 + Δ_K)` -/

/-- `Q_y`: the odd primes `≤ y`. -/
def Qy (y : ℕ) : Finset ℕ := (range (y + 1)).filter (fun q => q.Prime ∧ q ≠ 2)

instance fact_Qy (y : ℕ) : Fact (∀ q ∈ Qy y, q.Prime) := ⟨fun q hq => (mem_filter.1 hq).2.1⟩

lemma Qy_odd (y : ℕ) : ∀ q ∈ Qy y, q ≠ 2 := fun q hq => (mem_filter.1 hq).2.2

lemma odd_PP (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)] (hodd : ∀ q ∈ Q, q ≠ 2) : Odd (PP Q) := by
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  intro h
  obtain ⟨q, hq, hqd⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).1 h
  exact hodd q hq ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ.out q hq)).1 hqd).symm

/-- `Pr_r(D_y(r) = 0)`, exponents uniform modulo `T = ord_{P_y}(2)`. -/
noncomputable def probZero (K y : ℕ) : ℝ :=
  ((PP (Qy y) : ℝ))⁻¹ *
    ((univ.filter fun r : ZMod (PP (Qy y)) => Dens (Qy y) K (ordTwo (PP (Qy y))) r = 0).card : ℝ)

/-- `π_cov(K) = sup_y Pr(D_y = 0)` (paper, Theorem 8.3). -/
noncomputable def piCov (K : ℕ) : ℝ := ⨆ y : ℕ, probZero K y

/-- **Corollary 8.12 (π_cov part).** `π_cov(K) ≤ Δ_K / (1 + Δ_K)` for `K ≥ 1`. -/
theorem piCov_le (K : ℕ) (hK : 1 ≤ K) : piCov K ≤ DeltaK K / (1 + DeltaK K) := by
  apply ciSup_le
  intro y
  have hodd := Qy_odd y
  exact prob_zero_le (Qy y) hodd K _ hK (ordTwo_pos (odd_PP (Qy y) hodd))
    (pow_orderOf_eq_one (2 : ZMod (PP (Qy y))))

end Erdos10.Variance
