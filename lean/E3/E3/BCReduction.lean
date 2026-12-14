import E3.InputBC

/-!
# Period reduction for Bourgain–Chang orbit sums

`BourgainChangCor45` covers lengths `q^δ < t ≤ ord_q(θ)`. The applications in Theorems S and S′
use lengths beyond the order. Splitting `t = mT + ρ` (`T = ord_q θ`) into `m` complete periods and
a remainder gives, for every `t`,
`|∑_{s=1}^t e_q(ξθ^s)| ≤ t·T^{-ε} + t^{1-ε} + q^δ`.
-/

namespace E3

open Finset

/-- The orbit sum `∑_{s=1}^t e_q(ξθ^s)`. -/
noncomputable def orbitSum (q θ ξ t : ℕ) : ℂ := ∑ s ∈ Icc 1 t, eN q ((ξ * θ ^ s : ℕ) : ℤ)

lemma orbitSum_eq_range (q θ ξ t : ℕ) :
    orbitSum q θ ξ t = ∑ s ∈ range t, eN q ((ξ * θ ^ (s + 1) : ℕ) : ℤ) := by
  unfold orbitSum
  rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun s => eN q ((ξ * θ ^ s : ℕ) : ℤ)) 0 t 1]
  rfl

lemma norm_orbitSum_le (q θ ξ t : ℕ) : ‖orbitSum q θ ξ t‖ ≤ t := by
  unfold orbitSum
  refine (norm_sum_le _ _).trans ?_
  simp [norm_eN]

/-- Periodic sums over complete periods. -/
lemma sum_range_periodic {g : ℕ → ℂ} {T : ℕ} (hg : ∀ s, g (s + T) = g s) (m ρ : ℕ) :
    ∑ s ∈ range (T * m + ρ), g s = (m : ℂ) * ∑ s ∈ range T, g s + ∑ s ∈ range ρ, g s := by
  have hper : ∀ k s, g (T * k + s) = g s := by
    intro k
    induction k with
    | zero => intro s; simp
    | succ k ih => intro s; rw [show T * (k + 1) + s = (T * k + s) + T by ring, hg, ih]
  rw [Finset.sum_range_add]
  simp only [hper]
  congr 1
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show T * (m + 1) = T * m + T by ring, Finset.sum_range_add, ih]
    simp only [hper]
    push_cast; ring

/-- **Period reduction.** Under `BourgainChangCor45`, with the same hypotheses on `q, θ, ξ` but no
upper bound on `t`: `|∑_{s=1}^t e_q(ξθ^s)| ≤ t·T^{-ε} + t^{1-ε} + q^δ`, `T = ord_q(θ)`. -/
theorem bc_period_reduction (hBC : BourgainChangCor45) (δ : ℝ) (hδ : 0 < δ) (C₀ : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      ∀ (q θ : ℕ), 1 < q → (Nat.primeFactorsList q).length < C₀ → Nat.Coprime θ q →
        (∀ p ∈ q.primeFactors, (q : ℝ) ^ δ < (orderOf (θ : ZMod p) : ℝ)) →
        ∀ t ξ : ℕ, Nat.Coprime ξ q →
          ‖orbitSum q θ ξ t‖ ≤ (t : ℝ) * (orderOf (θ : ZMod q) : ℝ) ^ (-ε) + (t : ℝ) ^ (1 - ε)
            + (q : ℝ) ^ δ := by
  obtain ⟨ε₀, hε₀, hBCε⟩ := hBC δ hδ C₀
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), min_le_right _ _, ?_⟩
  set ε := min ε₀ (1 / 2) with hεdef
  have hεpos : 0 < ε := lt_min hε₀ (by norm_num)
  have hεle : ε ≤ ε₀ := min_le_left _ _
  have hεhalf : ε ≤ 1 / 2 := min_le_right _ _
  intro q θ hq hΩ hθ hord t ξ hξ
  set T := orderOf (θ : ZMod q) with hT
  haveI : NeZero q := ⟨by omega⟩
  -- the corollary at our (smaller) ε
  have hBC' : ∀ t' : ℕ, (q : ℝ) ^ δ < t' → t' ≤ T → ‖orbitSum q θ ξ t'‖ < (t' : ℝ) ^ (1 - ε) := by
    intro t' h1 h2
    have := hBCε q θ hΩ hθ hord t' h1 h2 ξ hξ
    have ht'1 : (1 : ℝ) ≤ t' := by
      have : (1 : ℝ) ≤ (q : ℝ) ^ δ := Real.one_le_rpow (by exact_mod_cast hq.le) hδ.le
      linarith
    exact lt_of_lt_of_le this (Real.rpow_le_rpow_of_exponent_le ht'1 (by linarith))
  -- T > q^δ
  obtain ⟨p, hp⟩ : ∃ p, p ∈ q.primeFactors := by
    obtain ⟨p, hpp, hpd⟩ := Nat.exists_prime_and_dvd (show q ≠ 1 by omega)
    exact ⟨p, Nat.mem_primeFactors.2 ⟨hpp, hpd, by omega⟩⟩
  have hpq : p ∣ q := Nat.dvd_of_mem_primeFactors hp
  have hTpos : 0 < T := by
    have h1 : ((ZMod.unitOfCoprime θ hθ : (ZMod q)ˣ) : ZMod q) = (θ : ZMod q) := rfl
    rw [hT, ← h1, orderOf_units]
    exact orderOf_pos _
  have hdvd : orderOf (θ : ZMod p) ∣ T := by
    have := orderOf_map_dvd (ZMod.castHom hpq (ZMod p)).toMonoidHom (θ : ZMod q)
    simpa using this
  have hqT : (q : ℝ) ^ δ < T := by
    have h1 := hord p hp
    have h2 : (orderOf (θ : ZMod p) : ℝ) ≤ T := by exact_mod_cast Nat.le_of_dvd hTpos hdvd
    linarith
  -- periodicity
  set g : ℕ → ℂ := fun s => eN q ((ξ * θ ^ (s + 1) : ℕ) : ℤ) with hgdef
  have hg : ∀ s, g (s + T) = g s := by
    intro s
    simp only [hgdef]
    apply eN_congr q (NeZero.ne q)
    push_cast
    rw [show s + T + 1 = (s + 1) + T by ring, pow_add, hT, pow_orderOf_eq_one, mul_one]
  have hsplit := sum_range_periodic hg (t / T) (t % T)
  rw [Nat.div_add_mod] at hsplit
  rw [orbitSum_eq_range, hsplit]
  have hfull : ‖∑ s ∈ range T, g s‖ < (T : ℝ) ^ (1 - ε) := by
    have := hBC' T hqT le_rfl
    rwa [orbitSum_eq_range] at this
  have hrem : ‖∑ s ∈ range (t % T), g s‖ ≤ (t : ℝ) ^ (1 - ε) + (q : ℝ) ^ δ := by
    have hle : ‖∑ s ∈ range (t % T), g s‖ ≤ (t % T : ℕ) := by
      have := norm_orbitSum_le q θ ξ (t % T)
      rwa [orbitSum_eq_range] at this
    by_cases hc : (q : ℝ) ^ δ < (t % T : ℕ)
    · have h := hBC' (t % T) hc (Nat.mod_lt _ hTpos).le
      rw [orbitSum_eq_range] at h
      have hmod : ((t % T : ℕ) : ℝ) ≤ t := by exact_mod_cast Nat.mod_le t T
      have h0 : (0 : ℝ) ≤ ((t % T : ℕ) : ℝ) := by positivity
      have := Real.rpow_le_rpow h0 hmod (show 0 ≤ 1 - ε by linarith)
      have : (0 : ℝ) ≤ (q : ℝ) ^ δ := by positivity
      linarith
    · push_neg at hc
      have : (0 : ℝ) ≤ (t : ℝ) ^ (1 - ε) := by positivity
      linarith
  have hm : ((t / T : ℕ) : ℝ) * (T : ℝ) ^ (1 - ε) ≤ (t : ℝ) * (T : ℝ) ^ (-ε) := by
    have hTr : (0 : ℝ) < T := by exact_mod_cast hTpos
    have e1 : (T : ℝ) ^ (1 - ε) = (T : ℝ) * (T : ℝ) ^ (-ε) := by
      rw [show (1 : ℝ) - ε = 1 + (-ε) by ring, Real.rpow_add hTr, Real.rpow_one]
    rw [e1, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    have : ((t / T : ℕ) : ℝ) * T = ((t / T * T : ℕ) : ℝ) := by push_cast; ring
    rw [this]; exact_mod_cast Nat.div_mul_le_self t T
  calc ‖(((t / T : ℕ) : ℂ)) * ∑ s ∈ range T, g s + ∑ s ∈ range (t % T), g s‖
      ≤ ‖(((t / T : ℕ) : ℂ)) * ∑ s ∈ range T, g s‖ + ‖∑ s ∈ range (t % T), g s‖ := norm_add_le _ _
    _ ≤ ((t / T : ℕ) : ℝ) * (T : ℝ) ^ (1 - ε) + ((t : ℝ) ^ (1 - ε) + (q : ℝ) ^ δ) := by
        refine add_le_add ?_ hrem
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left hfull.le (by positivity)
    _ ≤ _ := by linarith

end E3
