import E3.TRDefs
import E3.MSnatRefMertens
import E3.TRNSRGen

/-!
# Theorem R, tail sieve, (NS): `trNS : E3.R.TRNSR`

The stops at a first non-spread node have total mass at most `(log E)^{-6}`. Proof (Rankin, the
referee's piece-1 Lemmas 2–3, no Brun–Titchmarsh), with the generic estimates in `E3/TRNSRGen.lean`:
* a node `S` (spread) and a smaller prime `q` with `S ∪ {q}` not spread contain a violating set
  `A = {q} ∪ B`, `B ⊆ S`; since `t_p ≥ p^{ε₁}`, `|A| > ε₁/ε = 40/ε₁` (`NS.card_of_viol`);
* `1 ≤ ((∏A)^ε / lcm_A t)^{1/2}` and `q ≤ (∏A)^{1/k0}` turn the stop mass into
  `∏_{p ∈ P}(1 + 1/p) · Σ_{k0 ≤ k < smax} Σ_{|B| = k} Σ_{q ∉ B} Φ(B ∪ {q})` (`NS.reduction`);
* `Φ(B ∪ {q}) ≤ Φ(B) q^{-1-κ} gcd(t_q, lcm_B t)^{1/2}` and
  `Σ_{q ∈ P} q^{-1-κ} gcd(t_q, L)^{1/2} ≤ Y^{-κ}(1 + 2/κ) = η` (`NS.perPrime`, using `t_q ∣ q - 1`,
  prime factors of `L` above `Y`, `ω(L) ≤ smax·W`), so the inner sums are at most `η^{k+1}`;
* `∏(1 + 1/p) ≤ C log E` (`MS.refMertens_filter_bounds`), `κ(k0 + 1) ≥ 8` (`NS.kappa_bounds`) and
  `Y ≥ (log E)/8` give `C log E · 2 η^{k0+1} ≤ C' (log E)^{-7} ≤ (log E)^{-6}`.
-/

namespace E3

namespace R

open Finset Real

theorem tR_dvd_sub_one (M p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) : tR M p ∣ p - 1 := by
  have := Fact.mk hp
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h')
  have hord : ord2 p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one h2
  exact (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)).trans hord

theorem Ypar_bounds (E : ℕ) (hx : 32 ≤ Real.log E) :
    4 ≤ Ypar E ∧ Real.log E / 8 ≤ (Ypar E : ℝ) := by
  unfold Ypar
  have h1 := Nat.sub_one_lt_floor (Real.log E / 4)
  constructor
  · have : (3 : ℝ) < ⌊Real.log E / 4⌋₊ := by linarith
    exact_mod_cast (show (3 : ℝ) < ⌊Real.log E / 4⌋₊ from this)
  · linarith

theorem ptail_facts (E : ℕ) (ε₁ c : ℝ) (hY : 4 ≤ Ypar E) :
    ∀ p ∈ Ptail E ε₁ c, 2 ≤ p ∧ Ypar E < p ∧
      (p : ℝ) ^ ε₁ ≤ (tR (Mlcm (Ypar E)) p : ℝ) ∧
      (∀ ℓ ∈ (tR (Mlcm (Ypar E)) p).primeFactors, Ypar E < ℓ) ∧
      ((tR (Mlcm (Ypar E)) p).primeFactors.card : ℝ) ≤ Wcap E ∧
      tR (Mlcm (Ypar E)) p ∣ p - 1 := by
  intro p hp
  unfold Ptail at hp
  rw [mem_filter] at hp
  obtain ⟨-, hpr, hYp, ht, hfac, hω⟩ := hp
  exact ⟨hpr.two_le, hYp, ht, hfac, hω, tR_dvd_sub_one _ p hpr (by omega)⟩

theorem ptail_le (E : ℕ) (ε₁ c : ℝ) (hc : 0 < c) :
    ∀ p ∈ Ptail E ε₁ c, p.Prime ∧ (p : ℝ) ≤ (E : ℝ) ^ c := by
  intro p hp
  unfold Ptail at hp
  rw [mem_filter, mem_range] at hp
  refine ⟨hp.2.1, ?_⟩
  have h1 : p ≤ ⌊(E : ℝ) ^ c⌋₊ := by omega
  exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))

/-- `2 · smax · W · Y^{-1/2} ≤ log 2` once `log log E ≥ 25`. -/
theorem omega_cond (E : ℕ) (hx : 32 ≤ Real.log E) (hu : 25 ≤ Real.log (Real.log E)) :
    2 * ((smaxR E : ℝ) * Wcap E) * (Ypar E : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.log 2 := by
  obtain ⟨hY4, -⟩ := Ypar_bounds E hx
  set u := Real.log (Real.log E) with hudef
  have hY0 : (0 : ℝ) < Ypar E := by exact_mod_cast (show 0 < Ypar E by omega)
  have hWY : Wcap E * (Ypar E : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / u ^ 2 := by
    unfold Wcap
    rw [← hudef, Real.sqrt_eq_rpow, Real.rpow_neg hY0.le]
    have : (Ypar E : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hY0 _).ne'
    field_simp
  have hs : (smaxR E : ℝ) ≤ Real.exp 2 * u + 1 := by
    unfold smaxR
    rw [← hudef]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have he2 : Real.exp 2 < 7.4 := by
    have h := Real.exp_one_lt_d9
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_pos 1]
  have hl2 := Real.log_two_gt_d9
  have hu0 : 0 < u := by linarith
  calc 2 * ((smaxR E : ℝ) * Wcap E) * (Ypar E : ℝ) ^ (-(1 / 2 : ℝ))
      = 2 * (smaxR E : ℝ) * (Wcap E * (Ypar E : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
    _ = 2 * (smaxR E : ℝ) / u ^ 2 := by rw [hWY]; ring
    _ ≤ 2 * (Real.exp 2 * u + 1) / u ^ 2 := by gcongr
    _ ≤ Real.log 2 := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith

/-- **(NS).** -/
theorem trNS : TRNSR := by
  intro ε₁ hε₁ hε₁' c hc hc'
  obtain ⟨K, hK, hMert⟩ := E3.MS.refMertens_filter_bounds
  obtain ⟨hk01, hκpos, hκ1, h8⟩ := NS.kappa_bounds ε₁ hε₁ hε₁'
  set ε := ε₁ ^ 2 / 40 with hεdef
  set k0 := ⌊ε₁ / ε⌋₊ with hk0
  set κ := ε₁ / 2 - ε / 2 - 1 / (k0 : ℝ) with hκ
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set C1 := (1 + K / Real.log 2) / Real.log 2 with hC1
  have hC1pos : 0 < C1 := by positivity
  set C2 := ((8 : ℝ) ^ κ * (1 + 2 / κ)) ^ (k0 + 1) with hC2
  have hC2pos : 0 < C2 := by positivity
  set L0 := max (max (max 32 (Real.exp 25)) (8 * (2 * (1 + 2 / κ)) ^ (1 / κ)))
    (max (Real.log 2 / c) (2 * C1 * C2)) with hL0
  refine ⟨Real.exp L0, fun E hE => ?_⟩
  have hEpos : (0 : ℝ) < E := lt_of_lt_of_le (Real.exp_pos _) hE
  have hlogE : L0 ≤ Real.log E := by
    rw [← Real.log_exp L0]; exact Real.log_le_log (Real.exp_pos _) hE
  set lx := Real.log E with hlx
  have h32 : 32 ≤ lx := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hlogE
  have hexp25 : Real.exp 25 ≤ lx := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_max_left _ _))) hlogE
  have hroot : 8 * (2 * (1 + 2 / κ)) ^ (1 / κ) ≤ lx :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hlogE
  have hlc : Real.log 2 / c ≤ lx := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogE
  have hCC : 2 * C1 * C2 ≤ lx := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogE
  have hlx0 : 0 < lx := by linarith
  have hu : 25 ≤ Real.log lx := by
    rw [← Real.log_exp 25]; exact Real.log_le_log (Real.exp_pos _) hexp25
  obtain ⟨hY4, hY8⟩ := Ypar_bounds E h32
  set Y := Ypar E with hYdef
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  -- η ≤ 1/2
  set η := (Y : ℝ) ^ (-κ) * (1 + 2 / κ) with hηdef
  have hYκ : 2 * (1 + 2 / κ) ≤ (Y : ℝ) ^ κ := by
    have h1 : (2 * (1 + 2 / κ)) ^ (1 / κ) ≤ (Y : ℝ) := by linarith
    calc 2 * (1 + 2 / κ) = ((2 * (1 + 2 / κ)) ^ (1 / κ)) ^ κ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hκpos.ne', Real.rpow_one]
      _ ≤ (Y : ℝ) ^ κ := Real.rpow_le_rpow (by positivity) h1 hκpos.le
  have hη : η ≤ 1 / 2 := by
    rw [hηdef, Real.rpow_neg hY0.le]
    have hp : 0 < (Y : ℝ) ^ κ := Real.rpow_pos_of_pos hY0 _
    rw [inv_mul_eq_div, div_le_iff₀ hp]; linarith
  -- the generic bound
  have hW0 : 0 ≤ Wcap E := by unfold Wcap; positivity
  have hgen := NS.ns_bound (Ptail E ε₁ c) (tR (Mlcm Y)) Y (smaxR E) ε₁ (Wcap E) hε₁ hε₁' hY4 hW0
    (ptail_facts E ε₁ c hY4) (omega_cond E h32 hu) k0 hk0 κ hκ hη
  -- Mertens
  have hz2 : (2 : ℝ) ≤ (E : ℝ) ^ c := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hEpos]
    apply Real.exp_le_exp.mpr
    rw [div_le_iff₀ hc] at hlc; linarith
  obtain ⟨hM1, -⟩ := hMert (Ptail E ε₁ c) 2 ((E : ℝ) ^ c) le_rfl hz2 (ptail_le E ε₁ c hc)
  have hfilt : (Ptail E ε₁ c).filter (fun p : ℕ => (2 : ℝ) ≤ (p : ℝ)) = Ptail E ε₁ c := by
    apply Finset.filter_true_of_mem
    intro p hp
    exact_mod_cast (ptail_le E ε₁ c hc p hp).1.two_le
  rw [hfilt] at hM1
  have hlogz : Real.log ((E : ℝ) ^ c) ≤ lx := by
    rw [Real.log_rpow hEpos]; nlinarith
  have hprod : (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ))) ≤ C1 * lx := by
    calc (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ)))
        ≤ ∏ p ∈ Ptail E ε₁ c, (1 - 1 / (p : ℝ))⁻¹ := by
          apply Finset.prod_le_prod₀
          · intro p hp
            have : (0 : ℝ) < p := by exact_mod_cast (ptail_le E ε₁ c hc p hp).1.pos
            positivity
          · intro p hp
            have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (ptail_le E ε₁ c hc p hp).1.two_le
            have h1 : 0 < 1 - 1 / (p : ℝ) := by
              rw [sub_pos, div_lt_one (by linarith)]; linarith
            rw [le_inv_comm₀ (by positivity) h1, inv_eq_one_div, le_div_iff₀ (by positivity)]
            have : 0 < 1 / (p : ℝ) := by positivity
            nlinarith
      _ ≤ (Real.log ((E : ℝ) ^ c) / Real.log 2) * (1 + K / Real.log 2) := hM1
      _ ≤ (lx / Real.log 2) * (1 + K / Real.log 2) := by
          gcongr
      _ = C1 * lx := by rw [hC1]; ring
  -- final estimate
  have hηpow : η ^ (k0 + 1) ≤ C2 * lx ^ (-(8 : ℝ)) := by
    have h1 : (Y : ℝ) ^ (-κ) ≤ (8 : ℝ) ^ κ * lx ^ (-κ) := by
      calc (Y : ℝ) ^ (-κ) ≤ (lx / 8) ^ (-κ) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hY8 (by linarith)
        _ = (8 : ℝ) ^ κ * lx ^ (-κ) := by
            rw [Real.div_rpow hlx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
              div_inv_eq_mul, mul_comm]
    have h2 : η ≤ (8 : ℝ) ^ κ * (1 + 2 / κ) * lx ^ (-κ) := by
      have h1κ : (0 : ℝ) ≤ 1 + 2 / κ := by positivity
      calc η = (Y : ℝ) ^ (-κ) * (1 + 2 / κ) := hηdef
        _ ≤ ((8 : ℝ) ^ κ * lx ^ (-κ)) * (1 + 2 / κ) := mul_le_mul_of_nonneg_right h1 h1κ
        _ = (8 : ℝ) ^ κ * (1 + 2 / κ) * lx ^ (-κ) := by ring
    have hη0 : 0 ≤ η := by rw [hηdef]; positivity
    have h3 : η ^ (k0 + 1) ≤ ((8 : ℝ) ^ κ * (1 + 2 / κ) * lx ^ (-κ)) ^ (k0 + 1) :=
      pow_le_pow_left₀ hη0 h2 _
    have h4 : (lx ^ (-κ)) ^ (k0 + 1) = lx ^ (-(κ * (k0 + 1 : ℝ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlx0.le]; push_cast; ring_nf
    have h5 : lx ^ (-(κ * (k0 + 1 : ℝ))) ≤ lx ^ (-(8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc η ^ (k0 + 1) ≤ ((8 : ℝ) ^ κ * (1 + 2 / κ) * lx ^ (-κ)) ^ (k0 + 1) := h3
      _ = C2 * (lx ^ (-κ)) ^ (k0 + 1) := by rw [hC2, mul_pow]
      _ = C2 * lx ^ (-(κ * (k0 + 1 : ℝ))) := by rw [h4]
      _ ≤ C2 * lx ^ (-(8 : ℝ)) := mul_le_mul_of_nonneg_left h5 hC2pos.le
  have hfin : (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ))) * (2 * η ^ (k0 + 1)) ≤ lx ^ (-(6 : ℝ)) := by
    have hp0 : 0 ≤ ∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ)) := Finset.prod_nonneg fun p hp => by
      have : (0 : ℝ) < p := by exact_mod_cast (ptail_le E ε₁ c hc p hp).1.pos
      positivity
    have e8 : lx ^ (-(8 : ℝ)) = lx ^ (-(6 : ℝ)) * (lx ^ (2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hlx0.le, ← Real.rpow_add hlx0]; norm_num
    have h6pos : 0 < lx ^ (-(6 : ℝ)) := Real.rpow_pos_of_pos hlx0 _
    calc (∏ p ∈ Ptail E ε₁ c, (1 + 1 / (p : ℝ))) * (2 * η ^ (k0 + 1))
        ≤ (C1 * lx) * (2 * (C2 * lx ^ (-(8 : ℝ)))) := by
          have hηp : 0 ≤ η ^ (k0 + 1) := pow_nonneg (by rw [hηdef]; positivity) _
          have hC1lx : 0 ≤ C1 * lx := by positivity
          exact mul_le_mul hprod (by linarith) (by linarith) hC1lx
      _ = lx ^ (-(6 : ℝ)) * (2 * C1 * C2 * lx / lx ^ (2 : ℝ)) := by rw [e8]; field_simp
      _ ≤ lx ^ (-(6 : ℝ)) * 1 := by
          apply mul_le_mul_of_nonneg_left _ h6pos.le
          rw [div_le_one (by positivity)]
          calc 2 * C1 * C2 * lx ≤ lx * lx := mul_le_mul_of_nonneg_right hCC hlx0.le
            _ ≤ lx ^ (2 : ℝ) := by
                rw [show (2 : ℝ) = (1 : ℝ) + 1 by norm_num, Real.rpow_add hlx0, Real.rpow_one]
      _ = lx ^ (-(6 : ℝ)) := mul_one _
  exact hgen.trans hfin

end R

end E3
