import E7.FL2Count

/-!
# E7 / Theorem 8.3 (b), the density upper bound = E1 interface conjunct 2

`fixedLocal_upper`: under E1's `AveragedHardyLittlewood` (Hypothesis 8.2), with the named inputs
`PNT_AP` (prime number theorem in progressions to a fixed modulus) and `GMean` (mean value of the
singular-series weight, as in 8.1), for every `k ≥ 2` and `ε > 0`, eventually
`|F_k(X)|/(X/2) ≤ Pr(D_∞ = 0) + ε`.

`fixedLocal83`: E1's `FixedLocal83Interface`, from `fixedLocal_lower` (conjunct 1, unconditional)
and `fixedLocal_upper`.
-/

open Finset Filter Real MeasureTheory

namespace E7.FL2

open Erdos10.Variance ArithmeticFunction

lemma sumLambda_le (X : ℕ) : ∑ m ∈ Icc 1 (2 * X), vonMangoldt m ≤ (Real.log 4 + 4) * (2 * X) := by
  have h := Chebyshev.psi_le_const_mul_self (x := (2 * X : ℝ)) (by positivity)
  have e : Chebyshev.psi (2 * X : ℝ) = ∑ m ∈ Icc 1 (2 * X), vonMangoldt m := by
    unfold Chebyshev.psi
    rw [show ⌊(2 * X : ℝ)⌋₊ = 2 * X by exact_mod_cast Nat.floor_natCast (2 * X)]
    rfl
  rw [e] at h; exact h

lemma arith_RD (R N Dbd X A₁ A₀ L η ε : ℝ) (hR0 : 0 ≤ R) (hX : 0 ≤ X) (hL : 1 ≤ L) (hNL : L ^ 2 ≤ N)
    (hN : 0 < N) (hA₀ : 0 ≤ A₀) (hDbd : Dbd ≤ X * (A₁ * L + A₀))
    (h1 : R * (A₁ + A₀) ≤ η ^ 2 * ε * L / 4) (hη : 0 < η) (hε : 0 < ε) :
    R * N * Dbd ≤ 4 * η ^ 2 * N ^ 2 * (X * ε / 16) := by
  have hD2 : Dbd ≤ X * ((A₁ + A₀) * L) := by
    have : A₁ * L + A₀ ≤ (A₁ + A₀) * L := by nlinarith
    exact hDbd.trans (mul_le_mul_of_nonneg_left this hX)
  have h2 : R * Dbd ≤ X * L * (R * (A₁ + A₀)) := by
    have := mul_le_mul_of_nonneg_left hD2 hR0
    calc R * Dbd ≤ R * (X * ((A₁ + A₀) * L)) := this
      _ = X * L * (R * (A₁ + A₀)) := by ring
  have hXL : 0 ≤ X * L := mul_nonneg hX (by linarith)
  have h3 : X * L * (R * (A₁ + A₀)) ≤ X * (η ^ 2 * ε / 4) * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1 hXL
    calc X * L * (R * (A₁ + A₀)) ≤ X * L * (η ^ 2 * ε * L / 4) := this
      _ = X * (η ^ 2 * ε / 4) * L ^ 2 := by ring
  have h4 : X * (η ^ 2 * ε / 4) * L ^ 2 ≤ X * (η ^ 2 * ε / 4) * N :=
    mul_le_mul_of_nonneg_left hNL (by positivity)
  have h5 : R * Dbd ≤ X * (η ^ 2 * ε / 4) * N := h2.trans (h3.trans h4)
  calc R * N * Dbd = N * (R * Dbd) := by ring
    _ ≤ N * (X * (η ^ 2 * ε / 4) * N) := mul_le_mul_of_nonneg_left h5 hN.le
    _ = 4 * η ^ 2 * N ^ 2 * (X * ε / 16) := by ring

set_option maxHeartbeats 1600000 in
theorem fixedLocal_upper (hPNT : PNT_AP) (hG : E7.CollisionCons.DyadicMass) :
    Erdos10.E1.AveragedHardyLittlewood → ∀ k : ℕ, 2 ≤ k → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ X : ℕ in atTop, Erdos10.E1.dyadicOddFailureDensity k X ≤
        Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r = 0} + ε := by
  intro hHL k hk ε hε
  have hk1 : 1 ≤ k := by omega
  set μ0 := Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r = 0}
  set δ' := ε / 8
  have hδ' : 0 < δ' := by positivity
  obtain ⟨η, hη, hη4⟩ := measure_zero_limit k δ' hδ'
  obtain ⟨C₁, hC₁⟩ := sum_sing_le hG k hk
  obtain ⟨Ct, hCt0, hCt⟩ := sum_tail_le hG k hk
  obtain ⟨R, hR⟩ := E7.Collision.rep_bound k
  set C2 := Erdos10.E1.twinConstant
  have hC2 : 0 ≤ C2 := twin_nonneg
  have hden : 0 < 2 * C2 * Ct + 1 := by have := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC2) hCt0; linarith
  set τ := η ^ 2 * ε / (6 * (2 * C2 * Ct + 1))
  have hτ : 0 < τ := by positivity
  have hτb : 2 * C2 * Ct * τ ≤ η ^ 2 * ε / 6 := by
    have : 2 * C2 * Ct * τ ≤ (2 * C2 * Ct + 1) * τ := by nlinarith
    calc 2 * C2 * Ct * τ ≤ (2 * C2 * Ct + 1) * τ := this
      _ = η ^ 2 * ε / 6 := by simp only [τ]; field_simp
  obtain ⟨z₀, hz₀⟩ := hCt τ hτ
  obtain ⟨z, hzz₀, hzm⟩ := ((eventually_ge_atTop z₀).and (measure_small_density k η δ' hη hδ')).exists
  -- the fixed modulus
  have hV : 0 < VV (Qz z) := Vz_pos z
  have hPn : 0 < PP (Qz z) := (Pz_odd z).pos
  have hP0 : (0:ℝ) < PP (Qz z) := by exact_mod_cast hPn
  set Ssm := univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)
  have hSsm : (Ssm.card : ℝ) ≤ PP (Qz z) * (μ0 + 2 * δ') := by
    have hcyl := measure_cylinder k z (3 * η)
    have : (Ssm.card : ℝ) / PP (Qz z) ≤ μ0 + 2 * δ' := by
      have e : (Ssm.card : ℝ) / PP (Qz z) = Erdos10.E1.residueMeasure.real {r | Erdos10.E1.profiniteDensity k z r < 3 * η} := hcyl.symm
      rw [e]; linarith
    rw [div_le_iff₀ hP0] at this; linarith
  have hSsmP : (Ssm.card : ℝ) ≤ PP (Qz z) := by
    have : Ssm.card ≤ PP (Qz z) := (card_filter_le _ _).trans (by rw [card_univ, ZMod.card])
    exact_mod_cast this
  set δ := η ^ 2 * ε / 12
  have hδ : 0 < δ := by positivity
  set ε' := η ^ 2 * ε / (6 * (|C₁| + 1))
  have hε' : 0 < ε' := by positivity
  set A₁ : ℝ := 2 * (Real.log 4 + 4)
  set A₀ : ℝ := A₁ * (Real.log (16 * k) + 1) + 4 / VV (Qz z) ^ 2
  have hA₁ : 0 ≤ A₁ := by have := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num); positivity
  have hA₀ : 0 ≤ A₀ := by
    have hk1r : (1:ℝ) ≤ k := by exact_mod_cast hk1
    have : 0 ≤ Real.log (16 * (k : ℝ)) := Real.log_nonneg (by linarith)
    positivity
  set L₀ : ℕ := ⌈4 * R * (A₁ + A₀) / (η ^ 2 * ε)⌉₊ + 1
  set L₁ : ℕ := ⌈(k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η)⌉₊ + 1
  set X₁ : ℕ := ⌈16 * (PP (Qz z) + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2)) / ε⌉₊
  have hp2X : ∀ᶠ X : ℕ in atTop, ∑ m ∈ Icc 1 (2 * X), hp m ≤ η * ε / 8 * ((2 * X : ℕ) : ℝ) :=
    (tendsto_atTop_mono (fun X => by omega : ∀ X : ℕ, X ≤ 2 * X) tendsto_id).eventually
      (hp_small (η * ε / 8) (by positivity))
  filter_upwards [B_ge hPNT z δ hδ, hHL k hk ε' hε', box_ge k hk1 (max L₀ L₁),
    eventually_ge_atTop (max (8 * k) X₁), hp2X] with X hB hA hLX hX hH
  set L := Erdos10.E1.exponentBoxLength k X
  set N : ℝ := (L : ℝ) ^ k
  have hX4 : 4 * k ≤ X := by have := le_of_max_le_left hX; omega
  have hX1 : X₁ ≤ X := le_of_max_le_right hX
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL1 : 1 ≤ L := by have := le_of_max_le_left hLX; omega
  have hLr : (1:ℝ) ≤ L := by exact_mod_cast hL1
  have hN : 0 < N := by positivity
  have hNL : (L : ℝ) ^ 2 ≤ N := pow_le_pow_right₀ hLr hk
  -- L ≥ kT/(Vη)
  have hLη : (VV (Qz z))⁻¹ * (k * ordTwo (PP (Qz z)) / L) ≤ η := by
    have h1 : (k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η) ≤ L := by
      have := Nat.le_ceil ((k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η))
      have h2 : (L₁ : ℝ) ≤ L := by exact_mod_cast le_of_max_le_right hLX
      simp only [L₁] at h2; push_cast at h2; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [inv_mul_le_iff₀ hV, div_le_iff₀ (by linarith)]
    linarith
  -- L ≥ 4R(A₁+A₀)/(η²ε)
  have hL0 : 4 * R * (A₁ + A₀) / (η ^ 2 * ε) ≤ L := by
    have := Nat.le_ceil (4 * R * (A₁ + A₀) / (η ^ 2 * ε))
    have h2 : (L₀ : ℝ) ≤ L := by exact_mod_cast le_of_max_le_left hLX
    simp only [L₀] at h2; push_cast at h2; linarith
  have hcount := count_failures k z X hk1 hX4 hL1 η hη hLη
  have hvar := var_le k z X hk1 hX4 δ ε' hδ.le hB hA R hR
  set W := ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2
  -- (i) the singular-series defect
  have hSd : ∑ aa ∈ Erdos10.E1.distinctPairs k L,
      (Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ)) -
        ld (Qz z) ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ))) ≤
      η ^ 2 * ε / 6 * N ^ 2 := by
    calc _ ≤ ∑ aa ∈ Erdos10.E1.distinctPairs k L, 2 * C2 *
          Tail (Qz z) ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ)) := by
          apply sum_le_sum; intro aa haa
          have hne : (Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ) ≠ 0 := by
            simp only [Erdos10.E1.distinctPairs, mem_filter, mem_univ, true_and] at haa
            omega
          exact sing_sub_ld_le (Qz z) (Qz_spec z) _ hne
      _ = 2 * C2 * ∑ aa ∈ Erdos10.E1.distinctPairs k L,
          Tail (Qz z) ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ)) := by
          rw [mul_sum]
      _ ≤ 2 * C2 * (Ct * τ * N ^ 2) :=
          mul_le_mul_of_nonneg_left (hz₀ z hzz₀ L hL1) (mul_nonneg (by norm_num) hC2)
      _ = 2 * C2 * Ct * τ * N ^ 2 := by ring
      _ ≤ η ^ 2 * ε / 6 * N ^ 2 := mul_le_mul_of_nonneg_right hτb (by positivity)
  -- (ii) the singular series
  set Ss := ∑ aa ∈ Erdos10.E1.distinctPairs k L,
    Erdos10.E1.fixedSingularSeries ((Erdos10.E1.fixedShift k L aa.1 : ℤ) - (Erdos10.E1.fixedShift k L aa.2 : ℤ))
  have hSs : ε' * Ss ≤ η ^ 2 * ε / 6 * N ^ 2 := by
    have h1 := hC₁ L hL1
    have h0 : 0 ≤ Ss := sum_nonneg (fun _ _ => sing_nonneg _)
    have h2 : Ss ≤ (|C₁| + 1) * N ^ 2 := by
      have : C₁ ≤ |C₁| + 1 := by have := le_abs_self C₁; linarith
      calc Ss ≤ C₁ * N ^ 2 := h1
        _ ≤ (|C₁| + 1) * N ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
    calc ε' * Ss ≤ ε' * ((|C₁| + 1) * N ^ 2) := mul_le_mul_of_nonneg_left h2 hε'.le
      _ = η ^ 2 * ε / 6 * N ^ 2 := by simp only [ε']; field_simp
  -- (iii) the diagonal
  set Dbd := Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m + X * (2 / VV (Qz z)) ^ 2
  have hDbd : Dbd ≤ X * (A₁ * L + A₀) := by
    have h1 := sumLambda_le X
    have h2 := log_le_box k X hk1 (by omega)
    have hX1r : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
    have h3 : 0 ≤ Real.log (2 * (X : ℝ)) := Real.log_nonneg (by linarith)
    have h4 : 0 ≤ ∑ m ∈ Icc 1 (2 * X), vonMangoldt m := sum_nonneg (fun _ _ => vonMangoldt_nonneg)
    have h5 : Real.log (2 * X) * ∑ m ∈ Icc 1 (2 * X), vonMangoldt m ≤
        (Real.log (16 * k) + L + 1) * ((Real.log 4 + 4) * (2 * X)) := mul_le_mul h2 h1 h4 (by linarith)
    simp only [Dbd, A₀, A₁]
    have e : (X : ℝ) * (2 / VV (Qz z)) ^ 2 = X * (4 / VV (Qz z) ^ 2) := by ring
    rw [e]; nlinarith
  have hRD : R * N * Dbd ≤ 4 * η ^ 2 * N ^ 2 * (X * ε / 16) := by
    have h1 : (R : ℝ) * (A₁ + A₀) ≤ η ^ 2 * ε * L / 4 := by
      rw [div_le_iff₀ (by positivity)] at hL0; linarith only [hL0]
    exact arith_RD R N Dbd X A₁ A₀ L η ε (Nat.cast_nonneg R) hXr.le hLr hNL hN hA₀ hDbd h1 hη hε
  -- the variance
  have hWb : W ≤ 4 * η ^ 2 * N ^ 2 * (X * ε / 8 + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2) + X * ε / 16) := by
    have e1 : (X : ℝ) * (η ^ 2 * ε / 6 * N ^ 2) + X * (η ^ 2 * ε / 6 * N ^ 2) +
        N ^ 2 * (2 * δ * X + 4 * (PP (Qz z) : ℝ) / VV (Qz z) ^ 2) + 4 * η ^ 2 * N ^ 2 * (X * ε / 16) =
        4 * η ^ 2 * N ^ 2 * (X * ε / 8 + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2) + X * ε / 16) := by
      simp only [δ]; field_simp; ring
    have hSdX := mul_le_mul_of_nonneg_left hSd hXr.le
    have hSsX : ε' * X * Ss ≤ X * (η ^ 2 * ε / 6 * N ^ 2) := by
      have := mul_le_mul_of_nonneg_left hSs hXr.le; nlinarith
    rw [← e1]
    linarith
  have hWdiv : W / (4 * η ^ 2 * N ^ 2) ≤ X * ε / 8 + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2) + X * ε / 16 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  -- the higher prime powers
  have hHdiv : (∑ m ∈ Icc 1 (2 * X), hp m) / (2 * η) ≤ X * ε / 8 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at hH
    nlinarith
  -- the small classes
  have hsm : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) ≤ (μ0 + 2 * δ') * X / 2 + PP (Qz z) := by
    have e : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) =
        (Ssm.card : ℝ) / PP (Qz z) * (X / 2) + Ssm.card := by field_simp
    rw [e]
    have h1 : (Ssm.card : ℝ) / PP (Qz z) ≤ μ0 + 2 * δ' := by rw [div_le_iff₀ hP0]; linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ X / 2 by positivity)
    linarith
  -- the constants
  have hconst : (PP (Qz z) : ℝ) + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2) ≤ X * ε / 16 := by
    have h1 := Nat.le_ceil (16 * (PP (Qz z) + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2)) / ε)
    have h2 : (X₁ : ℝ) ≤ X := by exact_mod_cast hX1
    have h3 : 16 * ((PP (Qz z) : ℝ) + PP (Qz z) / (η ^ 2 * VV (Qz z) ^ 2)) / ε ≤ X := by
      simp only [X₁] at h2; linarith
    rw [div_le_iff₀ hε] at h3; linarith
  -- assemble
  have hF : ((Erdos10.E1.oddFailures k X).card : ℝ) ≤ μ0 * X / 2 + X * ε / 2 := by
    have : δ' = ε / 8 := rfl
    nlinarith
  unfold Erdos10.E1.dyadicOddFailureDensity
  rw [div_le_iff₀ hXr]
  nlinarith

/-- **Theorem 8.3 = E1's `FixedLocal83Interface`**, modulo the named inputs `PNT_AP` and `GMean`. -/
theorem fixedLocal83 (hPNT : PNT_AP) (hG : E7.CollisionCons.DyadicMass) : Erdos10.E1.FixedLocal83Interface :=
  ⟨fun k hk ε hε => E7.FixedLocal.fixedLocal_lower k hk ε hε, fixedLocal_upper hPNT hG⟩

end E7.FL2
