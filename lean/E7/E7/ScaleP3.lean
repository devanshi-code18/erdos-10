import E7.ScaleRam

/-!
# E7 / Theorem 8.6, piece P3: from `Var_{Q_c}` to the failure density (`P3Chebyshev`)

`p3Chebyshev`: for `k ≥ 2`, `c > 0`, modulo the dual large sieve (`E7.LS.DualLargeSieve`, the input of
8.5(iii)) and `DyadicMass` (E7, proved): if `Var_{Q_c} ≤ XN²(B + δ)` eventually for every `δ > 0`, then eventually
`|F_k(X)|/(X/2) ≤ Pr(D_∞ ≤ ε) + 16B/ε² + δ`. Route: `Rz = RS_{P_z}` (Ramanujan identity,
`RS_divisors_eq_Rz`), `Var(R − R_z) ≤ 2Var_{Q_c} + 2Σ(R_{Q_c} − R_z)²` and 8.5(iii) (`ls_iii`, which
needs `Q_c → ∞` and `4Q_c² ≤ X`, `Qc_ge`, `Qc_sq`), then E7's Chebyshev count `count_failures` and the
martingale step `measure_small_density`.
-/

open Finset Filter Real MeasureTheory

namespace E7.Scale

open Erdos10.Variance E7.FL2

/-- `L log 2 ≤ log X` -/
lemma box_mul_log2_le (k X : ℕ) (hX : 1 ≤ X) :
    (Erdos10.E1.exponentBoxLength k X : ℝ) * Real.log 2 ≤ Real.log X := by
  have h : 2 ^ (Erdos10.E1.exponentBoxLength k X) ≤ X := by
    unfold Erdos10.E1.exponentBoxLength
    rcases Nat.eq_zero_or_pos (X / (4 * k)) with h0 | h0
    · rw [h0, Nat.log_zero_right]; simpa using hX
    · exact (Nat.pow_log_le_self 2 h0.ne').trans (Nat.div_le_self _ _)
  have h' : (2 : ℝ) ^ (Erdos10.E1.exponentBoxLength k X) ≤ X := by exact_mod_cast h
  rw [← Real.log_pow]
  exact Real.log_le_log (by positivity) h'

/-- `L^{1−1/k} = L / L^{1/k}` -/
lemma Lpow_eq (k X : ℕ) (hL : 1 ≤ Erdos10.E1.exponentBoxLength k X) :
    Lpow k X = (Erdos10.E1.exponentBoxLength k X : ℝ) / (Erdos10.E1.exponentBoxLength k X : ℝ) ^ (1 / (k : ℝ)) := by
  have hL0 : (0 : ℝ) < Erdos10.E1.exponentBoxLength k X := by exact_mod_cast hL
  unfold Lpow
  rw [Real.rpow_sub hL0, Real.rpow_one]

/-- for `k ≥ 1`, `c > 0`, `θ > 0`: eventually `c L^{1−1/k} ≤ θ log X` -/
lemma Lpow_small (k : ℕ) (hk : 1 ≤ k) (c θ : ℝ) (hc : 0 < c) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, c * Lpow k X ≤ θ * Real.log X := by
  set A : ℝ := c / (θ * Real.log 2)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hA : 0 < A := by positivity
  filter_upwards [box_ge k hk (⌈A ^ k⌉₊ + 1), eventually_ge_atTop 1] with X hLX hX
  set L := Erdos10.E1.exponentBoxLength k X
  have hL1 : 1 ≤ L := by omega
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL1
  have hAL : A ^ k ≤ (L : ℝ) := by
    have := Nat.le_ceil (A ^ k)
    have h2 : ((⌈A ^ k⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLX
    push_cast at h2; linarith
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hLk : A ≤ (L : ℝ) ^ (1 / (k : ℝ)) := by
    have h1 : (A ^ k) ^ (1 / (k : ℝ)) = A := by
      rw [one_div]; exact Real.pow_rpow_inv_natCast hA.le (by omega)
    rw [← h1]
    exact Real.rpow_le_rpow (by positivity) hAL (by positivity)
  have hLk0 : 0 < (L : ℝ) ^ (1 / (k : ℝ)) := by positivity
  rw [Lpow_eq k X hL1]
  have hlog := box_mul_log2_le k X hX
  rw [mul_div_assoc', div_le_iff₀ hLk0]
  have h3 : c ≤ θ * Real.log 2 * (L : ℝ) ^ (1 / (k : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hLk (show 0 ≤ θ * Real.log 2 by positivity)
    simp only [A] at this
    rwa [mul_div_cancel₀ _ (by positivity)] at this
  calc c * L ≤ θ * Real.log 2 * (L : ℝ) ^ (1 / (k : ℝ)) * L := mul_le_mul_of_nonneg_right h3 hLr.le
    _ = θ * (L * Real.log 2) * (L : ℝ) ^ (1 / (k : ℝ)) := by ring
    _ ≤ θ * Real.log X * (L : ℝ) ^ (1 / (k : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ hLk0.le
        exact mul_le_mul_of_nonneg_left hlog hθ.le

/-- `Q_c → ∞` -/
lemma Qc_ge (k : ℕ) (hk : 1 ≤ k) (c : ℝ) (hc : 0 < c) (M : ℕ) : ∀ᶠ X : ℕ in atTop, M ≤ Qc c k X := by
  filter_upwards [Lpow_small k hk c (1 / 2) hc (by norm_num), eventually_ge_atTop (max 1 (M ^ 4))] with X hL hX
  have hX1 : 1 ≤ X := le_of_max_le_left hX
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  unfold Qc
  apply Nat.le_floor
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM; simp; positivity
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hval : Real.sqrt X * Real.exp (-(c / 2) * Lpow k X) = Real.exp (Real.log X / 2 - c / 2 * Lpow k X) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hXr, ← Real.exp_add]; congr 1; ring
  rw [hval]
  have hM4 : ((M ^ 4 : ℕ) : ℝ) ≤ X := by exact_mod_cast le_of_max_le_right hX
  have hlogM : 4 * Real.log M ≤ Real.log X := by
    have e : 4 * Real.log M = Real.log ((M : ℝ) ^ 4) := by rw [Real.log_pow]; norm_num
    rw [e]; push_cast at hM4; exact Real.log_le_log (by positivity) hM4
  calc (M : ℝ) = Real.exp (Real.log M) := (Real.exp_log hMr).symm
    _ ≤ Real.exp (Real.log X / 2 - c / 2 * Lpow k X) := by
        apply Real.exp_le_exp.mpr; linarith

/-- eventually `4 Q_c² ≤ X` -/
lemma Qc_sq (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) : ∀ᶠ X : ℕ in atTop, 4 * Qc c k X ^ 2 ≤ X := by
  filter_upwards [box_ge k (by omega) (⌈(Real.log 4 / c) ^ 2⌉₊ + 1), eventually_ge_atTop 1] with X hLX hX
  set L := Erdos10.E1.exponentBoxLength k X
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hXr : (0 : ℝ) ≤ X := by positivity
  -- `Lpow ≥ √L ≥ log 4 / c`
  have hexp : (1 / 2 : ℝ) ≤ 1 - 1 / (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)] at *
    have : 1 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have h1 : Real.sqrt L ≤ Lpow k X := by
    unfold Lpow; rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow_of_exponent_le hLr hexp
  have h2 : Real.log 4 / c ≤ Real.sqrt L := by
    have := Nat.le_ceil ((Real.log 4 / c) ^ 2)
    have h3 : ((⌈(Real.log 4 / c) ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLX
    push_cast at h3
    have h4 : (Real.log 4 / c) ^ 2 ≤ L := by linarith
    have h5 : 0 ≤ Real.log 4 / c := div_nonneg (Real.log_nonneg (by norm_num)) hc.le
    calc Real.log 4 / c = Real.sqrt ((Real.log 4 / c) ^ 2) := (Real.sqrt_sq h5).symm
      _ ≤ Real.sqrt L := Real.sqrt_le_sqrt h4
  have hcL : Real.log 4 ≤ c * Lpow k X := by
    have := mul_le_mul_of_nonneg_left (h2.trans h1) hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hE : 4 * Real.exp (-(c / 2) * Lpow k X) ^ 2 ≤ 1 := by
    rw [← Real.exp_nat_mul]
    have : (((2 : ℕ) : ℝ) * (-(c / 2) * Lpow k X)) = -(c * Lpow k X) := by push_cast; ring
    rw [this]
    have h6 : Real.exp (-(c * Lpow k X)) ≤ Real.exp (-Real.log 4) := Real.exp_le_exp.mpr (by linarith)
    have h7 : Real.exp (-Real.log 4) = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h7] at h6
    linarith
  have hQ : (Qc c k X : ℝ) ≤ Real.sqrt X * Real.exp (-(c / 2) * Lpow k X) :=
    Nat.floor_le (by positivity)
  have hQ2 : (Qc c k X : ℝ) ^ 2 ≤ X * Real.exp (-(c / 2) * Lpow k X) ^ 2 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ 2
    rwa [mul_pow, Real.sq_sqrt hXr] at this
  have : (4 * Qc c k X ^ 2 : ℝ) ≤ X := by nlinarith
  exact_mod_cast this

set_option maxHeartbeats 1600000 in
/-- **P3** (Chebyshev and martingale steps of 8.6(a)), modulo the dual large sieve (`DyadicMass` is proved by E7) -/
theorem p3Chebyshev (hLS : E7.LS.DualLargeSieve) (hG : E7.CollisionCons.DyadicMass) (k : ℕ) (hk : 2 ≤ k)
    (c : ℝ) (hc : 0 < c) : P3Chebyshev k c := by
  refine ⟨16, fun B hB ε hε δ hδ => ?_⟩
  have hk1 : 1 ≤ k := by omega
  set η := ε / 4 with hηdef
  have hη : 0 < η := by positivity
  set δ₁ := δ * ε ^ 2 / 128 with hδ₁def
  have hδ₁ : 0 < δ₁ := by positivity
  obtain ⟨z₀, hz₀⟩ := E7.LS.ls_iii hLS hG k hk δ₁ hδ₁
  obtain ⟨z, hzz₀, hzm⟩ :=
    ((eventually_ge_atTop z₀).and (measure_small_density k η (δ / 4) hη (by positivity))).exists
  have hV : 0 < VV (Qz z) := Vz_pos z
  have hPn : 0 < PP (Qz z) := (Pz_odd z).pos
  have hP0 : (0:ℝ) < PP (Qz z) := by exact_mod_cast hPn
  set με := Erdos10.E1.residueMeasure.real {r | Erdos10.E1.densityLimit k r ≤ ε}
  set Ssm := univ.filter (fun x : ZMod (PP (Qz z)) => Dens (Qz z) k (ordTwo (PP (Qz z))) x < 3 * η)
  have e4 : 4 * η = ε := by simp only [η]; ring
  have hSsm : (Ssm.card : ℝ) ≤ PP (Qz z) * (με + δ / 4) := by
    have hcyl := measure_cylinder k z (3 * η)
    have : (Ssm.card : ℝ) / PP (Qz z) ≤ με + δ / 4 := by
      have e : (Ssm.card : ℝ) / PP (Qz z) =
          Erdos10.E1.residueMeasure.real {r | Erdos10.E1.profiniteDensity k z r < 3 * η} := hcyl.symm
      rw [e]; have h := hzm; rw [e4] at h; exact h
    rw [div_le_iff₀ hP0] at this; linarith
  have hSsmP : (Ssm.card : ℝ) ≤ PP (Qz z) := by
    have : Ssm.card ≤ PP (Qz z) := (card_filter_le _ _).trans (by rw [card_univ, ZMod.card])
    exact_mod_cast this
  set L₁ : ℕ := ⌈(k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η)⌉₊ + 1
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : ℕ, 16 * (PP (Qz z) : ℝ) / δ ≤ X₁ := ⟨⌈16 * (PP (Qz z) : ℝ) / δ⌉₊, Nat.le_ceil _⟩
  have hp2X : ∀ᶠ X : ℕ in atTop, ∑ m ∈ Icc 1 (2 * X), hp m ≤ η * δ / 8 * ((2 * X : ℕ) : ℝ) :=
    (tendsto_atTop_mono (fun X => by omega : ∀ X : ℕ, X ≤ 2 * X) tendsto_id).eventually
      (hp_small (η * δ / 8) (by positivity))
  filter_upwards [hB δ₁ hδ₁, Qc_ge k hk1 c hc (PP (Qz z)), Qc_sq k hk c hc, box_ge k hk1 L₁,
    eventually_ge_atTop (max (64 * k ^ 2) X₁), hp2X] with X hVar hQge hQsq hLX hX hH
  set L := Erdos10.E1.exponentBoxLength k X
  set N : ℝ := (L : ℝ) ^ k
  set Q := Qc c k X
  have hX64 : 64 * k ^ 2 ≤ X := le_of_max_le_left hX
  have hX1 : X₁ ≤ X := le_of_max_le_right hX
  have hX4 : 4 * k ≤ X := by nlinarith
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hL1 : 1 ≤ L := by have : 1 ≤ L₁ := by simp only [L₁]; omega
                         omega
  have hN : 0 < N := by positivity
  have hLη : (VV (Qz z))⁻¹ * (k * ordTwo (PP (Qz z)) / L) ≤ η := by
    have h1 : (k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η) ≤ L := by
      have := Nat.le_ceil ((k * ordTwo (PP (Qz z)) : ℝ) / (VV (Qz z) * η))
      have h2 : (L₁ : ℝ) ≤ L := by exact_mod_cast hLX
      simp only [L₁] at h2; push_cast at h2; linarith
    rw [div_le_iff₀ (by positivity)] at h1
    rw [inv_mul_le_iff₀ hV, div_le_iff₀ (by exact_mod_cast (show 0 < L by omega))]
    linarith
  have hcount := count_failures k z X hk1 hX4 hL1 η hη hLη
  set W := ∑ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2
  have hls := hz₀ z hzz₀ X Q hX64 hQsq hQge
  -- `Var(R − R_z) ≤ 2Var_Q + 2Σ(R_Q − R_z)²`
  have hW : W ≤ 2 * VarQ k X Q + 2 * (δ₁ * X * N ^ 2) := by
    have hpt : ∀ n ∈ Ioc X (2 * X), (RR k L n - Rz k z L n) ^ 2 ≤
        2 * (RR k L n - E7.LS.RS k L ((Icc 1 Q).filter Odd) n) ^ 2 +
          2 * (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2 := by
      intro n _
      rw [RS_divisors_eq_Rz]
      nlinarith [sq_nonneg (RR k L n - 2 * E7.LS.RS k L ((Icc 1 Q).filter Odd) n + Rz k z L n)]
    calc W ≤ ∑ n ∈ Ioc X (2 * X), (2 * (RR k L n - E7.LS.RS k L ((Icc 1 Q).filter Odd) n) ^ 2 +
          2 * (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2) :=
          sum_le_sum hpt
      _ = 2 * VarQ k X Q + 2 * ∑ n ∈ Ioc X (2 * X),
          (E7.LS.RS k L ((Icc 1 Q).filter Odd) n - E7.LS.RS k L (PP (Qz z)).divisors n) ^ 2 := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]; rfl
      _ ≤ 2 * VarQ k X Q + 2 * (δ₁ * X * N ^ 2) := by linarith [hls]
  have hWb : W ≤ X * N ^ 2 * (2 * B + 4 * δ₁) := by
    have : VarQ k X Q ≤ X * N ^ 2 * (B + δ₁) := hVar
    nlinarith
  have hWdiv : W / (4 * η ^ 2 * N ^ 2) ≤ X * (B + 2 * δ₁) / (2 * η ^ 2) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h := mul_le_mul_of_nonneg_right hWb (show 0 ≤ 2 * η ^ 2 by positivity)
    nlinarith
  have hHdiv : (∑ m ∈ Icc 1 (2 * X), hp m) / (2 * η) ≤ X * δ / 8 := by
    rw [div_le_iff₀ (by positivity)]
    push_cast at hH
    nlinarith
  have hsm : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) ≤ (με + δ / 4) * X / 2 + PP (Qz z) := by
    have e : (Ssm.card : ℝ) * ((X : ℝ) / (2 * (PP (Qz z) : ℕ)) + 1) =
        (Ssm.card : ℝ) / PP (Qz z) * (X / 2) + Ssm.card := by field_simp
    rw [e]
    have h1 : (Ssm.card : ℝ) / PP (Qz z) ≤ με + δ / 4 := by rw [div_le_iff₀ hP0]; linarith
    have := mul_le_mul_of_nonneg_right h1 (show (0:ℝ) ≤ X / 2 by positivity)
    linarith
  have hconst : (PP (Qz z) : ℝ) ≤ X * δ / 16 := by
    have h2 : (X₁ : ℝ) ≤ X := by exact_mod_cast hX1
    have h3 : 16 * (PP (Qz z) : ℝ) / δ ≤ X := hX₁.trans h2
    rw [div_le_iff₀ hδ] at h3; linarith
  have hF : ((Erdos10.E1.oddFailures k X).card : ℝ) ≤
      (με + δ / 4) * X / 2 + X * δ / 16 + X * (B + 2 * δ₁) / (2 * η ^ 2) + X * δ / 8 := by
    linarith
  have hη2 : X * (B + 2 * δ₁) / (2 * η ^ 2) = X / 2 * (16 * B / ε ^ 2 + δ / 4) := by
    simp only [η, δ₁]; field_simp; ring
  unfold Erdos10.E1.dyadicOddFailureDensity
  rw [div_le_iff₀ hXr]
  rw [hη2] at hF
  nlinarith

end E7.Scale
