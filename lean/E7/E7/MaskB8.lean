import E7.MaskB7

/-!
# E7 / Proposition `prop:barriers-maskedprimes` (b), modulo McDiarmid and PNT in progressions

`masked_b : McDiarmidProd → PNT_AP → MaskedB DeltaK`: for `0 < ω ≤ 1`, `k ≥ 2`, almost surely, for every
`ε > 0` and all large `X`,
`Σ_{n∈(X,2X]} R_b(n)² ≥ (1 + Δ_k + c'_k − ε) (Σ_n R_b(n))²/(X/2)`, `c'_k = (3/8) ω 2^{−k−1} e^{−28k}`.

Assembly: baseline `Σ R² ≥ 2XN²(1 + Δ_k^{(z)} − θ)` (`baseline_RR`, `Δ^{(z)} → Δ_k`), prime powers (`transfer`),
pair moments `E R_b(n)² ≥ (1 + μ_k e^{−28k}·1_J(n)) R_p(n)²` (`integral_RbF_sq`), the interval `J` (`exists_J`,
`|J| ≥ 3X/8 − 1`) with `Σ_J R_p² ≥ 2N²(|J| − θX)` (`sum_J_sq`), concentration (`ae_FF`) and `Σ R_b ≤ (1+θ)NX`
(`ae_sumRb`).
-/

open MeasureTheory Finset Filter Real
open ArithmeticFunction

namespace E7.Mask

open E7.FL2

lemma Rb_nonneg (w : ℝ) (hw : 0 ≤ w) (ω : ∀ m : ℕ × ℕ, ZMod (Nm m) → Bool) (k X n : ℕ) : 0 ≤ Rb w ω k X n := by
  unfold Rb; apply sum_nonneg; intro a _; split_ifs
  · apply mul_nonneg _ vonMangoldt_nonneg
    by_cases h : n - shift a ∈ Psurv ω
    · exact le_trans zero_le_one ((bw_bounds w hw ω _).2 h).1
    · rw [(bw_bounds w hw ω _).1 h]
  · exact le_rfl

lemma DeltaK_nonneg (k : ℕ) : 0 ≤ Erdos10.Variance.DeltaK k :=
  tsum_nonneg (fun e => Erdos10.Variance.deltaTerm_nonneg k e)

set_option maxHeartbeats 1000000 in
/-- **Proposition `prop:barriers-maskedprimes` (b)** -/
theorem masked_b (hMc : McDiarmidProd) (hPNT : PNT_AP) : MaskedB (fun k => Erdos10.Variance.DeltaK k) := by
  intro w hw0 hw1 k hk2
  have hk : 1 ≤ k := by omega
  filter_upwards [ae_FF hMc w hw0.le hw1 k hk, ae_sumRb hMc hPNT w hw0 hw1 k hk] with ω hFF hsum
  intro ε hε
  set Δ := Erdos10.Variance.DeltaK k
  set c := muk w k * Real.exp (-(28 * (k : ℝ)))
  have hc0 : 0 ≤ c := mul_nonneg (div_nonneg hw0.le (by positivity)) (Real.exp_pos _).le
  set K := 1 + Δ + 3 / 8 * w / 2 ^ (k + 1) * Real.exp (-(28 * (k : ℝ)))
  have hcK : 3 / 8 * w / 2 ^ (k + 1) * Real.exp (-(28 * (k : ℝ))) = 3 / 8 * c := by simp only [c, muk]; ring
  have hΔ0 : 0 ≤ Δ := DeltaK_nonneg k
  have hK0 : 0 ≤ K := by simp only [K]; rw [hcK]; linarith
  -- choice of `z`
  obtain ⟨z, hz⟩ : ∃ z, Δ - ε / 4 ≤ DeltaFin k (Qz z) := by
    have h := DeltaFin_tendsto k hk
    have hev := (Metric.tendsto_nhds.mp h) (ε / 4) (by positivity)
    obtain ⟨z, hz⟩ := hev.exists
    refine ⟨z, ?_⟩
    rw [Real.dist_eq, abs_lt] at hz
    have : DeltaFin k (Qe z) = DeltaFin k (Qz z) := rfl
    linarith [hz.1]
  -- choice of `θ` and `n`
  set θ := min (ε / (4 * (3 + c + 3 * K) + 4)) 1
  have hM0 : 0 < 4 * (3 + c + 3 * K) + 4 := by linarith
  have hθ : 0 < θ := lt_min (div_pos hε hM0) one_pos
  have hθ1 : θ ≤ 1 := min_le_right _ _
  have hθε : (3 + c + 3 * K) * θ ≤ ε / 4 := by
    have h1 : θ ≤ ε / (4 * (3 + c + 3 * K) + 4) := min_le_left _ _
    have h2 : (3 + c + 3 * K) * θ ≤ (3 + c + 3 * K) * (ε / (4 * (3 + c + 3 * K) + 4)) :=
      mul_le_mul_of_nonneg_left h1 (by linarith)
    refine h2.trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hM0 (by norm_num)]; nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 1 / (n + 1 : ℝ) ≤ ε / 8 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (8 / ε)
    refine ⟨n, ?_⟩
    rw [div_le_iff₀ (by positivity)]
    rw [div_lt_iff₀ hε] at hn; nlinarith
  have h2X : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X two_pos) tendsto_id
  filter_upwards [hFF n, hsum θ hθ, E7.MaskB.baseline_RR hPNT k hk z θ hθ, h2X.eventually (hp_log_small (θ / 4) (by positivity)),
    exists_J k hk, sum_J_sq hPNT k hk θ hθ, eventually_ge_atTop (4 * k), eventually_ge_atTop 16,
    eventually_ge_atTop (Nat.ceil (8 * c / ε))] with X hF hS hbase hhp hJ hJsq hX4 hX16 hXc
  obtain ⟨A, B, j, hXA, hAB, hB2, hBA, hr, hLj, hband⟩ := hJ
  set N := (LX k X : ℝ) ^ k
  have hXr16 : (16 : ℝ) ≤ X := by exact_mod_cast hX16
  have hX0 : (0 : ℝ) < X := by linarith
  have hN0 : 0 ≤ N := by positivity
  -- `Σ R_b² = FF`
  have hRb2 : ∑ n ∈ Ioc X (2 * X), Rb w ω k X n ^ 2 = FF w (2 * X) (proj (2 * X) ω) k X := by
    unfold FF; apply sum_congr rfl; intro m hm; rw [Rb_eq w ω k X m hk hX4 hm]
  -- `E FF ≥ Σ R_p² + c Σ_J R_p²`
  have hEFF : ∑ m ∈ Ioc X (2 * X), RRp k X m ^ 2 + c * ∑ m ∈ Ioc A B, RRp k X m ^ 2 ≤
      ∫ y, FF w (2 * X) y k X ∂(lawX w (2 * X)) := by
    unfold FF
    rw [integral_finsetSum _ (fun _ _ => integrable_fin w _ _)]
    have hsub : Ioc A B ⊆ Ioc X (2 * X) := by
      intro m hm; rw [mem_Ioc] at hm ⊢; omega
    rw [mul_sum, ← sum_filter_add_sum_filter_not (Ioc X (2 * X)) (fun m => m ∈ Ioc A B)]
    rw [show (Ioc X (2 * X)).filter (fun m => m ∈ Ioc A B) = Ioc A B by
      ext m; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hsub h, h⟩]
    rw [← sum_filter_add_sum_filter_not (Ioc X (2 * X)) (fun m => m ∈ Ioc A B)]
    rw [show (Ioc X (2 * X)).filter (fun m => m ∈ Ioc A B) = Ioc A B by
      ext m; simp only [mem_filter]; constructor
      · exact fun h => h.2
      · exact fun h => ⟨hsub h, h⟩]
    have h1 : ∀ m ∈ Ioc A B, RRp k X m ^ 2 + c * RRp k X m ^ 2 ≤
        ∫ y, RbF w (2 * X) y k X m ^ 2 ∂(lawX w (2 * X)) := by
      intro m hm
      have hm2 : m ≤ 2 * X := by rw [mem_Ioc] at hm; omega
      have := integral_RbF_sq w hw0.le k X m hm2 c hc0
        (pair_hyp_band w hw0.le k X m j hm2 hr hLj (hband m hm))
      linarith
    have h2 : ∀ m ∈ (Ioc X (2 * X)).filter (fun m => m ∉ Ioc A B), RRp k X m ^ 2 ≤
        ∫ y, RbF w (2 * X) y k X m ^ 2 ∂(lawX w (2 * X)) := by
      intro m hm
      have hm2 : m ≤ 2 * X := by rw [mem_filter, mem_Ioc] at hm; omega
      have := integral_RbF_sq w hw0.le k X m hm2 0 le_rfl (pair_hyp_one w hw0.le k X m hm2)
      linarith
    have := add_le_add (sum_le_sum h1) (sum_le_sum h2)
    rw [sum_add_distrib] at this
    linarith
  -- the pieces
  have hT := transfer k X hk hX4
  have hhp' : 2 * N ^ 2 * Real.log ((2 * X : ℕ) : ℝ) * ∑ m ∈ Icc 1 (2 * X), hp m ≤ θ * X * N ^ 2 := by
    have e : ((2 * X : ℕ) : ℝ) = 2 * X := by push_cast; ring
    have h1 := hhp; rw [e] at h1
    calc 2 * N ^ 2 * Real.log ((2 * X : ℕ) : ℝ) * ∑ m ∈ Icc 1 (2 * X), hp m
        = 2 * N ^ 2 * (Real.log (2 * (X : ℝ)) * ∑ m ∈ Icc 1 (2 * X), hp m) := by rw [e]; ring
      _ ≤ 2 * N ^ 2 * (θ / 4 * (2 * X)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = θ * X * N ^ 2 := by ring
  have hD : (X : ℝ) / 4 ≤ (B : ℝ) - A := by linarith
  have hJ2 := hJsq A B hXA hAB hB2 hD
  have hbase' : 2 * X * N ^ 2 * (1 + DeltaFin k (Qz z) - θ) ≤ ∑ m ∈ Ioc X (2 * X), RR k (LX k X) m ^ 2 := hbase
  -- lower bound for `Σ R_b²`
  have hlow : 2 * X * N ^ 2 * (K - ε / 4 - 3 * θ / 2 - c * θ - c / X - ε / 16) ≤
      ∑ n ∈ Ioc X (2 * X), Rb w ω k X n ^ 2 := by
    rw [hRb2]
    have hF' := hF
    have hθ1' : 1 / (n + 1 : ℝ) * X * N ^ 2 ≤ ε / 8 * X * N ^ 2 := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn hX0.le) (sq_nonneg N)
    have hcJ : c * (2 * N ^ 2 * (((B : ℝ) - A) - θ * X)) ≤ c * ∑ m ∈ Ioc A B, RRp k X m ^ 2 :=
      mul_le_mul_of_nonneg_left hJ2 hc0
    have hcB : c * (2 * N ^ 2 * ((3 / 8 * X - 1) - θ * X)) ≤ c * (2 * N ^ 2 * (((B : ℝ) - A) - θ * X)) := by
      apply mul_le_mul_of_nonneg_left _ hc0
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hKexp : 2 * X * N ^ 2 * (K - ε / 4 - 3 * θ / 2 - c * θ - c / X - ε / 16) ≤
        2 * X * N ^ 2 * (1 + DeltaFin k (Qz z) - θ) - θ * X * N ^ 2 +
          c * (2 * N ^ 2 * ((3 / 8 * X - 1) - θ * X)) - ε / 8 * X * N ^ 2 := by
      have e : c * (2 * N ^ 2 * ((3 / 8 * X - 1) - θ * X)) = 2 * X * N ^ 2 * (3 / 8 * c - c * θ - c / X) := by
        field_simp; ring
      have hKdef : K = 1 + Δ + 3 / 8 * c := by simp only [K]; rw [hcK]
      rw [e, hKdef]
      have hP : 0 ≤ 2 * X * N ^ 2 := by positivity
      have h := mul_nonneg hP (sub_nonneg.mpr hz)
      have key : (2 * X * N ^ 2 * (1 + DeltaFin k (Qz z) - θ) - θ * X * N ^ 2 +
          2 * X * N ^ 2 * (3 / 8 * c - c * θ - c / X) - ε / 8 * X * N ^ 2) -
          2 * X * N ^ 2 * (1 + Δ + 3 / 8 * c - ε / 4 - 3 * θ / 2 - c * θ - c / X - ε / 16) =
          2 * X * N ^ 2 * (DeltaFin k (Qz z) - (Δ - ε / 4)) + ε / 16 * X * N ^ 2 * 0 := by ring
      linarith
    linarith
  -- upper bound for the left side
  by_cases hKε : K - ε ≤ 0
  · have : 0 ≤ (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 / ((X : ℝ) / 2) := by positivity
    have h0 : 0 ≤ ∑ n ∈ Ioc X (2 * X), Rb w ω k X n ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    show (K - ε) * (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 / ((X : ℝ) / 2) ≤ _
    rw [mul_div_assoc]
    exact le_trans (mul_nonpos_of_nonpos_of_nonneg hKε this) h0
  · push_neg at hKε
    have hS0 : 0 ≤ ∑ n ∈ Ioc X (2 * X), Rb w ω k X n := sum_nonneg (fun _ _ => Rb_nonneg w hw0.le ω k X _)
    have hS2 : (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 ≤ ((1 + θ) * (N * X)) ^ 2 := pow_le_pow_left₀ hS0 hS 2
    have hup : (K - ε) * (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 / ((X : ℝ) / 2) ≤
        2 * X * N ^ 2 * ((K - ε) * (1 + θ) ^ 2) := by
      rw [mul_div_assoc, div_eq_mul_inv]
      calc (K - ε) * ((∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 * ((X : ℝ) / 2)⁻¹)
          ≤ (K - ε) * (((1 + θ) * (N * X)) ^ 2 * ((X : ℝ) / 2)⁻¹) := by
            apply mul_le_mul_of_nonneg_left _ hKε.le
            exact mul_le_mul_of_nonneg_right hS2 (by positivity)
        _ = 2 * X * N ^ 2 * ((K - ε) * (1 + θ) ^ 2) := by field_simp
    -- `(K − ε)(1 + θ)² ≤ K − ε/4 − 3θ/2 − cθ − c/X − ε/16`
    have hcX : c / X ≤ ε / 8 := by
      have hXc' : 8 * c / ε ≤ X := le_trans (Nat.le_ceil _) (by exact_mod_cast hXc)
      rw [div_le_iff₀ hε] at hXc'
      rw [div_le_iff₀ hX0]; linarith
    have hineq : (K - ε) * (1 + θ) ^ 2 ≤ K - ε / 4 - 3 * θ / 2 - c * θ - c / X - ε / 16 := by
      have h0 : (1 + θ) ^ 2 ≤ 1 + 3 * θ := by nlinarith
      have h1 : (K - ε) * (1 + θ) ^ 2 ≤ (K - ε) * (1 + 3 * θ) := mul_le_mul_of_nonneg_left h0 hKε.le
      have h2 : (K - ε) * (1 + 3 * θ) = K - ε + 3 * (K * θ) - 3 * (ε * θ) := by ring
      have h3 : 0 ≤ ε * θ := (mul_pos hε hθ).le
      have h4 : (3 + c + 3 * K) * θ = 3 * θ + c * θ + 3 * (K * θ) := by ring
      linarith
    have : 0 ≤ 2 * X * N ^ 2 := by positivity
    calc (K - ε) * (∑ n ∈ Ioc X (2 * X), Rb w ω k X n) ^ 2 / ((X : ℝ) / 2)
        ≤ 2 * X * N ^ 2 * ((K - ε) * (1 + θ) ^ 2) := hup
      _ ≤ 2 * X * N ^ 2 * (K - ε / 4 - 3 * θ / 2 - c * θ - c / X - ε / 16) :=
          mul_le_mul_of_nonneg_left hineq this
      _ ≤ _ := hlow

end E7.Mask
