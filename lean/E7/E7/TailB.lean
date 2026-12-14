import E7.TailA

/-!
# E7 / Theorem 10.6 `thm:barriers-tail`: asymptotics and the theorem

Named input `Mertens2` (Mertens 1874; Hardy–Wright, Thm 427):
`Σ_{p≤x} 1/p = log log x + M + o(1)`.

`tail_cover`: fix `C > 0`, `3/4 ≤ θ ≤ 1`, `k ≥ 3`. For every `ε > 0`, for all large `H`, every odd
squarefree `W` with `log₂ W ≤ CH` and every choice of residues `r_q`,
`#{t ∈ [0,H)^k : Σ 2^{t_i} ≡ r_q (mod q) for some q ∣ W with d_q ≥ H^θ} ≤ (log(1/θ) + ε) H^k`.
(The paper's `k = 3` statement is the case `k = 3`.)
-/

open Finset BigOperators Filter Topology E7.Korobov E7.Capacity

namespace E7.Tail

/-- **named input**: Mertens' second theorem -/
def Mertens2 : Prop :=
  ∃ M : ℝ, Tendsto (fun x : ℝ => (∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p) - Real.log (Real.log x) - M)
    atTop (𝓝 0)

/-- `S(n) = Σ_{p ≤ n} 1/p` -/
noncomputable def S (n : ℕ) : ℝ := ∑ p ∈ Nat.primesLE n, (1 : ℝ) / p

/-- `Σ_{a<p≤b} 1/p` -/
noncomputable def SP (a b : ℕ) : ℝ := ∑ p ∈ (Nat.primesLE b).filter (fun p => a < p), (1 : ℝ) / p

lemma SP_eq (a b : ℕ) (hab : a ≤ b) : SP a b = S b - S a := by
  unfold SP S
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp; rw [Nat.mem_primesLE] at hp ⊢; exact ⟨hp.1.trans hab, hp.2⟩
  have hnot : (Nat.primesLE b).filter (fun p => ¬ a < p) = Nat.primesLE a := by
    ext p
    rw [mem_filter, Nat.mem_primesLE, Nat.mem_primesLE]
    constructor
    · intro h; exact ⟨by have := h.2; omega, h.1.2⟩
    · intro h; exact ⟨⟨h.1.trans hab, h.2⟩, by have := h.1; omega⟩
  have := sum_filter_add_sum_filter_not (Nat.primesLE b) (fun p => a < p) (fun p => (1 : ℝ) / p)
  rw [hnot] at this
  linarith

/-- Mertens at real arguments tending to infinity -/
lemma mertens_at (hM : Mertens2) : ∃ M : ℝ, ∀ ε > 0, ∃ x₀ : ℝ, ∀ x ≥ x₀,
    |S ⌊x⌋₊ - Real.log (Real.log x) - M| ≤ ε := by
  obtain ⟨M, hM⟩ := hM
  refine ⟨M, fun ε hε => ?_⟩
  have := (Metric.tendsto_nhds.mp hM) ε hε
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp this
  exact ⟨x₀, fun x hx => by have := hx₀ x hx; rw [Real.dist_eq, sub_zero] at this; exact this.le⟩

/-- `Σ_{H^θ < p ≤ H} 1/p ≤ log(1/θ) + ε` eventually -/
lemma mertens_interval (hM : Mertens2) (θ : ℝ) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, SP ⌊(H : ℝ) ^ θ⌋₊ H ≤ Real.log (1 / θ) + ε := by
  obtain ⟨M, hM⟩ := mertens_at hM
  obtain ⟨x₀, hx₀⟩ := hM (ε / 2) (by positivity)
  have hpow : Tendsto (fun H : ℕ => (H : ℝ) ^ θ) atTop atTop :=
    (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  filter_upwards [hpow.eventually_ge_atTop (max x₀ 2), tendsto_natCast_atTop_atTop.eventually_ge_atTop (max x₀ 2)]
    with H h1 h2
  have hH2 : (2:ℝ) ≤ H := le_of_max_le_right h2
  have hHθ : (H : ℝ) ^ θ ≤ H := by
    calc (H : ℝ) ^ θ ≤ (H : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hθ1
      _ = H := Real.rpow_one _
  have hfl : ⌊(H : ℝ) ^ θ⌋₊ ≤ H := by
    have := Nat.floor_le_floor hHθ; rwa [Nat.floor_natCast] at this
  rw [SP_eq _ _ hfl]
  have e1 := hx₀ H (le_of_max_le_left h2)
  have e2 := hx₀ _ (le_of_max_le_left h1)
  rw [Nat.floor_natCast] at e1
  have hlogH : 0 < Real.log H := Real.log_pos (by linarith)
  have hll : Real.log (Real.log ((H : ℝ) ^ θ)) = Real.log θ + Real.log (Real.log H) := by
    rw [Real.log_rpow (by linarith), Real.log_mul hθ.ne' hlogH.ne']
  rw [hll] at e2
  rw [abs_le] at e1 e2
  rw [one_div, Real.log_inv]
  linarith

/-- `Σ_{δH < p ≤ N₀H} 1/p ≤ ε` eventually -/
lemma mertens_ratio (hM : Mertens2) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (N₀ : ℕ) (hN₀ : 1 ≤ N₀) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, SP ⌊δ * H⌋₊ (N₀ * H) ≤ ε := by
  obtain ⟨M, hM⟩ := mertens_at hM
  obtain ⟨x₀, hx₀⟩ := hM (ε / 4) (by positivity)
  -- log(N₀H)/log(δH) → 1
  have hratio : Tendsto (fun H : ℕ => Real.log (Real.log ((N₀ : ℝ) * H)) - Real.log (Real.log (δ * H))) atTop (𝓝 0) := by
    have hlog : Tendsto (fun H : ℕ => Real.log (H : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hq : Tendsto (fun H : ℕ => (Real.log N₀ + Real.log H) / (Real.log δ + Real.log H)) atTop (𝓝 1) := by
      have h1 : Tendsto (fun H : ℕ => (Real.log N₀ / Real.log H + 1) / (Real.log δ / Real.log H + 1)) atTop (𝓝 ((0 + 1) / (0 + 1))) := by
        apply Tendsto.div _ _ (by norm_num)
        · exact (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
        · exact (tendsto_const_nhds.div_atTop hlog).add tendsto_const_nhds
      rw [show ((0:ℝ) + 1) / (0 + 1) = 1 by norm_num] at h1
      apply h1.congr'
      filter_upwards [hlog.eventually_gt_atTop 0] with H hH
      field_simp
    have := ((Real.continuousAt_log (by norm_num : (1:ℝ) ≠ 0)).tendsto.comp hq)
    rw [Real.log_one] at this
    apply this.congr'
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (max (1 / δ) 1)] with H hH
    have hH1 : (1:ℝ) < H := lt_of_le_of_lt (le_max_right _ _) hH
    have hδH : 1 < δ * H := by
      have := lt_of_le_of_lt (le_max_left _ _) hH
      rw [div_lt_iff₀ hδ] at this; linarith
    have hN : (1:ℝ) ≤ N₀ := by exact_mod_cast hN₀
    have hA : 0 < Real.log N₀ + Real.log H := by
      have := Real.log_nonneg hN; have := Real.log_pos hH1; linarith
    have hB : 0 < Real.log δ + Real.log H := by
      rw [← Real.log_mul hδ.ne' (by positivity)]; exact Real.log_pos hδH
    simp only [Function.comp]
    rw [Real.log_div hA.ne' hB.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_mul hδ.ne' (by positivity)]
  have hev := (Metric.tendsto_nhds.mp hratio) (ε / 2) (by positivity)
  filter_upwards [hev, tendsto_natCast_atTop_atTop.eventually_ge_atTop (max (x₀ / δ) (max x₀ (max (2 / δ) 2)))]
    with H hr hH
  have hH2 : (2:ℝ) ≤ H := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hH))
  have hδH : x₀ ≤ δ * H := by
    have := le_of_max_le_left hH; rw [div_le_iff₀ hδ] at this; linarith
  have hδH2 : 2 ≤ δ * H := by
    have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hH))
    rw [div_le_iff₀ hδ] at this; linarith
  have hN : (1:ℝ) ≤ N₀ := by exact_mod_cast hN₀
  have hNH : x₀ ≤ (N₀ : ℝ) * H := by
    have := le_trans (le_max_left _ _) (le_of_max_le_right hH); nlinarith
  have hfl : ⌊δ * H⌋₊ ≤ N₀ * H := by
    have h1 : δ * H ≤ (N₀ * H : ℕ) := by
      push_cast
      have := le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_of_max_le_right hH))
      have hH0 : (0:ℝ) ≤ H := by positivity
      nlinarith
    have := Nat.floor_le_floor h1; rwa [Nat.floor_natCast] at this
  rw [SP_eq _ _ hfl]
  have e1 := hx₀ ((N₀ : ℝ) * H) hNH
  have e2 := hx₀ (δ * H) hδH
  rw [show ⌊(N₀ : ℝ) * H⌋₊ = N₀ * H by exact_mod_cast Nat.floor_natCast (N₀ * H)] at e1
  rw [Real.dist_eq, sub_zero, abs_lt] at hr
  rw [abs_le] at e1 e2
  linarith

end E7.Tail
