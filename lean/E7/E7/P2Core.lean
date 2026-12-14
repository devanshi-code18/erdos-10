import E7.P2Split
import E7.ScaleP3

/-!
# E7 / Theorem 8.6, piece P2: the (a) core

`p2Core : DualLargeSieve → McDiarmid → 2 ≤ k → 0 < c → P2Core k c`, with `K = 2^{k+1} C`
(`C` from `Σ_{m∈I'}(Λ − Λ_Q)² ≤ C X log X`). Chain: `Var_{Q_c} ≤ ∫|T|²|U|^{2k}` (P1),
split at `λ² = 16π²c L^{−1/k}`: the small-`U` part is `≤ (16π²c)^k L^{−1} N² Σ t² ≤ 2^{k+1}C (8π²c)^k X N²`
(8.5(ii) + Chebyshev, `log X ≤ 2L`), the large-`U` part is `≤ N² X e^{2cL^{1−1/k}} · 4e^{−4cL^{1−1/k}}`
(the pointwise hypothesis + 8.4).
-/

open Finset BigOperators MeasureTheory Filter Topology E7.Char

namespace E7.P2

open E7.Scale

/-- `Σ_{m∈I'} (Λ(m) − Λ_Q(m))² ≤ C X log X` -/
lemma tsq_bound (hLS : E7.LS.DualLargeSieve) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X Q : ℕ, 3 ≤ Q → 4 * Q ^ 2 ≤ X →
    ∑ m ∈ Ip X, ((ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m) ^ 2 ≤ C * X * Real.log X := by
  obtain ⟨K₀, hK₀⟩ := E7.LS.ls_ii hLS
  refine ⟨4 * (Real.log 4 + 4) * 2 + 2 * max K₀ 0, by positivity, fun X Q hQ hXQ => ?_⟩
  have hX36 : 36 ≤ X := by nlinarith
  have hXr : (36 : ℝ) ≤ X := by exact_mod_cast hX36
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlog2X : Real.log (2 * X) ≤ 2 * Real.log X := by
    rw [Real.log_mul (by norm_num) (by linarith), two_mul]
    have : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by linarith)
    linarith
  -- (x − y)² ≤ 2x² + 2y²
  have h1 : ∑ m ∈ Ip X, ((ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m) ^ 2 ≤
      2 * ∑ m ∈ Ip X, (ArithmeticFunction.vonMangoldt m : ℝ) ^ 2 + 2 * ∑ m ∈ Ip X, E7.LS.LamQ Q m ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum; intro m _; nlinarith [sq_nonneg ((ArithmeticFunction.vonMangoldt m : ℝ) + E7.LS.LamQ Q m)]
  -- Λ² part
  have hsub : Ip X ⊆ Icc 1 (2 * X) := by
    intro m hm; simp only [Ip, mem_Icc] at hm ⊢; constructor <;> omega
  have h2 : ∑ m ∈ Ip X, (ArithmeticFunction.vonMangoldt m : ℝ) ^ 2 ≤ 2 * Real.log X * ((Real.log 4 + 4) * (2 * X)) := by
    calc ∑ m ∈ Ip X, (ArithmeticFunction.vonMangoldt m : ℝ) ^ 2
        ≤ ∑ m ∈ Icc 1 (2 * X), (ArithmeticFunction.vonMangoldt m : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ m ∈ Icc 1 (2 * X), 2 * Real.log X * (ArithmeticFunction.vonMangoldt m : ℝ) := by
          apply sum_le_sum; intro m hm
          have hm2 : (m : ℝ) ≤ 2 * X := by exact_mod_cast (mem_Icc.mp hm).2
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (mem_Icc.mp hm).1
          have hΛ : (ArithmeticFunction.vonMangoldt m : ℝ) ≤ 2 * Real.log X :=
            ArithmeticFunction.vonMangoldt_le_log.trans ((Real.log_le_log (by linarith) hm2).trans hlog2X)
          have h0 : 0 ≤ (ArithmeticFunction.vonMangoldt m : ℝ) := ArithmeticFunction.vonMangoldt_nonneg
          nlinarith
      _ = 2 * Real.log X * ∑ m ∈ Icc 1 (2 * X), (ArithmeticFunction.vonMangoldt m : ℝ) := by rw [mul_sum]
      _ ≤ 2 * Real.log X * ((Real.log 4 + 4) * (2 * X)) :=
          mul_le_mul_of_nonneg_left (E7.FL2.sumLambda_le X) (by positivity)
  -- Λ_Q² part via 8.5(ii)
  have hIp : Ip X = Ioc (3 * X / 4 - 1) ((3 * X / 4 - 1) + (2 * X - (3 * X / 4 - 1))) := by
    ext m; simp only [Ip, mem_Icc, mem_Ioc]; constructor <;> intro h <;> omega
  have h3 : ∑ m ∈ Ip X, E7.LS.LamQ Q m ^ 2 ≤ max K₀ 0 * X * Real.log X := by
    rw [hIp]
    refine (hK₀ X Q hQ hXQ _ _ (by omega)).trans ?_
    have hQX : Real.log Q ≤ Real.log X := Real.log_le_log (by positivity) (by exact_mod_cast (show Q ≤ X by nlinarith))
    have hlogQ : 0 ≤ Real.log Q := Real.log_nonneg (by exact_mod_cast (show 1 ≤ Q by omega))
    calc K₀ * X * Real.log Q ≤ max K₀ 0 * X * Real.log Q :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hlogQ
      _ ≤ max K₀ 0 * X * Real.log X := mul_le_mul_of_nonneg_left hQX (by positivity)
  nlinarith [le_max_right K₀ 0]

/-- `R − R_Q = Σ_a t(n − s(a))` with `t = (Λ − Λ_Q)·1_{I'}` -/
lemma diff_eq (k X Q n : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) (hn : n ∈ Ioc X (2 * X)) :
    E7.FL2.RR k (Erdos10.E1.exponentBoxLength k X) n -
      E7.LS.RS k (Erdos10.E1.exponentBoxLength k X) ((Icc 1 Q).filter Odd) n =
    ∑ a : Fin k → Fin (Erdos10.E1.exponentBoxLength k X),
      (fun m => if m ∈ Ip X then (ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m else 0)
        (n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a) := by
  unfold E7.FL2.RR E7.LS.RS
  rw [← sum_sub_distrib]
  apply sum_congr rfl; intro a _
  have hs := le_trans (Nat.mul_le_mul_left 4 (E7.FL2.fixedShift_le k (Erdos10.E1.exponentBoxLength k X) a))
    (E7.FL2.box_le k X hk hX)
  have hn' := mem_Ioc.mp hn
  have hmem : n - Erdos10.E1.fixedShift k (Erdos10.E1.exponentBoxLength k X) a ∈ Ip X := by
    simp only [Ip, mem_Icc]; constructor <;> omega
  simp only [if_pos hmem]
  rfl

/-- **P2** (the (a) core of 8.6), modulo the dual large sieve and McDiarmid -/
theorem p2Core (hLS : E7.LS.DualLargeSieve) (hMc : E7.Level.McDiarmid) (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) :
    P2Core k c := by
  obtain ⟨C, hC0, hC⟩ := tsq_bound hLS
  refine ⟨2 ^ (k + 1) * C, fun δ hδ => ?_⟩
  have hk1 : 1 ≤ k := by omega
  set A : ℝ := max (Real.log (4 / δ) / (2 * c)) 0
  filter_upwards [E7.Scale.Qc_ge k hk1 c hc 3, E7.Scale.Qc_sq k hk c hc, eventually_ge_atTop (4 * k),
    E7.FL2.box_ge k hk1 (⌈A ^ 2⌉₊ + ⌈Real.log (16 * k)⌉₊ + 2)] with X hQ3 hQsq hX4 hLb
  intro hyp
  set L := Erdos10.E1.exponentBoxLength k X
  set Q := Qc c k X
  have hL1 : 1 ≤ L := by omega
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL1
  have hL0 : (0 : ℝ) < L := by linarith
  have hX1 : 1 ≤ X := by omega
  set t : ℕ → ℝ := fun m => if m ∈ Ip X then (ArithmeticFunction.vonMangoldt m : ℝ) - E7.LS.LamQ Q m else 0
  set T : ℝ → ℂ := fun α => ∑ m ∈ Ip X, (t m : ℂ) * ee (m * α)
  have hTeq : ∀ α, T α = Sexp X α - SQexp Q X α := by
    intro α; simp only [T, t, Sexp, SQexp]; rw [← sum_sub_distrib]
    apply sum_congr rfl; intro m hm; rw [if_pos hm]; push_cast; ring
  -- Var ≤ ∫|T|²|U|^{2k}
  have hvar : VarQ k X Q ≤ ∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) := by
    have hp1 := E7.P1.p1_parseval k X t hX4 (fun m hm => by
      by_contra h; exact hm (by simp only [t, if_neg h]))
    unfold VarQ
    rw [sum_congr rfl (fun n hn => by rw [diff_eq k X Q n hk1 hX4 hn])]
    exact hp1
  -- the split
  set lam : ℝ := Real.sqrt (16 * Real.pi ^ 2 * c * (L : ℝ) ^ (-(1 / (k : ℝ))))
  have hlamsq : lam ^ 2 = 16 * Real.pi ^ 2 * c * (L : ℝ) ^ (-(1 / (k : ℝ))) := Real.sq_sqrt (by positivity)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  set M : ℝ := X * Real.exp (2 * c * Lpow k X)
  have hM : ∀ α, ‖T α‖ ^ 2 ≤ M := by
    intro α
    rw [hTeq]
    have h := hyp α
    have h0 : 0 ≤ ‖Sexp X α - SQexp Q X α‖ := norm_nonneg _
    calc ‖Sexp X α - SQexp Q X α‖ ^ 2 ≤ (Real.sqrt X * Real.exp (c * Lpow k X)) ^ 2 := pow_le_pow_left₀ h0 h 2
      _ = M := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← Real.exp_nat_mul]; simp only [M]; push_cast; ring_nf
  have hTc : Continuous T := continuous_finsetSum _ (fun m _ => continuous_const.mul (E7.P1.ee_cont _))
  have hsplit := split_bound L k T hTc lam M hlam hM
  have hlev := E7.Level.level_set hMc L hL1 lam hlam
  have hvol : (volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖}).toReal ≤
      4 * Real.exp (-lam ^ 2 * L / (4 * Real.pi ^ 2)) :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hlev
  have hpar := parseval_T (Ip X) t
  have htsq : ∑ m ∈ Ip X, t m ^ 2 ≤ C * X * Real.log X := by
    refine le_trans (le_of_eq ?_) (hC X Q hQ3 hQsq)
    apply sum_congr rfl; intro m hm; simp only [t, if_pos hm]
  -- exponent bookkeeping
  have hLk : (L : ℝ) ^ (-(1 / (k : ℝ))) * L = Lpow k X := by
    unfold Lpow
    rw [show (1 : ℝ) - 1 / k = -(1 / k) + 1 by ring, Real.rpow_add hL0, Real.rpow_one]
  have hexp : -lam ^ 2 * L / (4 * Real.pi ^ 2) = -(4 * c * Lpow k X) := by
    rw [hlamsq, ← hLk]; field_simp; ring
  have hlamL : (lam * L) ^ (2 * k) = (16 * Real.pi ^ 2 * c) ^ k * (L : ℝ) ^ (2 * k) / L := by
    rw [mul_pow, pow_mul, hlamsq, mul_pow, ← Real.rpow_natCast ((L : ℝ) ^ (-(1 / (k : ℝ)))) k,
      ← Real.rpow_mul hL0.le]
    have : -(1 / (k : ℝ)) * (k : ℝ) = -1 := by field_simp
    rw [this, Real.rpow_neg_one]
    field_simp
  -- log X ≤ 2L
  have hlogL : Real.log X ≤ 2 * L := by
    have h1 := E7.FL2.log_le_box k X hk1 hX1
    have h2 : Real.log X ≤ Real.log (2 * X) := Real.log_le_log (by positivity) (by linarith [(by exact_mod_cast hX1 : (1:ℝ) ≤ X)])
    have h3 : Real.log (16 * k) ≤ ⌈Real.log (16 * k)⌉₊ := Nat.le_ceil _
    have h4 : ((⌈A ^ 2⌉₊ + ⌈Real.log (16 * k)⌉₊ + 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLb
    push_cast at h4
    have : (0:ℝ) ≤ ⌈A ^ 2⌉₊ := Nat.cast_nonneg _
    linarith
  -- Lpow ≥ √L ≥ A
  have hLpow : A ≤ Lpow k X := by
    have h1 : (L : ℝ) ^ ((1 : ℝ) / 2) ≤ Lpow k X := by
      unfold Lpow
      apply Real.rpow_le_rpow_of_exponent_le hLr
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2)]
      have : 1 / (k : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
      linarith
    have h2 : A ≤ (L : ℝ) ^ ((1 : ℝ) / 2) := by
      rw [← Real.sqrt_eq_rpow]
      apply Real.le_sqrt_of_sq_le
      have h4 : ((⌈A ^ 2⌉₊ + ⌈Real.log (16 * k)⌉₊ + 2 : ℕ) : ℝ) ≤ L := by exact_mod_cast hLb
      push_cast at h4
      have : A ^ 2 ≤ ⌈A ^ 2⌉₊ := Nat.le_ceil _
      have : (0:ℝ) ≤ ⌈Real.log (16 * k)⌉₊ := Nat.cast_nonneg _
      linarith
    linarith
  have hsmall : 4 * Real.exp (-(2 * c * Lpow k X)) ≤ δ := by
    have hA : Real.log (4 / δ) / (2 * c) ≤ A := le_max_left _ _
    have : Real.log (4 / δ) ≤ 2 * c * Lpow k X := by
      rw [div_le_iff₀ (by positivity)] at hA; nlinarith
    have he : Real.exp (-(2 * c * Lpow k X)) ≤ δ / 4 := by
      have hl : Real.log (δ / 4) = -Real.log (4 / δ) := by
        rw [Real.log_div hδ.ne' (by norm_num), Real.log_div (by norm_num) hδ.ne']; ring
      calc Real.exp (-(2 * c * Lpow k X)) ≤ Real.exp (Real.log (δ / 4)) := Real.exp_le_exp.mpr (by rw [hl]; linarith)
        _ = δ / 4 := Real.exp_log (by positivity)
    linarith
  -- assemble
  have hN : ((L : ℝ) ^ k) ^ 2 = (L : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have hXr : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  have hNpos : (0 : ℝ) ≤ (L : ℝ) ^ (2 * k) := by positivity
  have hpow : (16 * Real.pi ^ 2 * c) ^ k = 2 ^ k * (8 * Real.pi ^ 2 * c) ^ k := by
    rw [← mul_pow]; ring_nf
  calc VarQ k X Q ≤ ∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2 * ‖E7.Level.Usum L α‖ ^ (2 * k) := hvar
    _ ≤ (lam * L) ^ (2 * k) * (∫ α in (0 : ℝ)..1, ‖T α‖ ^ 2) +
          (L : ℝ) ^ (2 * k) * M * (volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ lam * L ≤ ‖E7.Level.Usum L α‖}).toReal := hsplit
    _ ≤ (16 * Real.pi ^ 2 * c) ^ k * (L : ℝ) ^ (2 * k) / L * (C * X * Real.log X) +
          (L : ℝ) ^ (2 * k) * M * (4 * Real.exp (-(4 * c * Lpow k X))) := by
        rw [hlamL, ← hexp]
        apply add_le_add
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          simp only [T]; rw [hpar]; exact htsq
        · apply mul_le_mul_of_nonneg_left hvol (by positivity)
    _ ≤ (16 * Real.pi ^ 2 * c) ^ k * (L : ℝ) ^ (2 * k) * (2 * C * X) +
          (L : ℝ) ^ (2 * k) * X * (4 * Real.exp (-(2 * c * Lpow k X))) := by
        apply add_le_add
        · rw [div_mul_eq_mul_div, div_le_iff₀ hL0]
          have : C * X * Real.log X ≤ C * X * (2 * L) := mul_le_mul_of_nonneg_left hlogL (by positivity)
          have hpos : 0 ≤ (16 * Real.pi ^ 2 * c) ^ k * (L : ℝ) ^ (2 * k) := by positivity
          nlinarith
        · apply le_of_eq
          simp only [M]
          rw [show (L : ℝ) ^ (2 * k) * (X * Real.exp (2 * c * Lpow k X)) * (4 * Real.exp (-(4 * c * Lpow k X))) =
              (L : ℝ) ^ (2 * k) * X * (4 * (Real.exp (2 * c * Lpow k X) * Real.exp (-(4 * c * Lpow k X)))) by ring,
            ← Real.exp_add]
          ring_nf
    _ ≤ X * ((L : ℝ) ^ k) ^ 2 * (2 ^ (k + 1) * C * (8 * Real.pi ^ 2 * c) ^ k + δ) := by
        rw [hN, hpow]
        have h1 : (L : ℝ) ^ (2 * k) * X * (4 * Real.exp (-(2 * c * Lpow k X))) ≤ (L : ℝ) ^ (2 * k) * X * δ :=
          mul_le_mul_of_nonneg_left hsmall (by positivity)
        have e1 : 2 ^ k * (8 * Real.pi ^ 2 * c) ^ k * (L : ℝ) ^ (2 * k) * (2 * C * X) =
            X * (L : ℝ) ^ (2 * k) * (2 ^ k * 2 * C * (8 * Real.pi ^ 2 * c) ^ k) := by ring
        have e2 : X * (L : ℝ) ^ (2 * k) * (2 ^ (k + 1) * C * (8 * Real.pi ^ 2 * c) ^ k + δ) =
            X * (L : ℝ) ^ (2 * k) * (2 ^ k * 2 * C * (8 * Real.pi ^ 2 * c) ^ k) + (L : ℝ) ^ (2 * k) * X * δ := by ring
        rw [e1, e2]
        linarith

/-- **Theorem 8.6 (a)** (sufficiency), modulo the named inputs `DualLargeSieve`, `McDiarmid`, `GMean` -/
theorem fixed_scale_a (hLS : E7.LS.DualLargeSieve) (hMc : E7.Level.McDiarmid) (hG : E7.CollisionCons.DyadicMass)
    (k : ℕ) (hk : 2 ≤ k) (c : ℝ) (hc : 0 < c) : FixedScaleA k c :=
  thm_fixed_scale_of_pieces k c (p2Core hLS hMc k hk c hc) (E7.Scale.p3Chebyshev hLS hG k hk c hc)

end E7.P2
