import E7.MaskB6

/-!
# E7 / masked primes (b), part 7: `Σ R_b ≤ (1 + θ) N X`

`ae_sumRb` (`McDiarmidProd`, `PNT_AP`): almost surely, for every `θ > 0` and all large `X`,
`Σ_{n∈(X,2X]} R_b(n) ≤ (1 + θ) N X`: each shift contributes `Σ_{m∈(A,B]} b(m) Λ(m)` with `B − A = X`, which is
the prime sum `≤ X + o(X)` (prime number theorem) plus the masking error `≤ 2 (2X)^{5/32+ε} √(2X+1)` (inputs clause).
-/

open MeasureTheory Finset Filter Real
open ArithmeticFunction

namespace E7.Mask

open E7.FL2

lemma Pr_diff (A B : ℕ) (hAB : A ≤ B) (f : ℕ → ℝ) :
    ∑ m ∈ Ioc A B, (if m.Prime then f m else 0) = ∑ p ∈ Pr B, f p - ∑ p ∈ Pr A, f p := by
  have h : Pr B = Pr A ∪ (Ioc A B).filter Nat.Prime := by
    ext m; simp only [Pr, mem_filter, mem_union, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; by_cases hm : m ≤ A
      · left; exact ⟨⟨h1, hm⟩, h3⟩
      · right; exact ⟨⟨by omega, h2⟩, h3⟩
    · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · exact ⟨⟨h1, by omega⟩, h3⟩
      · exact ⟨⟨by omega, h2⟩, h3⟩
  rw [h, sum_union (by
    rw [disjoint_left]; intro m h1 h2
    simp only [Pr, mem_filter, mem_Icc, mem_Ioc] at h1 h2; omega), sum_filter]
  ring

lemma PrAP_one (y : ℕ) : PrAP 1 0 y = Pr y := by
  unfold PrAP; exact filter_true_of_mem (fun p _ => by simp [Nat.mod_one])

/-- **the sum of `R_b`** -/
theorem ae_sumRb (hMc : McDiarmidProd) (hPNT : PNT_AP) (w : ℝ) (hw0 : 0 < w) (hw1 : w ≤ 1) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᵐ ω ∂(Pm w), ∀ θ : ℝ, 0 < θ → ∀ᶠ X : ℕ in atTop,
      ∑ n ∈ Ioc X (2 * X), Rb w ω k X n ≤ (1 + θ) * ((LX k X : ℝ) ^ k * X) := by
  filter_upwards [masked_inputs hMc w hw0 hw1] with ω hω
  intro θ hθ
  have h2X : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X two_pos) tendsto_id
  have ht : Tendsto (fun X : ℕ => (X : ℝ) ^ (7 / 32 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  filter_upwards [h2X.eventually (hω (1 / 8) (by norm_num)), psi_interval hPNT (θ / 2) (by positivity),
    ht.eventually (eventually_ge_atTop (32 / θ)), eventually_ge_atTop (4 * k), eventually_ge_atTop 1]
    with X hin hpsi hrt hX4 hX1
  obtain ⟨-, hB⟩ := hin
  set N := (LX k X : ℝ) ^ k
  have hX0 : (0 : ℝ) < X := by exact_mod_cast hX1
  have hcard : ((univ : Finset (Fin k → Fin (LX k X))).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  -- the masking error
  set err := (((2 * X : ℕ) : ℝ)) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt (((2 * X : ℕ) : ℝ) / 1 + 1)
  have herr : 2 * err ≤ θ / 2 * X := by
    have e1 : ((2 * X : ℕ) : ℝ) = 2 * X := by push_cast; ring
    simp only [err, e1, div_one]
    have hsq : Real.sqrt (2 * X + 1) ≤ 2 * Real.sqrt X := by
      rw [show (2 : ℝ) * Real.sqrt X = Real.sqrt (4 * X) by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
      exact Real.sqrt_le_sqrt (by have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
                                  linarith)
    have hp1 : (2 * (X : ℝ)) ^ ((5 : ℝ) / 32 + 1 / 8) ≤ 2 * (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) := by
      rw [Real.mul_rpow (by norm_num) hX0.le]
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hX0.le _)
      calc (2 : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    have hsplit : (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X * (X : ℝ) ^ (7 / 32 : ℝ) = X := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; norm_num
    have hpos1 : 0 ≤ (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) := Real.rpow_nonneg hX0.le _
    have hpos2 : 0 ≤ Real.sqrt (X : ℝ) := Real.sqrt_nonneg _
    have hmain : 8 * ((X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X) ≤ θ / 2 * X := by
      have h32 : 32 / θ ≤ (X : ℝ) ^ (7 / 32 : ℝ) := hrt
      rw [div_le_iff₀ hθ] at h32
      have hY := mul_le_mul_of_nonneg_left h32 (mul_nonneg hpos1 hpos2)
      have e : (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X * ((X : ℝ) ^ (7 / 32 : ℝ) * θ) = X * θ := by
        calc (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X * ((X : ℝ) ^ (7 / 32 : ℝ) * θ)
            = ((X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X * (X : ℝ) ^ (7 / 32 : ℝ)) * θ := by ring
          _ = X * θ := by rw [hsplit]
      rw [e] at hY
      nlinarith
    calc 2 * ((2 * (X : ℝ)) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt (2 * X + 1))
        ≤ 2 * ((2 * (X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8)) * (2 * Real.sqrt X)) := by gcongr
      _ = 8 * ((X : ℝ) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt X) := by ring
      _ ≤ θ / 2 * X := hmain
  -- per shift
  have hper : ∀ a : Fin k → Fin (LX k X),
      ∑ n ∈ Ioc X (2 * X), bw w ω (n - shX k X a) * vonMangoldt (n - shX k X a) ≤ (1 + θ) * X := by
    intro a
    have hs := shX_le k X hk hX4 a
    set s := shX k X a
    rw [sum_Ioc_shift X (2 * X) s (by omega) (fun m => bw w ω m * vonMangoldt m)]
    have hbw : ∀ m, bw w ω m * vonMangoldt m =
        (if m.Prime then (bw w ω m - 1) * Real.log m else 0) + (if m.Prime then vonMangoldt m else 0) := by
      intro m
      by_cases hm : m.Prime
      · rw [if_pos hm, if_pos hm, vonMangoldt_apply_prime hm]; ring
      · rw [if_neg hm, if_neg hm]
        have : m ∉ Psurv ω := fun h => hm h.1
        rw [(bw_bounds w hw0.le ω m).1 this]; ring
    simp only [hbw]
    rw [sum_add_distrib, Pr_diff (X - s) (2 * X - s) (by omega) (fun m => (bw w ω m - 1) * Real.log m)]
    have hB1 := hB 1 (by rw [mem_Icc]; omega) 0 (2 * X - s) (by omega)
    have hB2 := hB 1 (by rw [mem_Icc]; omega) 0 (X - s) (by omega)
    rw [PrAP_one] at hB1 hB2
    have hps := hpsi (X - s) (2 * X - s) (by omega) (by omega) (by omega)
    have hlen : ((2 * X - s : ℕ) : ℝ) - ((X - s : ℕ) : ℝ) = X := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
    rw [hlen, abs_le] at hps
    have hΛp : ∑ m ∈ Ioc (X - s) (2 * X - s), (if m.Prime then vonMangoldt m else 0) ≤
        ∑ m ∈ Ioc (X - s) (2 * X - s), vonMangoldt m :=
      sum_le_sum (fun m _ => by split_ifs; exact le_rfl; exact vonMangoldt_nonneg)
    rw [abs_le] at hB1 hB2
    have : err = (((2 * X : ℕ) : ℝ)) ^ ((5 : ℝ) / 32 + 1 / 8) * Real.sqrt (((2 * X : ℕ) : ℝ) / 1 + 1) := rfl
    linarith [hB1.2, hB2.1]
  -- sum over shifts
  have hRb : ∀ n ∈ Ioc X (2 * X), Rb w ω k X n =
      ∑ a : Fin k → Fin (LX k X), bw w ω (n - shX k X a) * vonMangoldt (n - shX k X a) := by
    intro n hn
    rw [mem_Ioc] at hn
    unfold Rb
    rw [sum_piFinset_bridge k (Nat.log 2 (X / (4 * k)))
      (fun s => if s < n then bw w ω (n - s) * vonMangoldt (n - s) else 0)]
    apply sum_congr rfl; intro a _
    have hs := shX_le k X hk hX4 a
    have hlt : Erdos10.E1.fixedShift k (Nat.log 2 (X / (4 * k))) a < n := by
      change shX k X a < n; omega
    simp only [if_pos hlt]; rfl
  rw [sum_congr rfl hRb, sum_comm]
  calc ∑ a : Fin k → Fin (LX k X), ∑ n ∈ Ioc X (2 * X), bw w ω (n - shX k X a) * vonMangoldt (n - shX k X a)
      ≤ ∑ _a : Fin k → Fin (LX k X), (1 + θ) * X := sum_le_sum (fun a _ => hper a)
    _ = (1 + θ) * (N * X) := by rw [sum_const, nsmul_eq_mul, hcard]; ring

end E7.Mask
