import E7.MaskB4

/-!
# E7 / masked primes (b), part 5: deterministic prime sums

* `psi_interval` (`PNT_AP`): `|Σ_{m∈(A,B]} Λ(m) − (B − A)| ≤ θX` for `X ≤ 2A ≤ 2B ≤ 4X`, eventually;
* `hp_log_small`: `log Y · Σ_{m ≤ Y} hp(m) ≤ θ Y` eventually (higher prime powers);
* `transfer`: `Σ_{n∈(X,2X]} R_p(n)² ≥ Σ R(n)² − 2N² log(2X) Σ_{m ≤ 2X} hp(m)`;
* `sum_J_sq` (`PNT_AP`): for `X ≤ A ≤ B ≤ 2X`, `B − A ≥ X/4`: `Σ_{n∈(A,B]} R_p(n)² ≥ 2N²(B − A − θX)`, eventually
  (Cauchy–Schwarz over the odd `n`, `R_p` vanishing at even `n`).
-/

open Finset Filter Real
open ArithmeticFunction

namespace E7.Mask

open E7.FL2

lemma psi_eq (x : ℕ) : psiAP 1 0 x = ∑ m ∈ Icc 1 x, vonMangoldt m := by
  unfold psiAP; congr 1; exact filter_true_of_mem (fun m _ => Nat.modEq_one)

theorem psi_interval (hPNT : PNT_AP) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ A B : ℕ, X ≤ 2 * A → A ≤ B → B ≤ 2 * X →
      |∑ m ∈ Ioc A B, vonMangoldt m - ((B : ℝ) - A)| ≤ θ * X := by
  have h := hPNT 1 one_pos 0 (Nat.coprime_zero_left 1 |>.mpr rfl)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h
  have hev := (Metric.tendsto_nhds.mp h) (θ / 4) (by positivity)
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp hev
  filter_upwards [eventually_ge_atTop (2 * Y₀ + 2)] with X hX A B hA hAB hB
  have hbound : ∀ y : ℕ, Y₀ ≤ y → 1 ≤ y → |psiAP 1 0 y - y| ≤ θ / 4 * y := by
    intro y hy hy1
    have := hY₀ y hy
    rw [Real.dist_eq] at this
    change |psiAP 1 0 y / y - 1| < θ / 4 at this
    have hy0 : (0 : ℝ) < y := by exact_mod_cast hy1
    rw [show psiAP 1 0 y / y - 1 = (psiAP 1 0 y - y) / y by field_simp, abs_div, abs_of_pos hy0,
      div_lt_iff₀ hy0] at this
    linarith
  have hA1 := hbound A (by omega) (by omega)
  have hB1 := hbound B (by omega) (by omega)
  have hI := psiAP_interval 1 0 A B hAB
  rw [filter_true_of_mem (fun m _ => Nat.modEq_one)] at hI
  rw [← hI]
  have hAr : (A : ℝ) ≤ 2 * X := by exact_mod_cast (show A ≤ 2 * X by omega)
  have hBr : (B : ℝ) ≤ 2 * X := by exact_mod_cast hB
  rw [abs_le] at hA1 hB1 ⊢
  constructor <;> nlinarith

/-- higher prime powers, with a logarithm to spare -/
theorem hp_log_small (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ Y : ℕ in atTop, Real.log Y * ∑ m ∈ Icc 1 Y, hp m ≤ θ * Y := by
  filter_upwards [poly_small (1 / 2) (by norm_num) (8 / θ) (by positivity), eventually_ge_atTop 3] with Y hpoly hY3
  have hYr : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hY0 : (0 : ℝ) < Y := by linarith
  have hlog0 : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have h1 := sum_hp_le Y
  have hs : (Nat.sqrt Y : ℝ) ≤ Real.sqrt Y := Real.nat_sqrt_le_real_sqrt
  have hsq1 : 1 ≤ Real.sqrt Y := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hlg : (Nat.log 2 Y : ℝ) ≤ 2 * Real.log Y := by
    have := Real.natLog_le_logb Y 2
    rw [Real.logb] at this
    have h2 : (1 : ℝ) / 2 < Real.log 2 := by have := Real.log_two_gt_d9; linarith
    have hlp : 0 < Real.log 2 := by linarith
    calc (Nat.log 2 Y : ℝ) ≤ Real.log (Y : ℕ) / Real.log ((2 : ℕ) : ℝ) := this
      _ ≤ 2 * Real.log Y := by push_cast; rw [div_le_iff₀ hlp]; nlinarith
  have hsq : Real.sqrt Y * Real.sqrt Y = Y := Real.mul_self_sqrt hY0.le
  have hpoly' : 8 / θ * (Real.log Y + 1) ^ 4 ≤ Real.sqrt Y := by rw [Real.sqrt_eq_rpow]; exact hpoly
  have hl1 : 1 ≤ Real.log Y + 1 := by linarith
  have hsum0 : 0 ≤ ∑ m ∈ Icc 1 Y, hp m := sum_nonneg (fun m _ => hp_nonneg m)
  calc Real.log Y * ∑ m ∈ Icc 1 Y, hp m
      ≤ Real.log Y * (Real.log Y * (((Nat.sqrt Y : ℕ) + 1 : ℕ) * ((Nat.log 2 Y : ℕ) + 1 : ℕ) : ℕ)) := by
        apply mul_le_mul_of_nonneg_left _ hlog0; push_cast; exact h1
    _ ≤ (Real.log Y + 1) * ((Real.log Y + 1) * ((2 * Real.sqrt Y) * (2 * (Real.log Y + 1)))) := by
        push_cast
        have ha : (Nat.sqrt Y : ℝ) + 1 ≤ 2 * Real.sqrt Y := by linarith
        have hb : (Nat.log 2 Y : ℝ) + 1 ≤ 2 * (Real.log Y + 1) := by linarith
        have hab : ((Nat.sqrt Y : ℝ) + 1) * ((Nat.log 2 Y : ℝ) + 1) ≤ (2 * Real.sqrt Y) * (2 * (Real.log Y + 1)) :=
          mul_le_mul ha hb (by positivity) (by positivity)
        have : Real.log Y * (((Nat.sqrt Y : ℝ) + 1) * ((Nat.log 2 Y : ℝ) + 1)) ≤
            (Real.log Y + 1) * ((2 * Real.sqrt Y) * (2 * (Real.log Y + 1))) :=
          mul_le_mul (by linarith) hab (by positivity) (by positivity)
        exact mul_le_mul (by linarith) this (by positivity) (by positivity)
    _ = 4 * Real.sqrt Y * (Real.log Y + 1) ^ 3 := by ring
    _ ≤ 4 * Real.sqrt Y * (Real.log Y + 1) ^ 4 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        calc (Real.log Y + 1) ^ 3 = (Real.log Y + 1) ^ 3 * 1 := by ring
          _ ≤ (Real.log Y + 1) ^ 3 * (Real.log Y + 1) := mul_le_mul_of_nonneg_left hl1 (by positivity)
          _ = (Real.log Y + 1) ^ 4 := by ring
    _ ≤ 4 * Real.sqrt Y * (θ / 8 * Real.sqrt Y) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have h8 := hpoly'
        rw [div_mul_eq_mul_div, div_le_iff₀ hθ] at h8
        linarith
    _ = θ / 2 * (Real.sqrt Y * Real.sqrt Y) := by ring
    _ ≤ θ * Y := by rw [hsq]; nlinarith

lemma vM_split (m : ℕ) : vonMangoldt m = (if m.Prime then vonMangoldt m else 0) + hp m := by
  unfold hp; split_ifs <;> ring

lemma vM_le_log (m Y : ℕ) (hm : m ≤ Y) : vonMangoldt m ≤ Real.log Y := by
  refine vonMangoldt_le_log.trans ?_
  rcases Nat.eq_zero_or_pos m with h | h
  · rw [h]; simp only [Nat.cast_zero, Real.log_zero]; exact Real.log_natCast_nonneg Y
  · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast hm)

/-- **prime powers do not matter** -/
theorem transfer (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) :
    ∑ n ∈ Ioc X (2 * X), RR k (LX k X) n ^ 2 - 2 * ((LX k X : ℝ) ^ k) ^ 2 * Real.log (2 * X : ℕ) *
      ∑ m ∈ Icc 1 (2 * X), hp m ≤ ∑ n ∈ Ioc X (2 * X), RRp k X n ^ 2 := by
  set N := (LX k X : ℝ) ^ k
  set lg := Real.log ((2 * X : ℕ) : ℝ)
  have hlg : 0 ≤ lg := Real.log_natCast_nonneg _
  have hcard : ((univ : Finset (Fin k → Fin (LX k X))).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  set H : ℕ → ℝ := fun n => ∑ a : Fin k → Fin (LX k X), hp (n - shX k X a)
  have hsplit : ∀ n, RR k (LX k X) n = RRp k X n + H n := by
    intro n; unfold RR RRp; simp only [H]; rw [← sum_add_distrib]
    apply sum_congr rfl; intro a _; exact vM_split _
  have hRRp0 : ∀ n, 0 ≤ RRp k X n := fun n => sum_nonneg (fun a _ => by split_ifs; exact vonMangoldt_nonneg; exact le_rfl)
  have hH0 : ∀ n, 0 ≤ H n := fun n => sum_nonneg (fun a _ => hp_nonneg _)
  have hRRle : ∀ n ∈ Ioc X (2 * X), RR k (LX k X) n ≤ N * lg := by
    intro n hn
    rw [mem_Ioc] at hn
    unfold RR
    calc ∑ a : Fin k → Fin (LX k X), vonMangoldt (n - Erdos10.E1.fixedShift k (LX k X) a)
        ≤ ∑ _a : Fin k → Fin (LX k X), lg := sum_le_sum (fun a _ => vM_le_log _ _ (by omega))
      _ = N * lg := by rw [sum_const, nsmul_eq_mul, hcard]
  have hHsum : ∑ n ∈ Ioc X (2 * X), H n ≤ N * ∑ m ∈ Icc 1 (2 * X), hp m := by
    simp only [H]; rw [sum_comm]
    calc ∑ a : Fin k → Fin (LX k X), ∑ n ∈ Ioc X (2 * X), hp (n - shX k X a)
        ≤ ∑ _a : Fin k → Fin (LX k X), ∑ m ∈ Icc 1 (2 * X), hp m := by
          apply sum_le_sum; intro a _
          have hs := shX_le k X hk hX a
          rw [← sum_image (s := Ioc X (2 * X)) (g := fun n => n - shX k X a) (f := hp)
            (fun n1 h1 n2 h2 h => by rw [mem_coe, mem_Ioc] at h1 h2; simp only at h; omega)]
          apply sum_le_sum_of_subset_of_nonneg
          · intro m hm; rw [mem_image] at hm; obtain ⟨n, hn, rfl⟩ := hm; rw [mem_Ioc] at hn; rw [mem_Icc]; omega
          · intro m _ _; exact hp_nonneg m
      _ = N * ∑ m ∈ Icc 1 (2 * X), hp m := by rw [sum_const, nsmul_eq_mul, hcard]
  have hterm : ∀ n ∈ Ioc X (2 * X), RR k (LX k X) n ^ 2 - RRp k X n ^ 2 ≤ 2 * (N * lg) * H n := by
    intro n hn
    have h1 := hRRle n hn
    rw [hsplit n] at h1 ⊢
    have := hRRp0 n; have := hH0 n
    nlinarith
  have hsum : ∑ n ∈ Ioc X (2 * X), RR k (LX k X) n ^ 2 - ∑ n ∈ Ioc X (2 * X), RRp k X n ^ 2 ≤
      2 * (N * lg) * (N * ∑ m ∈ Icc 1 (2 * X), hp m) := by
    rw [← sum_sub_distrib]
    calc ∑ n ∈ Ioc X (2 * X), (RR k (LX k X) n ^ 2 - RRp k X n ^ 2) ≤ ∑ n ∈ Ioc X (2 * X), 2 * (N * lg) * H n :=
          sum_le_sum hterm
      _ = 2 * (N * lg) * ∑ n ∈ Ioc X (2 * X), H n := by rw [mul_sum]
      _ ≤ 2 * (N * lg) * (N * ∑ m ∈ Icc 1 (2 * X), hp m) :=
          mul_le_mul_of_nonneg_left hHsum (by positivity)
  have e : 2 * (N * lg) * (N * ∑ m ∈ Icc 1 (2 * X), hp m) = 2 * N ^ 2 * lg * ∑ m ∈ Icc 1 (2 * X), hp m := by ring
  linarith

/-- shifting a sum over an interval -/
lemma sum_Ioc_shift (A B s : ℕ) (hs : s ≤ A) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc A B, f (n - s) = ∑ m ∈ Ioc (A - s) (B - s), f m := by
  apply sum_nbij' (fun n => n - s) (fun m => m + s)
  · intro n hn; rw [mem_Ioc] at hn ⊢; omega
  · intro m hm; rw [mem_Ioc] at hm ⊢; omega
  · intro n hn; rw [mem_Ioc] at hn; omega
  · intro m _; omega
  · intro n _; rfl

/-- **the square sum over a long sub-interval** -/
theorem sum_J_sq (hPNT : PNT_AP) (k : ℕ) (hk : 1 ≤ k) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ X : ℕ in atTop, ∀ A B : ℕ, X ≤ A → A ≤ B → B ≤ 2 * X → (X : ℝ) / 4 ≤ (B : ℝ) - A →
      2 * ((LX k X : ℝ) ^ k) ^ 2 * (((B : ℝ) - A) - θ * X) ≤ ∑ n ∈ Ioc A B, RRp k X n ^ 2 := by
  have h2X : Tendsto (fun X : ℕ => 2 * X) atTop atTop :=
    tendsto_atTop_mono (fun X => Nat.le_mul_of_pos_left X two_pos) tendsto_id
  filter_upwards [psi_interval hPNT (θ / 8) (by positivity), h2X.eventually (hp_log_small (θ / 16) (by positivity)),
    eventually_ge_atTop (4 * k), eventually_ge_atTop (Nat.ceil (64 / θ) + 16)] with X hpsi hhp hX4 hXb A B hA hAB hB hD
  set N := (LX k X : ℝ) ^ k
  set D := (B : ℝ) - A
  have hXr : (Nat.ceil (64 / θ) + 16 : ℝ) ≤ X := by exact_mod_cast hXb
  have hX64 : 64 / θ ≤ X := le_trans (Nat.le_ceil _) (by linarith)
  have hX16 : (16 : ℝ) ≤ X := by linarith [(Nat.cast_nonneg (Nat.ceil (64 / θ)) : (0 : ℝ) ≤ _)]
  have hX0 : (0 : ℝ) < X := by linarith
  have hcard : ((univ : Finset (Fin k → Fin (LX k X))).card : ℝ) = N := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; push_cast; rfl
  -- `Σ hp ≤ θX/32`
  set Hs := ∑ m ∈ Icc 1 (2 * X), hp m
  have hHs : Hs ≤ θ / 8 * X := by
    have e : ((2 * X : ℕ) : ℝ) = 2 * X := by push_cast; ring
    have hl : 1 ≤ Real.log ((2 * X : ℕ) : ℝ) := by
      rw [e, Real.le_log_iff_exp_le (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have h0 : 0 ≤ Hs := sum_nonneg (fun m _ => hp_nonneg m)
    have h1 := hhp
    rw [e] at h1 hl
    have h2 := mul_le_mul_of_nonneg_right hl h0
    linarith
  -- the sum of `R_p` over `(A, B]`
  have hS : N * (D - θ / 4 * X) ≤ ∑ n ∈ Ioc A B, RRp k X n := by
    unfold RRp; rw [sum_comm]
    have hper : ∀ a : Fin k → Fin (LX k X), D - θ / 4 * X ≤
        ∑ n ∈ Ioc A B, (if (n - shX k X a).Prime then vonMangoldt (n - shX k X a) else 0) := by
      intro a
      have hs := shX_le k X hk hX4 a
      rw [sum_Ioc_shift A B (shX k X a) (by omega) (fun m => if m.Prime then vonMangoldt m else 0)]
      have hp1 := hpsi (A - shX k X a) (B - shX k X a) (by omega) (by omega) (by omega)
      have hsplit : ∑ m ∈ Ioc (A - shX k X a) (B - shX k X a), vonMangoldt m =
          ∑ m ∈ Ioc (A - shX k X a) (B - shX k X a), (if m.Prime then vonMangoldt m else 0) +
            ∑ m ∈ Ioc (A - shX k X a) (B - shX k X a), hp m := by
        rw [← sum_add_distrib]; exact sum_congr rfl (fun m _ => vM_split m)
      have hhp' : ∑ m ∈ Ioc (A - shX k X a) (B - shX k X a), hp m ≤ Hs := by
        apply sum_le_sum_of_subset_of_nonneg
        · intro m hm; rw [mem_Ioc] at hm; rw [mem_Icc]; omega
        · intro m _ _; exact hp_nonneg m
      have hDs : ((B - shX k X a : ℕ) : ℝ) - ((A - shX k X a : ℕ) : ℝ) = D := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp only [D]; ring
      rw [hDs, abs_le] at hp1
      linarith
    calc N * (D - θ / 4 * X) = ∑ _a : Fin k → Fin (LX k X), (D - θ / 4 * X) := by rw [sum_const, nsmul_eq_mul, hcard]
      _ ≤ _ := sum_le_sum (fun a _ => hper a)
  -- `R_p` vanishes at even `n`
  have heven : ∀ n ∈ Ioc A B, ¬ Odd n → RRp k X n = 0 := by
    intro n hn hodd
    rw [mem_Ioc] at hn
    unfold RRp; apply sum_eq_zero; intro a _
    have hs := shX_le k X hk hX4 a
    rw [if_neg]
    intro hpr
    have he : Even (n - shX k X a) := by
      have h1 : Even n := Nat.not_odd_iff_even.mp hodd
      have h2 : Even (shX k X a) := fixedShift_even k _ a
      exact (Nat.even_sub (by omega)).mpr (by tauto)
    have h2 : 2 < n - shX k X a := by omega
    exact (hpr.even_iff.mp he ▸ h2).false
  -- Cauchy–Schwarz over the odd `n`
  set T := (Ioc A B).filter Odd
  have hT : ((T.card : ℝ)) ≤ D / 2 + 2 := by
    have h := class_count 2 (A + 1) (B + 1) 1 (by norm_num) (by omega)
    rw [abs_le] at h
    have e : (Ioc A B).filter Odd = (Ico (A + 1) (B + 1)).filter (fun n => n % 2 = 1 % 2) := by
      ext n; simp only [mem_filter, mem_Ioc, mem_Ico, Nat.odd_iff]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    have e2 : ((B + 1 : ℕ) : ℝ) - ((A + 1 : ℕ) : ℝ) = D := by push_cast; simp only [D]; ring
    simp only [T]; rw [e]; rw [e2] at h; push_cast at h; linarith [h.2]
  have hST : ∑ n ∈ Ioc A B, RRp k X n = ∑ n ∈ T, RRp k X n := by
    rw [← sum_filter_add_sum_filter_not (Ioc A B) Odd]
    rw [sum_eq_zero (s := (Ioc A B).filter (fun n => ¬ Odd n)) (fun n hn => heven n (mem_filter.mp hn).1 (mem_filter.mp hn).2)]
    ring
  have hCS := sq_sum_le_card_mul_sum_sq (s := T) (f := fun n => RRp k X n)
  have hT2 : ∑ n ∈ T, RRp k X n ^ 2 ≤ ∑ n ∈ Ioc A B, RRp k X n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- combine
  set Q := ∑ n ∈ T, RRp k X n ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg (fun _ _ => sq_nonneg _)
  have hN0 : 0 ≤ N := by positivity
  set b := θ / 4 * X with hbdef
  have hb4 : 4 ≤ b := by
    have := hX64; rw [div_le_iff₀ hθ] at this; simp only [b]; linarith
  have hDX : (X : ℝ) / 4 ≤ D := hD
  by_cases hDb : D - b < 0
  · have h1 : D - θ * X < 0 := by simp only [b] at hDb; linarith
    have h2 : 2 * N ^ 2 * (D - θ * X) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h1.le
    linarith
  · push_neg at hDb
    have hS0 : 0 ≤ N * (D - b) := mul_nonneg hN0 hDb
    have hsq : (N * (D - b)) ^ 2 ≤ (∑ n ∈ T, RRp k X n) ^ 2 := by rw [← hST]; exact pow_le_pow_left₀ hS0 hS 2
    have h1 : N ^ 2 * (D - b) ^ 2 ≤ ((D + 4) / 2) * Q := by
      calc N ^ 2 * (D - b) ^ 2 = (N * (D - b)) ^ 2 := by ring
        _ ≤ (∑ n ∈ T, RRp k X n) ^ 2 := hsq
        _ ≤ T.card * Q := hCS
        _ ≤ ((D + 4) / 2) * Q := mul_le_mul_of_nonneg_right (by linarith [hT]) hQ0
    have hD0 : 0 ≤ D := by linarith
    have h2 : (D - 4 * b) * (D + 4) ≤ (D - b) ^ 2 := by
      nlinarith [mul_nonneg (show 0 ≤ 2 * b - 4 by linarith) hD0]
    have h3 : N ^ 2 * ((D - 4 * b) * (D + 4)) ≤ ((D + 4) / 2) * Q :=
      le_trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg N)) h1
    have hD4 : 0 < D + 4 := by linarith
    have h4 : N ^ 2 * (D - 4 * b) ≤ Q / 2 := by
      rw [show ((D + 4) / 2) * Q = (D + 4) * (Q / 2) by ring,
        show N ^ 2 * ((D - 4 * b) * (D + 4)) = (D + 4) * (N ^ 2 * (D - 4 * b)) by ring] at h3
      exact le_of_mul_le_mul_left h3 hD4
    have e : D - 4 * b = D - θ * X := by simp only [b]; ring
    rw [e] at h4
    linarith

end E7.Mask
