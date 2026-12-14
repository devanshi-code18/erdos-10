import E3.RU1Final
import E3.RU1WSmall
import E3.RU1Large

/-!
# Theorem R, U1: `U1MassR` from the progression sieve bound `SieveNBound`

`u1Mass_of : SieveNBound → U1MassR` (`SieveNBound` is `sieveN_of_gen` from IK Lemma 6.3). With `a = 1/(4ε₁) − 1 ≥ 2`, every `p ∈ U1` has
`p > Y^{4(a+1)}` and `F(p) ≥ p^{1/4}`; the canonical decomposition (`theta_sum_eq`) and `Sp_le` split
the sum into the small-`T` part `≤ C₁ e^{416} (1/a) 8 c_B e^{−a} ≤ C ε₁ e^{−1/(4ε₁)}` (`W_small_le`)
and the large-`T` part `≤ 48 log Y S(Y) e^{6 S(Y)} Y^{−a/4} → 0` (`W_large_le`).
-/

namespace E3.R.U1

open Finset Real

theorem smert_le (Bm Cm : ℝ)
    (hM : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x)
    (Y : ℕ) (hY : 3 ≤ Y) : Smert Y ≤ Real.log (Real.log Y) + (|Bm| + |Cm|) := by
  have hY' : (3 : ℝ) ≤ Y := by exact_mod_cast hY
  have h := (abs_le.1 (hM Y (by linarith))).2
  have hl1 : 1 ≤ Real.log Y := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have h2 : Cm / Real.log Y ≤ |Cm| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self Cm, abs_nonneg Cm]
  linarith [le_abs_self Bm]

theorem smert_nonneg (x : ℝ) : 0 ≤ Smert x :=
  Finset.sum_nonneg fun p _ => by positivity

/-- The large-`T` part is eventually below any target. -/
theorem large_eventually (B : ℝ) (hB : 0 ≤ B) (target : ℝ) (ht : 0 < target) :
    ∃ Y₀ : ℕ, 3 ≤ Y₀ ∧ ∀ Y : ℕ, Y₀ ≤ Y → ∀ S : ℝ, 0 ≤ S → S ≤ Real.log (Real.log Y) + B →
      ∀ a : ℝ, 2 ≤ a →
        48 * Real.log Y * S * Real.exp (6 * S) * ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ)) ≤ target := by
  set KL := 48 * (1 + B) * Real.exp (6 * B) * 32 ^ 8 with hKL
  have hKL0 : 0 < KL := by positivity
  refine ⟨⌈(KL / target) ^ 4⌉₊ + 3, by omega, fun Y hY S hS0 hS a ha => ?_⟩
  have hY3 : 3 ≤ Y := by omega
  have hY' : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hY0 : (0 : ℝ) < Y := by linarith
  have hYbig : (KL / target) ^ 4 ≤ Y := by
    have := Nat.le_ceil ((KL / target) ^ 4)
    have h2 : ((⌈(KL / target) ^ 4⌉₊ : ℕ) : ℝ) ≤ Y := by exact_mod_cast (show ⌈(KL / target) ^ 4⌉₊ ≤ Y by omega)
    linarith
  set L := Real.log Y with hL
  have hl1 : 1 ≤ L := by
    rw [hL, ← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hll : Real.log L ≤ L := by
    have := Real.log_le_sub_one_of_pos (show 0 < L by linarith); linarith
  have hll0 : 0 ≤ Real.log L := Real.log_nonneg hl1
  -- S ≤ (1 + B) L and e^{6S} ≤ e^{6B} L^6
  have hS1 : S ≤ (1 + B) * L := by nlinarith
  have hS2 : Real.exp (6 * S) ≤ Real.exp (6 * B) * L ^ 6 := by
    have : 6 * S ≤ 6 * B + 6 * Real.log L := by linarith
    calc Real.exp (6 * S) ≤ Real.exp (6 * B + 6 * Real.log L) := Real.exp_le_exp.2 this
      _ = Real.exp (6 * B) * L ^ 6 := by
          rw [Real.exp_add, show 6 * Real.log L = (6 : ℕ) * Real.log L by norm_num, Real.exp_nat_mul,
            Real.exp_log (by linarith)]
  -- Y^{-a/4} ≤ Y^{-1/2}
  have hYa : ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ)) ≤ (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_mul hY0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  -- L ≤ 32 Y^{1/32}
  have hLle : L ≤ 32 * (Y : ℝ) ^ (1 / 32 : ℝ) := by
    have := Real.log_le_rpow_div hY0.le (show (0 : ℝ) < 1 / 32 by norm_num)
    rw [hL]; linarith [show (Y : ℝ) ^ (1 / 32 : ℝ) / (1 / 32) = 32 * (Y : ℝ) ^ (1 / 32 : ℝ) by ring]
  have hL8 : L ^ 8 ≤ 32 ^ 8 * (Y : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : L ^ 8 ≤ (32 * (Y : ℝ) ^ (1 / 32 : ℝ)) ^ 8 := pow_le_pow_left₀ (by linarith) hLle 8
    have h2 : (32 * (Y : ℝ) ^ (1 / 32 : ℝ)) ^ 8 = 32 ^ 8 * (Y : ℝ) ^ (1 / 4 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((Y : ℝ) ^ (1 / 32 : ℝ)), ← Real.rpow_mul hY0.le]; norm_num
    linarith
  have hYq : (Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) = (Y : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [← Real.rpow_add hY0]; norm_num
  have hYt : KL * (Y : ℝ) ^ (-(1 / 4 : ℝ)) ≤ target := by
    have h1 : KL / target ≤ (Y : ℝ) ^ (1 / 4 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hYbig (show (0 : ℝ) ≤ 1 / 4 by norm_num)
      rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num,
        Real.rpow_one] at this
    have h2 : (Y : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / (Y : ℝ) ^ (1 / 4 : ℝ) := by
      rw [Real.rpow_neg hY0.le, inv_eq_one_div]
    rw [h2, mul_one_div, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ ht] at h1
    linarith
  have hpos : 0 ≤ ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ)) := by positivity
  calc 48 * L * S * Real.exp (6 * S) * ((Y : ℝ) ^ a) ^ (-(1 / 4 : ℝ))
      ≤ 48 * L * ((1 + B) * L) * (Real.exp (6 * B) * L ^ 6) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul _ hYa hpos (by positivity)
        apply mul_le_mul (mul_le_mul_of_nonneg_left hS1 (by positivity)) hS2 (by positivity)
          (by positivity)
    _ = 48 * (1 + B) * Real.exp (6 * B) * L ^ 8 * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ 48 * (1 + B) * Real.exp (6 * B) * (32 ^ 8 * (Y : ℝ) ^ (1 / 4 : ℝ)) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hL8 (by positivity)
    _ = KL * ((Y : ℝ) ^ (1 / 4 : ℝ) * (Y : ℝ) ^ (-(1 / 2 : ℝ))) := by rw [hKL]; ring
    _ = KL * (Y : ℝ) ^ (-(1 / 4 : ℝ)) := by rw [hYq]
    _ ≤ target := hYt

/-- **`U1MassR`** (E3's statement, verbatim) from the progression sieve bound `SieveNBound`. -/
theorem u1Mass_of (hS : SieveNBound) : U1MassR := by
  obtain ⟨C1, hC1, hsmall⟩ := S_small hS
  obtain ⟨Bm, Cm, hM⟩ := E3.mertens2
  have hM' : ∀ x : ℝ, 2 ≤ x → |Smert x - Real.log (Real.log x) - Bm| ≤ Cm / Real.log x := hM
  set cB := Real.log 4 + (2 * |Cm| + 1) / Real.log 2 with hcB
  have hcB0 : 0 < cB := by
    have : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  refine ⟨64 * Real.exp 1 * C1 * Real.exp 416 * cB + 1, by positivity, ?_⟩
  intro ε₁ hε hε12 Q hQ c _ _
  set a := 1 / (4 * ε₁) - 1 with ha
  have h4ε : 3 ≤ 1 / (4 * ε₁) := by rw [le_div_iff₀ (by positivity)]; linarith
  have ha2 : 2 ≤ a := by linarith
  have ha4 : 4 * (a + 1) = 1 / ε₁ := by rw [ha]; field_simp; ring
  set target := ε₁ * Real.exp (-(1 / (4 * ε₁))) with htarget
  have ht0 : 0 < target := by positivity
  obtain ⟨Y₀, hY₀3, hY₀⟩ := large_eventually (|Bm| + |Cm|) (by positivity) target ht0
  refine ⟨Real.exp (4 * ((Y₀ : ℝ) + 1)), fun E hE => ?_⟩
  set Y := Ypar E with hYdef
  have hE0 : (0 : ℝ) < E := lt_of_lt_of_le (Real.exp_pos _) hE
  have hYY₀ : Y₀ ≤ Y := by
    have h1 : 4 * ((Y₀ : ℝ) + 1) ≤ Real.log E := by
      rw [← Real.log_exp (4 * ((Y₀ : ℝ) + 1))]; exact Real.log_le_log (Real.exp_pos _) hE
    have h2 : ((Y₀ + 1 : ℕ) : ℝ) ≤ Real.log E / 4 := by push_cast; linarith
    have := Nat.le_floor h2
    rw [hYdef, Ypar]; omega
  have hY3 : 3 ≤ Y := le_trans hY₀3 hYY₀
  have hY' : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hY0 : (0 : ℝ) < Y := by linarith
  set U := U1set E ε₁ c with hUdef
  have hU : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ (Y : ℝ) ^ (4 * (a + 1)) < p ∧
      (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := u1_facts hε hε12 hp
    exact ⟨h1, h2, by rw [ha4]; exact h3, h4⟩
  have hU12 : ∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ (Y : ℝ) ^ 12 < p ∧ (p : ℝ) ^ (1 / 4 : ℝ) ≤ Fp (Mlcm Y) p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hU p hp
    refine ⟨h1, h2, ?_, h4⟩
    have h5 : (Y : ℝ) ^ (12 : ℝ) ≤ (Y : ℝ) ^ (4 * (a + 1)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have e := Real.rpow_natCast (Y : ℝ) 12
    rw [Nat.cast_ofNat] at e
    rw [e] at h5
    linarith
  rw [theta_sum_eq Q Y (by omega) U hU12]
  have hQ1 : 1 ≤ Q := by omega
  have hsplit := fun l (hl : l ∈ LsY Y) g (hg : g ∈ Dl Y l) T (hT : T ∈ (PR Y l).powerset) =>
    mul_le_mul_of_nonneg_left
      (Sp_le C1 hC1 hsmall Q Y hY3 a ha2 U hU hl hg (Finset.mem_powerset.1 hT)) (wt_nonneg hQ1 l g T)
  have hWs := W_small_le Bm Cm hM' hQ C1 hC1 Y hY3 a ha2
  have hWl := W_large_le Bm Cm hM' hQ Y hY3 a ha2
  have hlarge := hY₀ Y hYY₀ (Smert Y) (smert_nonneg _) (smert_le Bm Cm hM' Y hY3) a ha2
  -- small part ≤ 64 e C₁ e^{416} c_B · ε₁ e^{−1/(4ε₁)}
  have hsm : C1 * Real.exp 416 * (1 / a) * (8 * cB * Real.exp (-a)) ≤
      64 * Real.exp 1 * C1 * Real.exp 416 * cB * (ε₁ * Real.exp (-(1 / (4 * ε₁)))) := by
    have h1a : 1 / a ≤ 8 * ε₁ := by
      rw [div_le_iff₀ (by linarith)]
      have : 8 * ε₁ * a = 2 - 8 * ε₁ := by rw [ha]; field_simp; ring
      linarith
    have hea : Real.exp (-a) = Real.exp 1 * Real.exp (-(1 / (4 * ε₁))) := by
      rw [← Real.exp_add]; congr 1; rw [ha]; ring
    rw [hea]
    have hpos : 0 ≤ C1 * Real.exp 416 * (8 * cB * (Real.exp 1 * Real.exp (-(1 / (4 * ε₁))))) := by positivity
    calc C1 * Real.exp 416 * (1 / a) * (8 * cB * (Real.exp 1 * Real.exp (-(1 / (4 * ε₁)))))
        = (1 / a) * (C1 * Real.exp 416 * (8 * cB * (Real.exp 1 * Real.exp (-(1 / (4 * ε₁)))))) := by ring
      _ ≤ (8 * ε₁) * (C1 * Real.exp 416 * (8 * cB * (Real.exp 1 * Real.exp (-(1 / (4 * ε₁)))))) :=
          mul_le_mul_of_nonneg_right h1a hpos
      _ = _ := by ring
  calc ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T * Sp Y U l g T
      ≤ ∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
          ((if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
            C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
              sieveProd l g else 0)
          + (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
            24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)) :=
        Finset.sum_le_sum fun l hl => Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun T hT =>
          hsplit l hl g hg T hT
    _ = (∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
          (if (Y : ℝ) ^ a < g ∧ (∏ t ∈ T, (t : ℝ)) ≤ g then
            C1 * (Real.log Y / Real.log g) / (g.totient * ((l : ℝ) - 1) * ∏ t ∈ T, ((t : ℝ) - 1)) *
              sieveProd l g else 0))
        + (∑ l ∈ LsY Y, ∑ g ∈ Dl Y l, ∑ T ∈ (PR Y l).powerset, wt Q l g T *
          (if (Y : ℝ) ^ a < g ∧ (g : ℝ) < ∏ t ∈ T, (t : ℝ) then
            24 * Real.log Y / ((g : ℝ) * l * ∏ t ∈ T, (t : ℝ)) else 0)) := by
        simp only [mul_add, Finset.sum_add_distrib]
    _ ≤ 64 * Real.exp 1 * C1 * Real.exp 416 * cB * (ε₁ * Real.exp (-(1 / (4 * ε₁)))) + target := by
        have := hWs.trans hsm
        linarith [hWl.trans hlarge]
    _ = (64 * Real.exp 1 * C1 * Real.exp 416 * cB + 1) * ε₁ * Real.exp (-(1 / (4 * ε₁))) := by
        rw [htarget]; ring

/-- The superseded route through `SieveUpperHR`. `SieveUpperHR` is **not** a faithful statement of
Halberstam–Richert Theorem 2.2 (its dimension condition is only on intervals ending at `z`); it is not used
by `theoremR_lit'`. -/
theorem u1Mass_of_HR (hS : SieveUpperHR) : U1MassR := u1Mass_of (sieveNBound_of_HR hS)

end E3.R.U1
