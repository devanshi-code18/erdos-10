import DyadicGRH.TwistPrincipalAux
import DyadicGRH.TwistGauss
import DyadicGRH.TwistRamanujan

/-!
# Assembly: `SignedAdditiveGRH` from the per-character twist bounds

`signedAdditiveGRH_of_twists : NonprincipalTwistBound → PrincipalTwistBound → SignedAdditiveGRH`
(via `signedAdditiveGRH_of_twists_ram`, whose extra hypothesis `τ(1) = μ(q)` is
`gaussSum_one_eq_moebius`).

* For `(m, q) = 1`, `e(am/q) = φ(q)⁻¹ Σ_χ χ⁻¹(a) χ⁻¹(m) τ(χ)` (`expand_unit`), so
  `Σ_{m≤Y} Λ(m) e(m(a/q+β)) = φ(q)⁻¹ Σ_χ χ⁻¹(a) τ(χ) Σ_{m≤Y} Λ(m) χ⁻¹(m) e(mβ) + (terms with (m,q)>1)`
  (`prefix_expand`).
* `χ = 1` gives `φ(q)⁻¹ μ(q) Σ Λ(m) 1(m) e(mβ)`, compared with `μ(q)/φ(q)·Σ e(mβ)` by
  `PrincipalTwistBound`; `χ ≠ 1` is bounded by `NonprincipalTwistBound` and
  `Σ_χ ‖τ(χ)‖ ≤ φ(q)^{3/2}` (Parseval plus Cauchy–Schwarz).
* On the arcs (`Y ≤ 2X`, `q ≤ √X`, `|β| ≤ 1/(q√X)`), the envelope is `≤ 80 √X √(1+|β|X) log² X`
  (`envelope_arc`); `Y < 2` is trivial.
-/

namespace DyadicGRH.TwistA

open DyadicGRH.TwistP DyadicGRH.TwistG

noncomputable section

open Finset

local notation "Λ" => ArithmeticFunction.vonMangoldt

lemma phase_split (q : ℕ) [NeZero q] (a : ℤ) (β : ℝ) (m : ℕ) :
    signedPhase ((m : ℝ) * ((a : ℝ) / q + β)) =
      ZMod.stdAddChar ((a : ZMod q) * (m : ZMod q)) * signedPhase ((m : ℝ) * β) := by
  have e : (a : ZMod q) * (m : ZMod q) = ((a * m : ℤ) : ZMod q) := by push_cast; ring
  rw [e, ZMod.stdAddChar_coe]
  unfold signedPhase
  rw [← Complex.exp_add]
  congr 1
  have hq : (q : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne q
  push_cast
  field_simp

/-- The character expansion of the twisted prime sum. -/
lemma prefix_expand (q : ℕ) [NeZero q] (a : ℤ) (ha : IsUnit (a : ZMod q)) (Y β : ℝ) :
    signedPrefixLambda Y ((a : ℝ) / q + β) =
      (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
          χ⁻¹ (a : ZMod q) * gaussSum χ ZMod.stdAddChar * twistedSum χ⁻¹ Y β +
        ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ¬ m.Coprime q),
          (Λ m : ℂ) * signedPhase ((m : ℝ) * ((a : ℝ) / q + β)) := by
  unfold signedPrefixLambda twistedSum
  rw [sum_filter]
  have h1 : (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
      χ⁻¹ (a : ZMod q) * gaussSum χ ZMod.stdAddChar *
        ∑ m ∈ Icc 1 ⌊Y⌋₊, (Λ m : ℂ) * χ⁻¹ (m : ZMod q) * signedPhase ((m : ℝ) * β) =
      ∑ m ∈ Icc 1 ⌊Y⌋₊, (q.totient : ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q,
        χ⁻¹ (a : ZMod q) * gaussSum χ ZMod.stdAddChar *
          ((Λ m : ℂ) * χ⁻¹ (m : ZMod q) * signedPhase ((m : ℝ) * β)) := by
    simp_rw [mul_sum]
    rw [sum_comm]
  rw [h1, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  by_cases hc : m.Coprime q
  · rw [if_neg (not_not.2 hc), add_zero]
    have hu : IsUnit ((m : ℕ) : ZMod q) := (ZMod.isUnit_iff_coprime m q).2 hc
    rw [phase_split, expand_unit (ha.mul hu)]
    simp only [mul_sum, sum_mul]
    apply sum_congr rfl
    intro χ _
    rw [map_mul]
    ring
  · rw [if_pos hc]
    have hnu : ¬ IsUnit ((m : ℕ) : ZMod q) := fun h => hc ((ZMod.isUnit_iff_coprime m q).1 h)
    have h0 : ∑ χ : DirichletCharacter ℂ q, χ⁻¹ (a : ZMod q) * gaussSum χ ZMod.stdAddChar *
        ((Λ m : ℂ) * χ⁻¹ (m : ZMod q) * signedPhase ((m : ℝ) * β)) = 0 :=
      sum_eq_zero fun χ _ => by rw [MulChar.map_nonunit _ hnu]; ring
    rw [h0, mul_zero, zero_add]

lemma norm_nonunit_part (q : ℕ) (Y α : ℝ) :
    ‖∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ¬ m.Coprime q),
        (Λ m : ℂ) * signedPhase ((m : ℝ) * α)‖ ≤ nonunitLambda q Y := by
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  unfold nonunitLambda
  apply sum_congr rfl
  intro m _
  rw [norm_mul, norm_phase, mul_one, Complex.norm_real,
    Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]

/-- The envelope on the arcs. -/
lemma envelope_arc (X Y : ℝ) (hX : 2 ≤ X) (hY : 2 ≤ Y) (hYX : Y ≤ 2 * X) (q : ℕ) (hq : 1 ≤ q)
    (hqX : (q : ℝ) ≤ Real.sqrt X) (β : ℝ) (hβ : |β| ≤ 1 / ((q : ℝ) * Real.sqrt X)) :
    twistEnvelope q Y β ≤
      80 * Real.sqrt X * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 := by
  unfold twistEnvelope
  have hX0 : 0 < X := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set s := Real.sqrt X with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 hX0
  have hss : s * s = X := Real.mul_self_sqrt hX0.le
  have hs1 : 1 ≤ s := Real.one_le_sqrt.2 (by linarith)
  have hsX : s ≤ X := by nlinarith
  set B := |β| * X with hB
  have hβ0 : 0 ≤ |β| := abs_nonneg β
  have hB0 : 0 ≤ B := by positivity
  -- `|β| X ≤ √X`
  have hBs : B ≤ s := by
    have hqs : 0 < (q : ℝ) * s := by positivity
    have h1 : |β| * ((q : ℝ) * s) ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hβ hqs.le
      rwa [one_div, inv_mul_cancel₀ hqs.ne'] at this
    have h2 : |β| * s ≤ 1 := by nlinarith
    rw [hB, ← hss]
    nlinarith
  set b := Real.sqrt (1 + B) with hb
  have hb1 : 1 ≤ b := Real.one_le_sqrt.2 (by linarith)
  have hbb : b * b = 1 + B := Real.mul_self_sqrt (by linarith)
  -- logarithms
  set L := Real.log X with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hqY1 : 1 ≤ (q : ℝ) * Y := by nlinarith
  have hqY : (q : ℝ) * Y ≤ X ^ 3 := by
    have h0 : (q : ℝ) * Y ≤ s * (2 * X) := mul_le_mul hqX hYX (by linarith) hs0.le
    have h1 : s * (2 * X) ≤ X * (2 * X) := mul_le_mul_of_nonneg_right hsX (by linarith)
    have h2 : X * (2 * X) ≤ X ^ 3 := by
      have := mul_nonneg (sq_nonneg X) (sub_nonneg.2 hX)
      nlinarith
    linarith
  set ℓ := Real.log ((q : ℝ) * Y) with hℓ
  have hℓ0 : 0 ≤ ℓ := Real.log_nonneg hqY1
  have hℓ3 : ℓ ≤ 3 * L := by
    have := Real.log_le_log (by linarith) hqY
    rw [Real.log_pow] at this; push_cast at this; linarith
  have hℓ2 : ℓ ^ 2 ≤ 9 * L ^ 2 := by nlinarith
  -- `1 + |β|Y ≤ 2(1 + B)`
  have hBY : 1 + |β| * Y ≤ 2 * (1 + B) := by
    have := mul_le_mul_of_nonneg_left hYX hβ0
    rw [hB]; nlinarith
  have hBY0 : 0 ≤ |β| * Y := by positivity
  -- first term
  have hsY : Real.sqrt Y ≤ 3 / 2 * s := by
    rw [show (3 / 2 : ℝ) * s = Real.sqrt ((3 / 2) ^ 2 * X) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hbY : Real.sqrt (1 + |β| * Y) ≤ 3 / 2 * b := by
    rw [show (3 / 2 : ℝ) * b = Real.sqrt ((3 / 2) ^ 2 * (1 + B)) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hT1 : Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 ≤ 21 * s * b * L ^ 2 := by
    calc Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 ≤ (3 / 2 * s) * (3 / 2 * b) * (9 * L ^ 2) := by
          gcongr
      _ ≤ 21 * s * b * L ^ 2 := by
          have : 0 ≤ s * b * L ^ 2 := by positivity
          nlinarith
  -- second term
  have hY10 : Y ^ (1 / 10 : ℝ) ≤ 2 * X ^ (1 / 10 : ℝ) := by
    calc Y ^ (1 / 10 : ℝ) ≤ (2 * X) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by linarith) hYX (by norm_num)
      _ = 2 ^ (1 / 10 : ℝ) * X ^ (1 / 10 : ℝ) := Real.mul_rpow (by norm_num) hX0.le
      _ ≤ 2 * X ^ (1 / 10 : ℝ) := by
          have : (2 : ℝ) ^ (1 / 10 : ℝ) ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by norm_num : (1 / 10 : ℝ) ≤ 1)
          exact mul_le_mul_of_nonneg_right this (by positivity)
  set x := X ^ (1 / 10 : ℝ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hx2 : x ^ 2 * s ≤ X := by
    have e : x ^ 2 * s = X ^ (7 / 10 : ℝ) := by
      rw [hx, hs, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le,
        ← Real.rpow_add hX0]
      norm_num
    rw [e]
    simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ X)
      (by norm_num : (7 / 10 : ℝ) ≤ 1)
  have hxb : x * b ≤ 3 / 2 * s := by
    have h1 : (x * b) ^ 2 ≤ (3 / 2 * s) ^ 2 := by
      have : (x * b) ^ 2 = x ^ 2 * (1 + B) := by rw [mul_pow, sq b, hbb]
      rw [this]
      have h2 : x ^ 2 * (1 + B) ≤ x ^ 2 * (2 * s) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      nlinarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h1
  have hT2 : Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 ≤ 54 * s * b * L ^ 2 := by
    have hY10' : 0 ≤ Y ^ (1 / 10 : ℝ) := by positivity
    calc Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 ≤ (2 * x) * (2 * (1 + B)) * (9 * L ^ 2) := by
          gcongr
      _ = 36 * ((x * b) * b) * L ^ 2 := by rw [← hbb]; ring
      _ ≤ 36 * ((3 / 2 * s) * b) * L ^ 2 := by gcongr
      _ = 54 * s * b * L ^ 2 := by ring
  have : 0 ≤ s * b * L ^ 2 := by positivity
  linarith

lemma moebius_div_totient_norm_le (q : ℕ) (hq : 1 ≤ q) :
    ‖(((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)) : ℂ)‖ ≤ 1 := by
  rw [norm_div]
  simp only [Complex.norm_real, Real.norm_eq_abs]
  rw [div_eq_mul_inv]
  have hφ : (1 : ℝ) ≤ Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hμ : |(ArithmeticFunction.moebius q : ℝ)| ≤ 1 := by
    have := ArithmeticFunction.abs_moebius_le_one (n := q)
    exact_mod_cast this
  rw [abs_of_pos (by linarith : (0 : ℝ) < Nat.totient q), ← div_eq_mul_inv, div_le_one (by linarith)]
  linarith

set_option maxHeartbeats 4000000 in
/-- **Assembly**, with the Ramanujan sum `τ(1) = μ(q)` as a hypothesis. -/
theorem _root_.DyadicGRH.signedAdditiveGRH_of_twists_ram
    (hRam : ∀ (q : ℕ) [NeZero q], gaussSum (1 : MulChar (ZMod q) ℂ)
      (ZMod.stdAddChar : AddChar (ZMod q) ℂ) = (ArithmeticFunction.moebius q : ℂ))
    (hN : NonprincipalTwistBound) (hP : PrincipalTwistBound) : SignedAdditiveGRH := by
  obtain ⟨CN, hCN, hNb⟩ := hN
  obtain ⟨CP, hCP, hPb⟩ := hP
  refine ⟨80 * (CP + CN + 12) + 8, by positivity,
    fun X hX Y hY0 hY2X q hq hqX a ha β hβ => ?_⟩
  haveI : NeZero q := ⟨by omega⟩
  have hX0 : 0 < X := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsX1 : 1 ≤ Real.sqrt X := Real.one_le_sqrt.2 (by linarith)
  have hsq1 : 1 ≤ Real.sqrt ((q : ℝ) * X) := Real.one_le_sqrt.2 (by nlinarith)
  have hsB1 : 1 ≤ Real.sqrt (1 + |β| * X) := Real.one_le_sqrt.2 (by nlinarith [abs_nonneg β])
  have hL : (1 / 2 : ℝ) ≤ Real.log X := by
    have := Real.log_le_log (by norm_num) hX
    have := Real.log_two_gt_d9; linarith
  have hL2 : (1 / 4 : ℝ) ≤ Real.log X ^ 2 := by nlinarith
  set R := Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 with hR
  have hR4 : 1 / 4 ≤ R := by
    have : 1 ≤ Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) := by nlinarith
    rw [hR]; nlinarith
  have hμφ := moebius_div_totient_norm_le q hq
  have hRe : (80 * (CP + CN + 12) + 8) * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) *
      Real.log X ^ 2 = (80 * (CP + CN + 12) + 8) * R := by rw [hR]; ring
  rw [hRe]
  by_cases hY2 : Y < 2
  · -- trivial range
    have hS : signedPrefixLambda Y ((a : ℝ) / q + β) = 0 := by
      unfold signedPrefixLambda
      apply sum_eq_zero
      intro m hm
      have hfl : ⌊Y⌋₊ < 2 := (Nat.floor_lt hY0).2 (by push_cast; exact hY2)
      simp only [mem_Icc] at hm
      have : m = 1 := by omega
      subst this
      simp
    have hV : ‖signedPrefixV Y β‖ ≤ 2 := by
      unfold signedPrefixV
      refine (norm_sum_le _ _).trans ?_
      simp only [norm_phase, sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one]
      have := Nat.floor_le hY0
      linarith
    rw [hS, zero_sub, norm_neg, norm_mul]
    have : ‖(((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)) : ℂ)‖ * ‖signedPrefixV Y β‖ ≤ 2 := by
      nlinarith [norm_nonneg (signedPrefixV Y β),
        norm_nonneg ((((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)) : ℂ))]
    have : 0 ≤ 80 * (CP + CN + 12) * R := by positivity
    nlinarith
  push_neg at hY2
  -- `(a : ZMod q)` is a unit
  have ha' : IsUnit (a : ZMod q) := by
    rw [ZMod.coe_int_isUnit_iff_isCoprime, Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    exact_mod_cast ha
  have hexp := prefix_expand q a ha' Y β
  set F : DirichletCharacter ℂ q → ℂ := fun χ =>
    χ⁻¹ (a : ZMod q) * gaussSum χ ZMod.stdAddChar * twistedSum χ⁻¹ Y β with hF
  set Rn := ∑ m ∈ (Icc 1 ⌊Y⌋₊).filter (fun m : ℕ => ¬ m.Coprime q),
      (Λ m : ℂ) * signedPhase ((m : ℝ) * ((a : ℝ) / q + β)) with hRn
  have hsplit : ∑ χ : DirichletCharacter ℂ q, F χ = F 1 + ∑ χ ∈ univ.erase 1, F χ :=
    (add_sum_erase _ _ (mem_univ 1)).symm
  have hF1 : F 1 = (ArithmeticFunction.moebius q : ℂ) * twistedSum (1 : DirichletCharacter ℂ q) Y β := by
    simp only [hF, inv_one, MulChar.one_apply ha', one_mul]
    rw [hRam q]
  have hφ0 : (q.totient : ℂ) ≠ 0 := totient_ne_zero_complex
  have hkey : signedPrefixLambda Y ((a : ℝ) / q + β) -
      (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)) : ℂ) * signedPrefixV Y β =
      (q.totient : ℂ)⁻¹ * (ArithmeticFunction.moebius q : ℂ) *
          (twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β) +
        (q.totient : ℂ)⁻¹ * ∑ χ ∈ univ.erase 1, F χ + Rn := by
    rw [hexp, hsplit, hF1]
    push_cast
    field_simp
    ring
  rw [hkey]
  -- bounds
  have hφ1 : (1 : ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hφinv : ‖(q.totient : ℂ)⁻¹‖ = (q.totient : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  have hφinv1 : (q.totient : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hφ1
  have hμ1 : ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  set env := twistEnvelope q Y β with henv
  have henv0 : 0 ≤ env := by
    rw [henv]; unfold twistEnvelope; positivity
  have hP1 := hPb q hq Y hY2 β
  have b1 : ‖(q.totient : ℂ)⁻¹ * (ArithmeticFunction.moebius q : ℂ) *
      (twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β)‖ ≤ CP * env := by
    rw [norm_mul, norm_mul, hφinv]
    have h1 : (q.totient : ℝ)⁻¹ * ‖(ArithmeticFunction.moebius q : ℂ)‖ ≤ 1 := by
      have := mul_le_mul hφinv1 hμ1 (norm_nonneg _) zero_le_one
      linarith
    have h2 : 0 ≤ (q.totient : ℝ)⁻¹ * ‖(ArithmeticFunction.moebius q : ℂ)‖ := by positivity
    calc (q.totient : ℝ)⁻¹ * ‖(ArithmeticFunction.moebius q : ℂ)‖ *
          ‖twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β‖
        ≤ 1 * (CP * env) := mul_le_mul h1 hP1 (norm_nonneg _) zero_le_one
      _ = CP * env := one_mul _
  have hFχ : ∀ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖F χ‖ ≤
      ‖gaussSum χ ZMod.stdAddChar‖ * (CN * env) := by
    intro χ hχ
    have hχ1 : χ ≠ 1 := ne_of_mem_erase hχ
    have hinv : χ⁻¹ ≠ 1 := inv_ne_one.2 hχ1
    simp only [hF]
    rw [norm_mul, norm_mul]
    have h1 : ‖χ⁻¹ (a : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
    have h2 := hNb q hq χ⁻¹ hinv Y hY2 β
    have h3 : 0 ≤ ‖gaussSum χ ZMod.stdAddChar‖ := norm_nonneg _
    calc ‖χ⁻¹ (a : ZMod q)‖ * ‖gaussSum χ ZMod.stdAddChar‖ * ‖twistedSum χ⁻¹ Y β‖
        ≤ 1 * ‖gaussSum χ ZMod.stdAddChar‖ * (CN * env) := by gcongr
      _ = _ := by ring
  have hsumτ : ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖gaussSum χ ZMod.stdAddChar‖ ≤
      (q.totient : ℝ) * Real.sqrt q.totient :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun _ _ _ => norm_nonneg _)).trans
      sum_norm_gaussSum_le
  have hsφ : Real.sqrt q.totient ≤ Real.sqrt q := Real.sqrt_le_sqrt (by exact_mod_cast Nat.totient_le q)
  have b2 : ‖(q.totient : ℂ)⁻¹ * ∑ χ ∈ univ.erase 1, F χ‖ ≤ CN * Real.sqrt q * env := by
    rw [norm_mul, hφinv]
    have h1 : ‖∑ χ ∈ univ.erase 1, F χ‖ ≤
        (∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ q), ‖gaussSum χ ZMod.stdAddChar‖) * (CN * env) := by
      refine (norm_sum_le _ _).trans ?_
      rw [sum_mul]
      exact sum_le_sum hFχ
    have hφ0' : (0 : ℝ) < q.totient := by linarith
    calc (q.totient : ℝ)⁻¹ * ‖∑ χ ∈ univ.erase 1, F χ‖
        ≤ (q.totient : ℝ)⁻¹ * (((q.totient : ℝ) * Real.sqrt q.totient) * (CN * env)) := by
          gcongr
          exact h1.trans (mul_le_mul_of_nonneg_right hsumτ (by positivity))
      _ = Real.sqrt q.totient * (CN * env) := by field_simp
      _ ≤ Real.sqrt q * (CN * env) := by gcongr
      _ = CN * Real.sqrt q * env := by ring
  have b3 : ‖Rn‖ ≤ 12 * env := by
    refine (norm_nonunit_part q Y _).trans ((nonunitLambda_le_env q hq Y hY2).trans ?_)
    rw [henv]; unfold twistEnvelope
    have hs1 : 1 ≤ Real.sqrt (1 + |β| * Y) := Real.one_le_sqrt.2 (by nlinarith [abs_nonneg β])
    have : 0 ≤ Real.sqrt Y * Real.log ((q : ℝ) * Y) ^ 2 := by positivity
    have : 0 ≤ Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * Real.log ((q : ℝ) * Y) ^ 2 := by
      have : 0 ≤ 1 + |β| * Y := by nlinarith [abs_nonneg β]
      positivity
    nlinarith
  have hsq1' : 1 ≤ Real.sqrt q := Real.one_le_sqrt.2 hq1
  have hEnv := envelope_arc X Y hX hY2 hY2X q hq hqX β hβ
  have htot : ‖(q.totient : ℂ)⁻¹ * (ArithmeticFunction.moebius q : ℂ) *
        (twistedSum (1 : DirichletCharacter ℂ q) Y β - signedPrefixV Y β) +
      (q.totient : ℂ)⁻¹ * ∑ χ ∈ univ.erase 1, F χ + Rn‖ ≤
      (CP + CN + 12) * Real.sqrt q * env := by
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) b3).trans ?_
    have : CP * env ≤ CP * Real.sqrt q * env := by
      have := mul_le_mul_of_nonneg_left hsq1' hCP.le
      nlinarith
    have : 12 * env ≤ 12 * Real.sqrt q * env := by nlinarith
    linarith
  refine htot.trans ?_
  have hqs : Real.sqrt q * Real.sqrt X = Real.sqrt ((q : ℝ) * X) :=
    (Real.sqrt_mul (Nat.cast_nonneg q) X).symm
  have hc0 : 0 ≤ (CP + CN + 12) * Real.sqrt q := by positivity
  calc (CP + CN + 12) * Real.sqrt q * env
      ≤ (CP + CN + 12) * Real.sqrt q *
          (80 * Real.sqrt X * Real.sqrt (1 + |β| * X) * Real.log X ^ 2) :=
        mul_le_mul_of_nonneg_left hEnv hc0
    _ = 80 * (CP + CN + 12) * R := by rw [hR, ← hqs]; ring
    _ ≤ (80 * (CP + CN + 12) + 8) * R := by nlinarith

/-- **Assembly**: `SignedAdditiveGRH` from the nonprincipal and principal twist bounds. -/
theorem _root_.DyadicGRH.signedAdditiveGRH_of_twists (hN : NonprincipalTwistBound) (hP : PrincipalTwistBound) :
    SignedAdditiveGRH :=
  signedAdditiveGRH_of_twists_ram (fun q _ => gaussSum_one_eq_moebius q) hN hP

end

end DyadicGRH.TwistA
