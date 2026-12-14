import E3.AsympS

/-!
# Theorem S (paper v22, `thm:barriers-S`), modulo named inputs

`thmS : Bound5 K_univ C₀ → AtomLemma → BourgainChangCor45 → Mertens2 → TheoremS C₀`.
Choices: `ε' = 1/20`, `c = min(1/(2C₀), 1/2)`, `K` even, `K ≥ max(K_univ, K_atom(4), 4, 10/ε)`
(`ε` the one-prime Bourgain–Chang saving at `δ = 1/2`).
-/

namespace E3

open Finset Real

lemma rpow_mono_exp {H a b : ℝ} (hH : 1 ≤ H) (hab : a ≤ b) : H ^ a ≤ H ^ b :=
  Real.rpow_le_rpow_of_exponent_le hH hab

lemma two_le_rpow_tenth {x : ℝ} (hx : 1024 ≤ x) : (2 : ℝ) ≤ x ^ (1 / 10 : ℝ) := by
  calc (2 : ℝ) = (1024 : ℝ) ^ (1 / 10 : ℝ) := by
        rw [show (1024 : ℝ) = 2 ^ (10 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    _ ≤ x ^ (1 / 10 : ℝ) := Real.rpow_le_rpow (by norm_num) hx (by norm_num)

/-- The Bourgain–Chang saving on cells is negligible: `x β^K ≤ 1/100`. -/
lemma asymS_beta (x Q n ε : ℝ) (K : ℕ) (hx : 1024 ≤ x) (hQ : 0 < Q) (hQle : Q ≤ x ^ (1 / 10 : ℝ))
    (hn : x / Q - 1 ≤ n) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hKε : 10 / ε ≤ (K : ℝ))
    (h3K : 100 * 3 ^ K ≤ x ^ (3 : ℝ)) :
    1 ≤ n ∧ x * ((x ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) + n ^ (-ε) + x ^ (1 / 2 : ℝ) / n) ^ K ≤ 1 / 100 := by
  have hxpos : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hpos : ∀ a : ℝ, 0 < x ^ a := fun a => Real.rpow_pos_of_pos hxpos a
  have hfloor : x ^ (8 / 10 : ℝ) ≤ n := by
    have h2 : x ^ (9 / 10 : ℝ) ≤ x / Q := by
      rw [le_div_iff₀ hQ]
      calc x ^ (9 / 10 : ℝ) * Q ≤ x ^ (9 / 10 : ℝ) * x ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hQle (hpos _).le
        _ = x := by rw [← Real.rpow_add hxpos]; norm_num
    have h3 : x ^ (8 / 10 : ℝ) + 1 ≤ x ^ (9 / 10 : ℝ) := by
      have e1 : x ^ (9 / 10 : ℝ) = x ^ (8 / 10 : ℝ) * x ^ (1 / 10 : ℝ) := by
        rw [← Real.rpow_add hxpos]; norm_num
      have e2 := two_le_rpow_tenth hx
      have e3 : (1 : ℝ) ≤ x ^ (8 / 10 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
      rw [e1]; nlinarith
    linarith
  have hn1 : 1 ≤ n := le_trans (Real.one_le_rpow hx1 (by norm_num)) hfloor
  refine ⟨hn1, ?_⟩
  set β := (x ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) + n ^ (-ε) + x ^ (1 / 2 : ℝ) / n with hβ
  have hp1 : (x ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) ≤ x ^ (-(4 / 10 * ε)) := by
    have hb : x ^ (85 / 100 : ℝ) ≤ x ^ (1 - 1 / 20 : ℝ) / Q := by
      rw [le_div_iff₀ hQ]
      calc x ^ (85 / 100 : ℝ) * Q ≤ x ^ (85 / 100 : ℝ) * x ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hQle (hpos _).le
        _ = x ^ (1 - 1 / 20 : ℝ) := by rw [← Real.rpow_add hxpos]; norm_num
    calc (x ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) ≤ (x ^ (85 / 100 : ℝ)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (hpos _) hb (by linarith)
      _ = x ^ (-(85 / 100 * ε)) := by rw [← Real.rpow_mul hxpos.le]; ring_nf
      _ ≤ _ := rpow_mono_exp hx1 (by nlinarith)
  have hp2 : n ^ (-ε) ≤ x ^ (-(4 / 10 * ε)) := by
    calc n ^ (-ε) ≤ (x ^ (8 / 10 : ℝ)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (hpos _) hfloor (by linarith)
      _ = x ^ (-(8 / 10 * ε)) := by rw [← Real.rpow_mul hxpos.le]; ring_nf
      _ ≤ _ := rpow_mono_exp hx1 (by nlinarith)
  have hp3 : x ^ (1 / 2 : ℝ) / n ≤ x ^ (-(4 / 10 * ε)) := by
    rw [div_le_iff₀ (by linarith)]
    calc x ^ (1 / 2 : ℝ) = x ^ (-(3 / 10) : ℝ) * x ^ (8 / 10 : ℝ) := by
          rw [← Real.rpow_add hxpos]; norm_num
      _ ≤ x ^ (-(4 / 10 * ε)) * n :=
          mul_le_mul (rpow_mono_exp hx1 (by nlinarith)) hfloor (hpos _).le (hpos _).le
  have hβle : β ≤ 3 * x ^ (-(4 / 10 * ε)) := by rw [hβ]; linarith
  have hβ0 : 0 ≤ β := by positivity
  have h3 : x ^ (-(4 / 10 * ε) * K) ≤ x ^ (-(4 : ℝ)) := by
    apply rpow_mono_exp hx1
    have : 4 ≤ 4 / 10 * ε * K := by
      have := mul_le_mul_of_nonneg_left hKε (show (0 : ℝ) ≤ 4 / 10 * ε by positivity)
      rw [show 4 / 10 * ε * (10 / ε) = 4 by field_simp] at this; linarith
    linarith
  have hβK : β ^ K ≤ 3 ^ K * x ^ (-(4 : ℝ)) := by
    calc β ^ K ≤ (3 * x ^ (-(4 / 10 * ε))) ^ K := pow_le_pow_left₀ hβ0 hβle K
      _ = 3 ^ K * x ^ (-(4 / 10 * ε) * K) := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hxpos.le]
      _ ≤ 3 ^ K * x ^ (-(4 : ℝ)) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : x * (3 ^ K * x ^ (-(4 : ℝ))) = 3 ^ K / x ^ (3 : ℝ) := by
    rw [show (-(4 : ℝ)) = -(1 + 3) by norm_num, Real.rpow_neg hxpos.le, Real.rpow_add hxpos,
      Real.rpow_one]
    field_simp
  have h5 : (3 : ℝ) ^ K / x ^ (3 : ℝ) ≤ 1 / 100 := by
    rw [div_le_iff₀ (hpos _)]; linarith
  calc x * β ^ K ≤ x * (3 ^ K * x ^ (-(4 : ℝ))) := mul_le_mul_of_nonneg_left hβK hxpos.le
    _ = _ := h4
    _ ≤ _ := h5

/-- `(x − Q)^K ≥ 0.99 x^K` when `K·Q ≤ x/100`. -/
lemma asymS_HQK (x Q : ℝ) (K : ℕ) (hx : 0 < x) (hQ0 : 0 ≤ Q) (hQx : Q ≤ x) (hKQ : (K : ℝ) * Q ≤ x / 100) :
    (99 / 100) * x ^ K ≤ (x - Q) ^ K := by
  have hBern := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(Q / x) by
    have : Q / x ≤ 1 := by rw [div_le_one hx]; exact hQx
    linarith) K
  have e1 : (x - Q) ^ K = x ^ K * (1 + -(Q / x)) ^ K := by
    rw [← mul_pow]; congr 1; field_simp; ring
  rw [e1]
  have e2 : (99 / 100 : ℝ) ≤ 1 + K * -(Q / x) := by
    have : (K : ℝ) * (Q / x) ≤ 1 / 100 := by
      rw [← mul_div_assoc, div_le_iff₀ hx]; linarith
    linarith
  have hHK : (0 : ℝ) ≤ x ^ K := by positivity
  nlinarith

/-- The absolute loss from primes above `x`: at most `x^K · E / log x`. -/
lemma asymS_tail (x A C Cp : ℝ) (K : ℕ) (hx : 1 ≤ x) (hlog : 0 < Real.log x) (hA : 0 ≤ A) (hCp : 0 ≤ Cp) :
    x ^ K * (A * Real.log 2 * x / Real.log x) *
      (1 / x + 2 ^ K * (1 / x + Cp * (x ^ (1 - 1 / 20 : ℝ)) ^ (-(4 : ℝ))))
      ≤ x ^ K * (A * Real.log 2 * (1 + 2 ^ K + 2 ^ K * Cp) / Real.log x) := by
  have hxpos : 0 < x := by linarith
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hpw : x * (x ^ (1 - 1 / 20 : ℝ)) ^ (-(4 : ℝ)) ≤ 1 := by
    rw [← Real.rpow_mul hxpos.le]
    calc x * x ^ ((1 - 1 / 20 : ℝ) * -(4 : ℝ)) = x ^ (1 + (1 - 1 / 20 : ℝ) * -(4 : ℝ)) := by
          rw [Real.rpow_add hxpos, Real.rpow_one]
      _ ≤ x ^ (0 : ℝ) := rpow_mono_exp hx (by norm_num)
      _ = 1 := Real.rpow_zero _
  have e1 : A * Real.log 2 * x / Real.log x * (1 / x + 2 ^ K * (1 / x + Cp * (x ^ (1 - 1 / 20 : ℝ)) ^ (-(4 : ℝ))))
      = A * Real.log 2 / Real.log x * (1 + 2 ^ K + 2 ^ K * Cp * (x * (x ^ (1 - 1 / 20 : ℝ)) ^ (-(4 : ℝ)))) := by
    field_simp; ring
  rw [e1, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hlog]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have : 2 ^ K * Cp * (x * (x ^ (1 - 1 / 20 : ℝ)) ^ (-(4 : ℝ))) ≤ 2 ^ K * Cp * 1 :=
    mul_le_mul_of_nonneg_left hpw (by positivity)
  linarith

/-- `τ = (log 3Q)^{-C₀} ≥ 3^{-C₀} l^{-1/2}` when `log Q ≤ l^c`, `c C₀ ≤ 1/2`, `l ≥ 1`. -/
lemma asymS_tau (Q l c C₀ : ℝ) (hQ : 1 ≤ Q) (hl : 1 ≤ l) (hc0 : 0 ≤ c) (hC₀ : 0 < C₀)
    (hcC : c * C₀ ≤ 1 / 2) (hlogQ : Real.log Q ≤ l ^ c) :
    3 ^ (-C₀) * l ^ (-(1 / 2 : ℝ)) ≤ Real.log (3 * Q) ^ (-C₀) := by
  have hlpos : 0 < l := by linarith
  have hlog3Q : 0 < Real.log (3 * Q) := Real.log_pos (by linarith)
  have hlc1 : 1 ≤ l ^ c := Real.one_le_rpow hl hc0
  have h1 : Real.log (3 * Q) ≤ 3 * l ^ c := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  have h2 : (3 * l ^ c) ^ (-C₀) ≤ Real.log (3 * Q) ^ (-C₀) :=
    Real.rpow_le_rpow_of_nonpos hlog3Q h1 (by linarith)
  have h3 : (3 * l ^ c) ^ (-C₀) = 3 ^ (-C₀) * l ^ (-(c * C₀)) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hlpos.le]; ring_nf
  have h4 : l ^ (-(1 / 2 : ℝ)) ≤ l ^ (-(c * C₀)) := rpow_mono_exp hl (by linarith)
  rw [h3] at h2
  have : 3 ^ (-C₀) * l ^ (-(1 / 2 : ℝ)) ≤ 3 ^ (-C₀) * l ^ (-(c * C₀)) :=
    mul_le_mul_of_nonneg_left h4 (by positivity)
  linarith

/-- `E / l ≤ 0.05 · 3^{-C₀} l^{-1/2}` when `l ≥ (20·3^{C₀}E)²`. -/
lemma asymS_El (E l C₀ : ℝ) (hE : 0 ≤ E) (hl : 0 < l) (hlE : (20 * 3 ^ C₀ * E) ^ 2 ≤ l) :
    E / l ≤ (5 / 100) * (3 ^ (-C₀) * l ^ (-(1 / 2 : ℝ))) := by
  set s := l ^ (1 / 2 : ℝ) with hs
  have hspos : 0 < s := by positivity
  have hss : s * s = l := by rw [hs, ← Real.rpow_add hl]; norm_num
  have hsinv : l ^ (-(1 / 2 : ℝ)) = s⁻¹ := by rw [hs, Real.rpow_neg hl.le]
  have h0 : 0 ≤ 20 * 3 ^ C₀ * E := by positivity
  have hsq : 20 * 3 ^ C₀ * E ≤ s := by
    rw [hs]
    calc 20 * 3 ^ C₀ * E = ((20 * 3 ^ C₀ * E) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_mul h0]; norm_num
      _ ≤ l ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) (by
          rw [show ((20 * 3 ^ C₀ * E) ^ (2 : ℝ)) = (20 * 3 ^ C₀ * E) ^ (2 : ℕ) by norm_cast]
          exact hlE) (by norm_num)
  have h3inv : (3 : ℝ) ^ (-C₀) * 3 ^ C₀ = 1 := by rw [← Real.rpow_add (by norm_num)]; norm_num
  have h3pos : (0 : ℝ) < 3 ^ (-C₀) := by positivity
  rw [hsinv, ← hss, div_le_iff₀ (by positivity)]
  have : E = 3 ^ (-C₀) * (3 ^ C₀ * E) := by rw [← mul_assoc, h3inv, one_mul]
  have key : 3 ^ (-C₀) * (3 ^ C₀ * E) ≤ 3 ^ (-C₀) * (s / 20) :=
    mul_le_mul_of_nonneg_left (by linarith) h3pos.le
  have e1 : 5 / 100 * (3 ^ (-C₀) * s⁻¹) * (s * s) = 3 ^ (-C₀) * (s / 20) := by
    field_simp; ring
  rw [e1]; linarith

set_option maxHeartbeats 2000000 in
theorem thmS (K_univ : ℕ) (C₀ : ℝ) (hC₀ : 0 < C₀) (h5 : Bound5 K_univ C₀) (hAtom : AtomLemma)
    (hBC : BourgainChangCor45) (hM : Mertens2) : TheoremS C₀ := by
  intro A hA
  obtain ⟨ε, hε, hε2, hBCp⟩ := prog_sum_le_bc hBC
  obtain ⟨K_A, C_A, -, hAtK⟩ := card_box_hit_le_atom hAtom 4 (by norm_num)
  obtain ⟨Bm, Cm, hMert⟩ := hM
  set K := 2 * (K_univ + K_A + 4 + ⌈10 / ε⌉₊) with hKdef
  have hKe : Even K := ⟨K_univ + K_A + 4 + ⌈10 / ε⌉₊, by omega⟩
  have hK4 : 4 ≤ K := by omega
  have hKuniv : K_univ ≤ K := by omega
  have hKA : K_A ≤ K := by omega
  have hKε : 10 / ε ≤ (K : ℝ) := by
    have h1 : 10 / ε ≤ (⌈10 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈10 / ε⌉₊ : ℝ) ≤ K := by exact_mod_cast (show ⌈10 / ε⌉₊ ≤ K by omega)
    linarith
  have h5K := bound5_mono h5 hKuniv
  have hAt := hAtK K hKA hKe
  set c : ℝ := min (1 / (2 * C₀)) (1 / 2) with hcdef
  have hc0 : 0 < c := lt_min (by positivity) (by norm_num)
  have hc2 : c ≤ 1 / 2 := min_le_right _ _
  have hcC : c * C₀ ≤ 1 / 2 := by
    have : c ≤ 1 / (2 * C₀) := min_le_left _ _
    calc c * C₀ ≤ 1 / (2 * C₀) * C₀ := mul_le_mul_of_nonneg_right this hC₀.le
      _ = 1 / 2 := by field_simp
  have hc1 : c < 1 / C₀ := by
    have : c ≤ 1 / (2 * C₀) := min_le_left _ _
    have : 1 / (2 * C₀) < 1 / C₀ := one_div_lt_one_div_of_lt hC₀ (by linarith)
    linarith
  refine ⟨K, 1 / 20, c, by norm_num, hc0, hc1, ?_⟩
  set Cp := max C_A 0 with hCp
  set E : ℝ := A * Real.log 2 * (1 + 2 ^ K + 2 ^ K * Cp) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set Λ : ℝ := max (max (max 100 (Real.log 1024)) (max (300 * |Cm|) ((10 / 9) * Real.log (100 * K))))
    (max ((1 / 3) * Real.log (100 * 3 ^ K)) ((20 * 3 ^ C₀ * E) ^ 2)) with hΛdef
  refine ⟨⌈Real.exp Λ⌉₊ + 1, fun H hH0 P r Q hP hprod hQ hlogQ hcase => ?_⟩
  have hHexp : Real.exp Λ ≤ H := by
    have := Nat.le_ceil (Real.exp Λ)
    have h2 : ((⌈Real.exp Λ⌉₊ + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hH0
    push_cast at h2; linarith
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hHexp
  set l := Real.log H with hldef
  have hlΛ : Λ ≤ l := by rw [hldef, ← Real.exp_le_exp, Real.exp_log hHpos]; exact hHexp
  have hl100 : 100 ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hl1024 : Real.log 1024 ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hlΛ
  have hlCm : 300 * |Cm| ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hlK : (10 / 9) * Real.log (100 * K) ≤ l :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hlΛ
  have hl3K : (1 / 3) * Real.log (100 * 3 ^ K) ≤ l :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlΛ
  have hlE : (20 * 3 ^ C₀ * E) ^ 2 ≤ l := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlΛ
  have hlpos : 0 < l := by linarith
  have hpowH : ∀ a : ℝ, (H : ℝ) ^ a = Real.exp (a * l) := fun a => rpow_eq_exp_log hHpos a
  have hexp_ge : ∀ (a b : ℝ), 0 < b → Real.log b ≤ a * l → b ≤ (H : ℝ) ^ a := by
    intro a b hb h
    rw [hpowH, ← Real.exp_log hb]; exact Real.exp_le_exp.2 h
  have hH1024 : (1024 : ℝ) ≤ H := by
    have := hexp_ge 1 1024 (by norm_num) (by linarith)
    rwa [Real.rpow_one] at this
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hH2 : 2 ≤ H := by exact_mod_cast (show (2 : ℝ) ≤ H by linarith)
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hQle : (Q : ℝ) ≤ (H : ℝ) ^ (1 / 10 : ℝ) := Q_le_rpow hHpos hQR hlogQ hl100 hc0.le hc2
  have hH110 : (H : ℝ) ^ (1 / 10 : ℝ) ≤ H := by
    calc (H : ℝ) ^ (1 / 10 : ℝ) ≤ (H : ℝ) ^ (1 : ℝ) := rpow_mono_exp hH1 (by norm_num)
      _ = H := Real.rpow_one _
  have hQH : Q ≤ H := by exact_mod_cast (le_trans hQle hH110)
  have hHa_pos : ∀ a : ℝ, 0 < (H : ℝ) ^ a := fun a => Real.rpow_pos_of_pos hHpos a
  have hTlow : (H : ℝ) ^ (1 / 2 : ℝ) < (H : ℝ) ^ (1 - 1 / 20 : ℝ) / Q := by
    rw [lt_div_iff₀ hQR]
    have h1 : (H : ℝ) ^ (1 / 2 : ℝ) * Q ≤ (H : ℝ) ^ (1 / 2 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) :=
      mul_le_mul_of_nonneg_left hQle (hHa_pos _).le
    rw [← Real.rpow_add hHpos] at h1
    have h2 : (H : ℝ) ^ (1 / 2 + 1 / 10 : ℝ) < (H : ℝ) ^ (1 - 1 / 20 : ℝ) := by
      rw [hpowH, hpowH]; apply Real.exp_lt_exp.2; nlinarith
    linarith
  have hnfl : (H : ℝ) / Q - 1 ≤ ((H / Q : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := H) hQ
    have h2 : (H : ℝ) < ((H / Q : ℕ) : ℝ) * Q + Q := by exact_mod_cast this
    rw [div_sub_one hQR.ne', div_le_iff₀ hQR]; linarith
  have h3K : 100 * 3 ^ K ≤ (H : ℝ) ^ (3 : ℝ) := hexp_ge 3 _ (by positivity) (by linarith)
  obtain ⟨hnlow, hHβ⟩ := asymS_beta H Q ((H / Q : ℕ) : ℝ) ε K hH1024 hQR hQle hnfl hε hε2 hKε h3K
  have hHe : (2 : ℝ) ≤ (H : ℝ) ^ (1 - 1 / 20 : ℝ) := by
    refine hexp_ge _ 2 (by norm_num) ?_
    have : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    nlinarith
  -- Mertens on (H^{19/20}, H]
  set Msum := ∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - 1 / 20 : ℝ) < (p : ℝ)),
    (1 : ℝ) / p with hMsumdef
  have hyH : (H : ℝ) ^ (1 - 1 / 20 : ℝ) ≤ H := by
    calc (H : ℝ) ^ (1 - 1 / 20 : ℝ) ≤ (H : ℝ) ^ (1 : ℝ) := rpow_mono_exp hH1 (by norm_num)
      _ = H := Real.rpow_one _
  have hms := msum_le Bm Cm hMert H ((H : ℝ) ^ (1 - 1 / 20 : ℝ)) hHe hyH
  rw [← hMsumdef, Real.log_rpow hHpos, ← hldef] at hms
  have hMsum : Msum ≤ 6 / 100 := by
    have e1 : Real.log l - Real.log ((1 - 1 / 20) * l) = Real.log (1 / (1 - 1 / 20 : ℝ)) := by
      rw [Real.log_mul (by norm_num) hlpos.ne', Real.log_div one_ne_zero (by norm_num), Real.log_one]
      ring
    have e2 : Real.log (1 / (1 - 1 / 20 : ℝ)) ≤ 1 / 19 := log_inv_095
    have e3 : Cm / l ≤ |Cm| / l := div_le_div_of_nonneg_right (le_abs_self _) hlpos.le
    have e4 : Cm / ((1 - 1 / 20) * l) ≤ |Cm| / ((1 - 1 / 20) * l) :=
      div_le_div_of_nonneg_right (le_abs_self _) (by positivity)
    have e5 : |Cm| / l ≤ 1 / 300 := by rw [div_le_iff₀ hlpos]; linarith
    have e6 : |Cm| / ((1 - 1 / 20) * l) ≤ 1 / 285 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [abs_nonneg Cm]
    linarith
  set β : ℝ := ((H : ℝ) ^ (1 - 1 / 20 : ℝ) / Q) ^ (-ε) + ((H / Q : ℕ) : ℝ) ^ (-ε)
      + (H : ℝ) ^ (1 / 2 : ℝ) / ((H / Q : ℕ) : ℝ) with hβdef
  have hX : 93 / 100 ≤ 1 - Msum - (H : ℝ) * β ^ K := by linarith
  -- (H − Q)^K
  have hKQ : (K : ℝ) * Q ≤ H / 100 := by
    have h1 : 100 * (K : ℝ) ≤ (H : ℝ) ^ (9 / 10 : ℝ) := hexp_ge _ _ (by positivity) (by linarith)
    have h2 : (K : ℝ) * Q ≤ K * (H : ℝ) ^ (1 / 10 : ℝ) := mul_le_mul_of_nonneg_left hQle (by positivity)
    have h3 : (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) = H := by
      rw [← Real.rpow_add hHpos]; norm_num
    have h4 : 100 * (K : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) ≤ H := by
      calc 100 * (K : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) ≤ (H : ℝ) ^ (9 / 10 : ℝ) * (H : ℝ) ^ (1 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (hHa_pos _).le
        _ = H := h3
    linarith
  have hHQK := asymS_HQK H Q K hHpos hQR.le (by exact_mod_cast hQH) hKQ
  -- tail term
  have hE2 := asymS_tail H A C_A Cp K hH1 (by linarith) (by linarith) (le_max_right _ _)
  rw [← hldef, ← hEdef] at hE2
  -- τ
  have hτlow := asymS_tau Q l c C₀ hQ1 (by linarith) hc0.le hC₀ hcC hlogQ
  have hEl := asymS_El E l C₀ hE0 hlpos hlE
  set τ := Real.log (3 * Q) ^ (-C₀) with hτdef
  have hτ0 : 0 ≤ τ := Real.rpow_nonneg (Real.log_pos (by linarith)).le _
  -- assemble
  have hmain := thmS_main (C₀ := C₀) (ε := ε) (C_A := C_A) (A := A) (ε' := 1 / 20) hK4 hC₀ h5K hε
    (by norm_num) (by norm_num) hBCp hAt H Q P r hH2 hQ hQH hP hprod hcase
    hTlow hnlow hHe (by rw [← hMsumdef, ← hβdef]; linarith)
  rw [← hMsumdef, ← hβdef, ← hτdef, ← hldef] at hmain
  have hHK : (0 : ℝ) ≤ (H : ℝ) ^ K := by positivity
  have h1 : 0.6 * τ * ((99 / 100) * (H : ℝ) ^ K) * (93 / 100)
      ≤ 0.6 * τ * ((H : ℝ) - Q) ^ K * (1 - Msum - (H : ℝ) * β ^ K) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hHQK (by positivity)) hX (by norm_num)
    exact mul_nonneg (by positivity) (le_trans (by positivity) hHQK)
  have h2 : (H : ℝ) ^ K * (E / l) ≤ (H : ℝ) ^ K * ((5 / 100) * τ) :=
    mul_le_mul_of_nonneg_left (le_trans hEl (by linarith)) hHK
  have h3 : (H : ℝ) ^ K * τ / 2 ≤ 0.6 * τ * ((99 / 100) * (H : ℝ) ^ K) * (93 / 100)
      - (H : ℝ) ^ K * ((5 / 100) * τ) := by nlinarith
  linarith

end E3
