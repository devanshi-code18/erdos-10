import E5.A3Tpnt
import E5.Clt

/-!
# Theorem 6.14 for complex tilts `z = ρ e^{iφ}`, `|φ| ≤ C₀/√L`
-/

namespace E5

open Real Finset ArithmeticFunction Complex

lemma ee_tilt (φ : ℝ) : ee (φ / (2 * π)) = cexp ((φ : ℂ) * I) := by
  unfold ee; congr 1; push_cast; field_simp

lemma g_tilt (ρ φ : ℝ) (hρ : 0 < ρ) :
    g (ρ / (1 + ρ)) (φ / (2 * π)) = (1 + (ρ : ℂ) * cexp ((φ : ℂ) * I)) / (1 + ρ) := by
  rw [g_eq_ee, ee_tilt]
  have : (1 : ℂ) + ρ ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + ρ ≠ 0)
  push_cast; field_simp; ring

lemma wqT_tilt (ρ φ : ℝ) (hρ : 0 < ρ) (L n : ℕ) (hn : n < 2 ^ L) :
    wqT (ρ / (1 + ρ)) (φ / (2 * π)) L n =
      ((2 ^ L / (1 + ρ) ^ L : ℝ) : ℂ) * ((ρ : ℂ) * cexp ((φ : ℂ) * I)) ^ s2 n := by
  unfold wqT wq
  have hs := s2_le_log n L hn
  have h1 : (1 : ℝ) + ρ ≠ 0 := by linarith
  have e1 : (2 * (ρ / (1 + ρ))) ^ s2 n * (2 * (1 - ρ / (1 + ρ))) ^ (L - s2 n) =
      2 ^ L / (1 + ρ) ^ L * ρ ^ s2 n := by
    have : 1 - ρ / (1 + ρ) = 1 / (1 + ρ) := by field_simp; ring
    rw [this, mul_pow, mul_pow, div_pow, div_pow, one_pow]
    have e : (2 : ℝ) ^ L = 2 ^ s2 n * 2 ^ (L - s2 n) := by rw [← pow_add]; congr 1; omega
    have e' : (1 + ρ) ^ L = (1 + ρ) ^ s2 n * (1 + ρ) ^ (L - s2 n) := by rw [← pow_add]; congr 1; omega
    rw [e, e']; field_simp
  rw [e1, show φ / (2 * π) * (s2 n : ℝ) = (s2 n : ℝ) * (φ / (2 * π)) by ring]
  have hee : ee ((s2 n : ℝ) * (φ / (2 * π))) = cexp ((φ : ℂ) * I) ^ s2 n := by
    rw [ee_mul_nat, ee_tilt]
  rw [hee, mul_pow]; push_cast; ring

/-- `|g(ψ)|² ≥ 1 − π²ψ²` -/
lemma normSq_g_lower (q ψ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) : 1 - π ^ 2 * ψ ^ 2 ≤ ‖g q ψ‖ ^ 2 := by
  rw [normSq_g]
  have h1 := Real.sin_sq_le_sq (x := π * ψ)
  have h2 : 4 * q * (1 - q) ≤ 1 := by nlinarith [sq_nonneg (2 * q - 1)]
  have h3 : 0 ≤ Real.sin (π * ψ) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ 4 * q * (1 - q) := by nlinarith
  nlinarith [mul_le_mul h2 h1 h3 (by norm_num : (0 : ℝ) ≤ 1)]

lemma one_sub_ge_exp (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) : Real.exp (-(2 * x)) ≤ 1 - x := by
  have h := Real.add_one_le_exp (2 * x)
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by linarith)]
  calc (1 - x)⁻¹ ≤ 1 + 2 * x := by
        rw [inv_le_comm₀ (by linarith) (by linarith)]
        rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
        nlinarith
    _ ≤ Real.exp (2 * x) := by linarith

/-- `|g(ψ)|^{L−1} ≥ e^{−π² D₀²}` for `|ψ| ≤ D₀/√L`, `L ≥ 2π²D₀²` -/
lemma norm_g_pow_lower (q ψ D0 : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L : ℕ) (hL : 1 ≤ L)
    (hψ : |ψ| ≤ D0 / √L) (hLD : 2 * π ^ 2 * D0 ^ 2 ≤ L) :
    Real.exp (-(π ^ 2 * D0 ^ 2)) ≤ ‖g q ψ‖ ^ (L - 1) := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hψ2 : ψ ^ 2 ≤ D0 ^ 2 / L := by
    have h0 : 0 ≤ D0 / √L := le_trans (abs_nonneg ψ) hψ
    have := pow_le_pow_left₀ (abs_nonneg ψ) hψ 2
    rw [sq_abs, div_pow, Real.sq_sqrt hL'.le] at this
    exact this
  set x := π ^ 2 * ψ ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hxL : x * L ≤ π ^ 2 * D0 ^ 2 := by
    simp only [x]
    have := mul_le_mul_of_nonneg_left hψ2 (by positivity : (0 : ℝ) ≤ π ^ 2)
    rw [mul_div_assoc', le_div_iff₀ hL'] at this; linarith
  have hx : x ≤ 1 / 2 := by
    have : x * L ≤ L / 2 := by linarith
    nlinarith
  have hg2 : Real.exp (-(2 * x)) ≤ ‖g q ψ‖ ^ 2 := (one_sub_ge_exp x hx0 hx).trans (normSq_g_lower q ψ hq0 hq1)
  -- raise to the power `L − 1`
  have h1 : Real.exp (-(2 * x)) ^ (L - 1) ≤ (‖g q ψ‖ ^ 2) ^ (L - 1) :=
    pow_le_pow_left₀ (Real.exp_pos _).le hg2 _
  have e1 : Real.exp (-(2 * x)) ^ (L - 1) = Real.exp (((L - 1 : ℕ) : ℝ) * -(2 * x)) := by
    rw [← Real.exp_nat_mul]
  have e2 : (‖g q ψ‖ ^ 2) ^ (L - 1) = (‖g q ψ‖ ^ (L - 1)) ^ 2 := by
    rw [← pow_mul, ← pow_mul, mul_comm]
  rw [e1, e2] at h1
  have h2 : Real.exp (-(2 * (π ^ 2 * D0 ^ 2))) ≤ Real.exp (((L - 1 : ℕ) : ℝ) * -(2 * x)) := by
    apply Real.exp_le_exp.2
    have : ((L - 1 : ℕ) : ℝ) ≤ L := by exact_mod_cast Nat.sub_le L 1
    nlinarith
  have h3 : Real.exp (-(2 * (π ^ 2 * D0 ^ 2))) ≤ (‖g q ψ‖ ^ (L - 1)) ^ 2 := h2.trans h1
  have h4 : Real.exp (-(2 * (π ^ 2 * D0 ^ 2))) = Real.exp (-(π ^ 2 * D0 ^ 2)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4] at h3
  exact (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) two_ne_zero).1 h3

end E5

namespace E5

open Real Finset ArithmeticFunction Complex

lemma norm_wqT (q ψ : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (L n : ℕ) : ‖wqT q ψ L n‖ = wq q L n := by
  unfold wqT; rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (wq_nonneg hq0 hq1 L n)]

/-- the decay `(L+1)^4 γ^{⌊√L⌋} ≤ C_d L^{−A}` -/
lemma decay_LA (A : ℝ) (hA : 0 < A) (Cd : ℝ) (hCd : ∀ s : ℕ, ((s : ℝ) + 1) ^ (2 * ⌈A⌉₊ + 8) * γ3p ^ s ≤ Cd)
    (L : ℕ) (hL : 1 ≤ L) : ((L : ℝ) + 1) ^ 4 * γ3p ^ Nat.sqrt L ≤ Cd * (L : ℝ) ^ (-A) := by
  set s := Nat.sqrt L
  set k := ⌈A⌉₊
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLs : (L : ℝ) + 1 ≤ ((s : ℝ) + 1) ^ 2 := by
    have := Nat.lt_succ_sqrt L
    have : L + 1 ≤ (s + 1) * (s + 1) := this
    have : ((L + 1 : ℕ) : ℝ) ≤ (((s + 1) * (s + 1) : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; nlinarith
  have hAk : (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ k := by
    calc (L : ℝ) ^ A ≤ ((L : ℝ) + 1) ^ A := Real.rpow_le_rpow (by linarith) (by linarith) hA.le
      _ ≤ ((L : ℝ) + 1) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil A)
      _ = ((L : ℝ) + 1) ^ k := Real.rpow_natCast _ _
  have hγ := γ3_posp
  have hkey : (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ3p ^ s) ≤ Cd := by
    calc (L : ℝ) ^ A * (((L : ℝ) + 1) ^ 4 * γ3p ^ s) ≤ ((L : ℝ) + 1) ^ k * (((L : ℝ) + 1) ^ 4 * γ3p ^ s) :=
          mul_le_mul_of_nonneg_right hAk (by positivity)
      _ = ((L : ℝ) + 1) ^ (k + 4) * γ3p ^ s := by ring
      _ ≤ (((s : ℝ) + 1) ^ 2) ^ (k + 4) * γ3p ^ s :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hLs _) (by positivity)
      _ = ((s : ℝ) + 1) ^ (2 * k + 8) * γ3p ^ s := by rw [← pow_mul]; ring_nf
      _ ≤ Cd := hCd s
  have hLA' : (L : ℝ) ^ (-A) = 1 / (L : ℝ) ^ A := by rw [Real.rpow_neg (by linarith), one_div]
  rw [hLA', ← div_eq_mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
  linarith

/-- the prime powers, in the shape `2·2^L (L+1)^4 γ^{⌊√L⌋}` -/
lemma PPs_shape (q : ℝ) (hlo : 1 - Q3 ≤ q) (hhi : q ≤ Q3) (L : ℕ) :
    PPs q L ≤ 2 * 2 ^ L * ((L : ℝ) + 1) ^ 4 * γ3p ^ Nat.sqrt L := by
  obtain ⟨-, hP1⟩ := PPs_bound (q := q) (q₁ := Q3) (by simp only [Q3]; norm_num) (by simp only [Q3]; norm_num)
    hlo hhi L
  set s := Nat.sqrt L
  have hN : (0 : ℝ) < 2 ^ L := by positivity
  refine hP1.trans ?_
  have hsq : √((2 : ℝ) ^ L) = (√2) ^ L := by
    rw [show (2 : ℝ) ^ L = ((√2) ^ L) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (by norm_num)],
      Real.sqrt_sq (by positivity)]
  have h1 : 1 ≤ √((2 : ℝ) ^ L) := by rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  have h2 : √((2 : ℝ) ^ L) * (2 * Q3) ^ L = 2 ^ L * ρ33p ^ L := by
    rw [hsq, ← mul_pow, ← mul_pow]; congr 1; simp only [ρ33p]; ring
  have h3 : ρ33p ^ L ≤ γ3p ^ s :=
    (pow_le_pow_of_le_one ρ33_posp.le ρ33_ltp.le (Nat.sqrt_le_self L)).trans (pow_le_pow_left₀ ρ33_posp.le le_γ33p s)
  have h4 : ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) ^ 4 := by
    have : (L : ℝ) ≤ ((L : ℝ) + 1) ^ 3 := by
      calc (L : ℝ) ≤ (L : ℝ) + 1 := by linarith
        _ = ((L : ℝ) + 1) ^ 1 := (pow_one _).symm
        _ ≤ ((L : ℝ) + 1) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    calc ((L : ℝ) + 1) * L ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ 3 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hq1p : 0 ≤ (2 * Q3) ^ L := by simp only [Q3]; positivity
  calc (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * (2 * Q3) ^ L
      ≤ (2 * √((2 : ℝ) ^ L)) * (((L : ℝ) + 1) * L) * (2 * Q3) ^ L := by
        rw [mul_assoc (√((2 : ℝ) ^ L) + 1)]
        apply mul_le_mul_of_nonneg_right _ hq1p
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 2 * (((L : ℝ) + 1) * L) * (√((2 : ℝ) ^ L) * (2 * Q3) ^ L) := by ring
    _ = 2 * (((L : ℝ) + 1) * L) * (2 ^ L * ρ33p ^ L) := by rw [h2]
    _ ≤ 2 * (((L : ℝ) + 1) ^ 4) * (2 ^ L * γ3p ^ s) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left h4 (by norm_num))
          (mul_le_mul_of_nonneg_left h3 hN.le) (by have := ρ33_posp; positivity) (by positivity)
    _ = _ := by ring

end E5

namespace E5

open Real Finset ArithmeticFunction Complex

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.14, version A‴, for complex tilts** `z = ρ e^{iφ}`, `ρ/(1+ρ) ∈ [0.4159, 0.5841]`,
`|φ| ≤ C₀/√L` (all large `L`), modulo Lemma 6.13 (character form). -/
theorem thm_A3c_of_restricted (hG : LemmaGcharRestricted) : TiltPNTc (4159 / 10000) (5841 / 10000) := by
  intro A hA C₀ hC₀
  set D0 := C₀ / (2 * π)
  have hD0 : 0 < D0 := by positivity
  obtain ⟨C1, hC1, L1, hW⟩ := weighted_pnt3T hG D0 hD0
  obtain ⟨Cd, hCd⟩ := poly_geom_bdd γ3p γ3_posp γ3_ltp (2 * ⌈A⌉₊ + 8)
  have hCd0 : 0 ≤ Cd := le_trans (by have := γ3_posp; positivity) (hCd 0)
  set E0 := Real.exp (-(π ^ 2 * D0 ^ 2))
  have hE0 : 0 < E0 := Real.exp_pos _
  have hQ : 0 < 1 - Q3 := by simp only [Q3]; norm_num
  refine ⟨(C1 + 2) / (2 * (1 - Q3) * E0) * Cd, max L1 (max 40 ⌈2 * π ^ 2 * D0 ^ 2⌉₊),
    fun L hL ρ hρ hlo hhi φ hφ => ?_⟩
  have hL1 : L1 ≤ L := le_trans (le_max_left _ _) hL
  have hL40 : 40 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hLD : 2 * π ^ 2 * D0 ^ 2 ≤ L := by
    have := Nat.le_ceil (2 * π ^ 2 * D0 ^ 2)
    have : ((⌈2 * π ^ 2 * D0 ^ 2⌉₊ : ℕ) : ℝ) ≤ L := by
      exact_mod_cast le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hL)
    linarith
  set q := ρ / (1 + ρ) with hqdef
  set ψ := φ / (2 * π)
  set z : ℂ := (ρ : ℂ) * cexp ((φ : ℂ) * I)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hqlo : 1 - Q3 ≤ q := by simp only [Q3]; linarith
  have hqhi : q ≤ Q3 := by simp only [Q3]; linarith
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hψ : |ψ| ≤ D0 / √L := by
    simp only [ψ, D0]
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * π), div_le_iff₀ (by positivity)]
    calc |φ| ≤ C₀ / √L := hφ
      _ = C₀ / (2 * π) / √L * (2 * π) := by field_simp
  have hw := hW L hL1 q hqlo hqhi ψ hψ
  -- the identities
  set c : ℝ := 2 ^ L / (1 + ρ) ^ L
  have hc : 0 < c := by positivity
  have hgψ : g q ψ = (1 + z) / (1 + ρ) := g_tilt ρ φ hρ
  have hgl := norm_g_pow_lower q ψ D0 hq0 hq1 L (by omega) hψ hLD
  have hgne : g q ψ ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_pow (by omega)] at hgl
    linarith
  have h1z : (1 : ℂ) + z ≠ 0 := by
    intro h0; apply hgne; rw [hgψ, h0, zero_div]
  have h1ρ : (1 : ℂ) + ρ ≠ 0 := by exact_mod_cast (by linarith : (1 : ℝ) + ρ ≠ 0)
  have hmain : (2 : ℂ) ^ L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1)) = (c : ℂ) * mainTC L z := by
    rw [hgψ, ee_tilt]
    unfold mainTC
    simp only [c, q]
    have hL' : (1 + z) ^ L = (1 + z) * (1 + z) ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    have hρL : ((1 : ℂ) + ρ) ^ L = (1 + ρ) * (1 + ρ) ^ (L - 1) := by rw [← pow_succ']; congr 1; omega
    push_cast
    rw [hL', hρL, div_pow]
    field_simp
    all_goals (try rfl)
  have hsplitW : ∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n =
      (c : ℂ) * (tiltSumC L z + ∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime),
        ((vonMangoldt n : ℝ) : ℂ) * z ^ s2 n) := by
    have e : ∀ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n =
        (c : ℂ) * (((vonMangoldt n : ℝ) : ℂ) * z ^ s2 n) := by
      intro n hn
      rw [wqT_tilt ρ φ hρ L n (mem_range.1 hn)]; ring
    rw [sum_congr rfl e, ← mul_sum, ← sum_filter_add_sum_filter_not (range (2 ^ L)) Nat.Prime]
    congr 2
    unfold tiltSumC primesBelow
    apply sum_congr rfl; intro p hp
    rw [mem_filter] at hp
    rw [vonMangoldt_apply_prime hp.2]
  set PPc := ∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime), ((vonMangoldt n : ℝ) : ℂ) * z ^ s2 n
  have hPPc : c * ‖PPc‖ ≤ PPs q L := by
    unfold PPs
    rw [← mul_le_mul_iff_of_pos_left (show (0 : ℝ) < 1 by norm_num), one_mul, one_mul]
    calc c * ‖PPc‖ = ‖(c : ℂ) * PPc‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
      _ = ‖∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n‖ := by
          congr 1
          rw [mul_sum]
          apply sum_congr rfl; intro n hn
          rw [wqT_tilt ρ φ hρ L n (mem_range.1 (mem_filter.1 hn).1)]; ring
      _ ≤ ∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime), ‖((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n‖ :=
          norm_sum_le _ _
      _ = _ := by
          apply sum_congr rfl; intro n _
          rw [norm_mul, norm_wqT q ψ hq0 hq1, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg vonMangoldt_nonneg]
  have hPP := PPs_shape q hqlo hqhi L
  set X := ((L : ℝ) + 1) ^ 4 * γ3p ^ Nat.sqrt L
  have hX0 : 0 ≤ X := by have := γ3_posp; positivity
  -- `c ‖T − M‖ ≤ (C1 + 2) 2^L X`
  have hdiff : c * ‖tiltSumC L z - mainTC L z‖ ≤ (C1 + 2) * 2 ^ L * X := by
    have e : (c : ℂ) * (tiltSumC L z - mainTC L z) =
        (∑ n ∈ range (2 ^ L), ((vonMangoldt n : ℝ) : ℂ) * wqT q ψ L n -
          (2 : ℂ) ^ L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1))) - (c : ℂ) * PPc := by
      rw [hsplitW, hmain]; ring
    have h1 : c * ‖tiltSumC L z - mainTC L z‖ = ‖(c : ℂ) * (tiltSumC L z - mainTC L z)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [h1, e]
    refine (norm_sub_le _ _).trans ?_
    have h2 : ‖(c : ℂ) * PPc‖ = c * ‖PPc‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [h2]
    have := hw
    nlinarith
  -- `c ‖M‖ ≥ 2^L · 2(1 − Q3) E0`
  have hM : 2 ^ L * (2 * (1 - Q3) * E0) ≤ c * ‖mainTC L z‖ := by
    have h1 : c * ‖mainTC L z‖ = ‖(2 : ℂ) ^ L * ((2 * q : ℝ) * ee ψ * g q ψ ^ (L - 1))‖ := by
      rw [hmain, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc]
    rw [h1, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_ee, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * q), mul_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact mul_le_mul (by linarith) hgl hE0.le (by positivity)
  -- conclude
  have hdec := decay_LA A hA Cd hCd L (by omega)
  have hMpos : 0 < ‖mainTC L z‖ := by
    have : 0 < 2 ^ L * (2 * (1 - Q3) * E0) := by positivity
    have := lt_of_lt_of_le this hM
    by_contra h0; push Not at h0
    have : c * ‖mainTC L z‖ ≤ 0 := by nlinarith [norm_nonneg (mainTC L z)]
    linarith
  have hfin : ‖tiltSumC L z - mainTC L z‖ ≤ (C1 + 2) / (2 * (1 - Q3) * E0) * X * ‖mainTC L z‖ := by
    have hK : 0 < 2 * (1 - Q3) * E0 := by positivity
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hK]
    have h2L : (0 : ℝ) < 2 ^ L := by positivity
    -- multiply the two estimates
    have hA1 : c * ‖tiltSumC L z - mainTC L z‖ * (2 ^ L * (2 * (1 - Q3) * E0)) ≤
        (C1 + 2) * 2 ^ L * X * (c * ‖mainTC L z‖) :=
      mul_le_mul hdiff hM (by positivity) (by positivity)
    have : c * 2 ^ L * (‖tiltSumC L z - mainTC L z‖ * (2 * (1 - Q3) * E0)) ≤
        c * 2 ^ L * ((C1 + 2) * X * ‖mainTC L z‖) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  refine hfin.trans ?_
  have : (C1 + 2) / (2 * (1 - Q3) * E0) * X ≤ (C1 + 2) / (2 * (1 - Q3) * E0) * Cd * (L : ℝ) ^ (-A) := by
    have h := mul_le_mul_of_nonneg_left hdec (show 0 ≤ (C1 + 2) / (2 * (1 - Q3) * E0) by positivity)
    calc (C1 + 2) / (2 * (1 - Q3) * E0) * X ≤ (C1 + 2) / (2 * (1 - Q3) * E0) * (Cd * (L : ℝ) ^ (-A)) := h
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right this (norm_nonneg _)

/-- **Corollary 6.16 (tilted CLT)**, modulo Lemma 6.13 (character form) only. -/
theorem cor_6_16_GRH_of_restricted (hG : LemmaGcharRestricted) (q : ℝ) (hq1 : 416 / 1000 ≤ q) (hq2 : q ≤ 584 / 1000) (a b : ℝ)
    (hab : a ≤ b) :
    Filter.Tendsto (fun L : ℕ => (∑ p ∈ (primesBelow L).filter (fun p => L * q + a * √(L * q * (1 - q)) ≤ (s2 p : ℝ) ∧
        (s2 p : ℝ) ≤ L * q + b * √(L * q * (1 - q))), Real.log p * (q / (1 - q)) ^ s2 p) / mainT L (q / (1 - q)))
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Icc a b)).toReal)) :=
  cor_6_16 (thm_A3c_of_restricted hG) q hq1 hq2 a b hab

/-- Compatibility with the original unrestricted hypothesis. -/
theorem thm_A3c (hG : LemmaGchar) : TiltPNTc (4159 / 10000) (5841 / 10000) :=
  thm_A3c_of_restricted (lemmaGchar_to_restricted hG)

/-- Compatibility with the original unrestricted hypothesis. -/
theorem cor_6_16_GRH (hG : LemmaGchar) (q : ℝ) (hq1 : 416 / 1000 ≤ q) (hq2 : q ≤ 584 / 1000) (a b : ℝ)
    (hab : a ≤ b) :
    Filter.Tendsto (fun L : ℕ => (∑ p ∈ (primesBelow L).filter (fun p => L * q + a * √(L * q * (1 - q)) ≤ (s2 p : ℝ) ∧
        (s2 p : ℝ) ≤ L * q + b * √(L * q * (1 - q))), Real.log p * (q / (1 - q)) ^ s2 p) / mainT L (q / (1 - q)))
      Filter.atTop (nhds ((ProbabilityTheory.gaussianReal 0 1 (Set.Icc a b)).toReal)) :=
  cor_6_16_GRH_of_restricted (lemmaGchar_to_restricted hG) q hq1 hq2 a b hab

end E5
