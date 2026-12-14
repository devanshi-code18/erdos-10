import DyadicGRH.TwistAbel
import DyadicGRH.ZeroData
import DyadicGRH.Magnitude
import DyadicGRH.ZeroSum

/-!
# Nonprincipal characters: `NonprincipalTwistBound` from GRH

For `χ ≠ 1 mod q`, `Y ≥ 2` and every real `β`, Abel summation against the explicit formula at one
height `T ∈ [Y³, Y³ + 1]` gives
`Σ_{m ≤ Y} Λ(m)χ(m)e(mβ) = e(Yβ)R(Y) − e(2β)Z(2) − Σ_ρ m_ρ J_ρ − 2πiβ ∫_2^Y e(tβ)R(t) dt`,
`|R| ≪ Y^{1/10} log²(qY)`. The zero integrals `J_ρ` are bounded by `zeroIntegral_bound` and summed
over unit windows of zeros.
-/

namespace DyadicGRH

open Complex Finset MeasureTheory

noncomputable section

/-! ### Logarithms against `ℓ = log(qY)` -/

lemma log_two_pos' : 0 < Real.log 2 := Real.log_pos (by norm_num)

lemma ell_ge {q Y : ℝ} (hq : 1 ≤ q) (hY : 2 ≤ Y) : Real.log 2 ≤ Real.log (q * Y) :=
  Real.log_le_log (by norm_num) (by nlinarith)

lemma log_le_ell {q Y x : ℝ} (hq : 1 ≤ q) (hY : 2 ≤ Y) (j k : ℕ) (hk : 1 ≤ k)
    (hx0 : 0 < x) (hx : x ≤ 2 ^ j * q * Y ^ k) :
    Real.log x ≤ ((j : ℝ) + k) * Real.log (q * Y) := by
  have hl2 := log_two_pos'
  have hℓ := ell_ge hq hY
  have hq0 : 0 < q := by linarith
  have hY0 : 0 < Y := by linarith
  have h1 : Real.log x ≤ j * Real.log 2 + Real.log q + k * Real.log Y := by
    calc Real.log x ≤ Real.log (2 ^ j * q * Y ^ k) := Real.log_le_log hx0 hx
      _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hq0.ne',
          Real.log_pow, Real.log_pow]
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlY : 0 ≤ Real.log Y := Real.log_nonneg (by linarith)
  have hℓe : Real.log (q * Y) = Real.log q + Real.log Y := Real.log_mul hq0.ne' hY0.ne'
  have hj : (0 : ℝ) ≤ j := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : j * Real.log 2 ≤ j * Real.log (q * Y) := mul_le_mul_of_nonneg_left hℓ hj
  have h3 : Real.log q + k * Real.log Y ≤ k * Real.log (q * Y) := by rw [hℓe]; nlinarith
  rw [add_mul]; linarith

/-! ### Window sums over zeros -/

/-- **Weighted finite-fiber zero sum.** If `f(s) ≤ v(n) m(s)` whenever `|Im s| ≥ n`, then
`Σ_{|Im s| ≤ T} f ≤ 4 C log(Q(T+2)) Σ_{n ≤ ⌈T⌉} v(n)`. -/
theorem strip_weight_bound (Z : Set ℂ) (m : ℂ → ℝ) (hm : ∀ s, 0 ≤ m s) (C Q : ℝ) (hC0 : 0 ≤ C)
    (hQ : 1 ≤ Q)
    (hloc : ∀ t : ℝ, ∃ S : Finset ℂ, (↑S : Set ℂ) = strip Z t (t + 1) ∧
      (∑ s ∈ S, m s) ≤ C * Real.log (Q * (|t| + 2)))
    (T : ℝ) (hT : 2 ≤ T) (f : ℂ → ℝ) (hf0 : ∀ s, 0 ≤ f s) (v : ℕ → ℝ) (hv0 : ∀ n, 0 ≤ v n)
    (hfv : ∀ s ∈ Z, ∀ n : ℕ, (n : ℝ) ≤ |s.im| → f s ≤ v n * m s) :
    ∃ S : Finset ℂ, (↑S : Set ℂ) = strip Z (-T) T ∧
      (∑ s ∈ S, f s) ≤ 4 * C * Real.log (Q * (T + 2)) * ∑ n ∈ range (⌈T⌉₊ + 1), v n := by
  classical
  choose F hF hFsum using hloc
  have memF : ∀ (t : ℝ) (s : ℂ), s ∈ F t ↔ (s ∈ Z ∧ t ≤ s.im ∧ s.im ≤ t + 1) := by
    intro t s; rw [← Finset.mem_coe, hF t]; rfl
  set L : ℝ := Real.log (Q * (T + 2)) with hL
  set M : ℕ := ⌈T⌉₊ + 1 with hM
  have hT0 : (0 : ℝ) ≤ T := by linarith
  set P : ℕ → Finset ℂ := fun n => F (n : ℝ) ∪ F (-((n : ℝ) + 1)) with hP
  refine ⟨((range M).biUnion P).filter (fun s => -T ≤ s.im ∧ s.im ≤ T), ?_, ?_⟩
  · ext s
    simp only [Finset.coe_filter, Finset.mem_biUnion, Finset.mem_range, hP, Finset.mem_union,
      memF, strip, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨n, -, (⟨hz, -, -⟩ | ⟨hz, -, -⟩)⟩, h1, h2⟩ <;> exact ⟨hz, h1, h2⟩
    · rintro ⟨hz, h1, h2⟩
      refine ⟨?_, h1, h2⟩
      rcases le_or_gt 0 s.im with h0 | h0
      · refine ⟨⌊s.im⌋₊, ?_, Or.inl ⟨hz, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩⟩
        have a := Nat.floor_le_floor (a := s.im) (b := T) h2
        have b := Nat.floor_le_ceil T
        omega
      · have hn0 : 0 ≤ -s.im := by linarith
        refine ⟨⌊-s.im⌋₊, ?_, Or.inr ⟨hz, ?_, ?_⟩⟩
        · have a := Nat.floor_le_floor (a := -s.im) (b := T) (by linarith)
          have b := Nat.floor_le_ceil T
          omega
        · have := Nat.lt_floor_add_one (-s.im); linarith
        · have := Nat.floor_le hn0; linarith
  · have hceil : (⌈T⌉₊ : ℝ) < T + 1 := Nat.ceil_lt_add_one hT0
    have hcount : ∀ n ∈ range M, ∑ s ∈ P n, m s ≤ 4 * C * L := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hn' : (n : ℝ) ≤ ⌈T⌉₊ := by exact_mod_cast (show n ≤ ⌈T⌉₊ by omega)
      have hu := Finset.sum_union_inter (s₁ := F (n : ℝ)) (s₂ := F (-((n : ℝ) + 1))) (f := m)
      have hi : 0 ≤ ∑ s ∈ F (n : ℝ) ∩ F (-((n : ℝ) + 1)), m s :=
        Finset.sum_nonneg (fun s _ => hm s)
      have h1 : C * Real.log (Q * (|(n : ℝ)| + 2)) ≤ C * (2 * L) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply logScale_le_two_mul Q hQ T _ hT
        rw [abs_of_nonneg (by positivity)]; linarith
      have h2 : C * Real.log (Q * (|-((n : ℝ) + 1)| + 2)) ≤ C * (2 * L) := by
        apply mul_le_mul_of_nonneg_left _ hC0
        apply logScale_le_two_mul Q hQ T _ hT
        rw [abs_neg, abs_of_nonneg (by positivity)]; linarith
      have := hFsum (n : ℝ)
      have := hFsum (-((n : ℝ) + 1))
      simp only [hP]
      linarith
    have hweight : ∀ n ∈ range M, ∑ s ∈ P n, f s ≤ v n * (4 * C * L) := by
      intro n hn
      have hpt : ∀ s ∈ P n, f s ≤ v n * m s := by
        intro s hs
        simp only [hP, Finset.mem_union, memF] at hs
        have hz : s ∈ Z := by rcases hs with h | h <;> exact h.1
        have him : (n : ℝ) ≤ |s.im| := by
          rcases hs with ⟨-, h1, -⟩ | ⟨-, -, h2⟩
          · exact h1.trans (le_abs_self _)
          · have : (n : ℝ) ≤ -s.im := by linarith
            exact this.trans (neg_le_abs _)
        exact hfv s hz n him
      calc ∑ s ∈ P n, f s ≤ ∑ s ∈ P n, v n * m s := Finset.sum_le_sum hpt
        _ = v n * ∑ s ∈ P n, m s := by rw [Finset.mul_sum]
        _ ≤ v n * (4 * C * L) := mul_le_mul_of_nonneg_left (hcount n hn) (hv0 n)
    calc ∑ s ∈ ((range M).biUnion P).filter (fun s => -T ≤ s.im ∧ s.im ≤ T), f s
        ≤ ∑ s ∈ (range M).biUnion P, f s :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun s _ _ => hf0 s)
      _ ≤ ∑ n ∈ range M, ∑ s ∈ P n, f s := sum_biUnion_le_of_nonneg _ _ _ hf0
      _ ≤ ∑ n ∈ range M, v n * (4 * C * L) := Finset.sum_le_sum hweight
      _ = 4 * C * L * ∑ n ∈ range M, v n := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => by ring

lemma sum_inv_sqrt_le (K : ℕ) : ∑ n ∈ range K, 1 / Real.sqrt ((n : ℝ) + 1) ≤ 2 * Real.sqrt K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK : (0 : ℝ) ≤ K := by positivity
    have ha : 0 < Real.sqrt ((K : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hb : Real.sqrt (K : ℝ) ≤ Real.sqrt ((K : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt ((K : ℝ) + 1) * Real.sqrt ((K : ℝ) + 1) = (K : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hsq' : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hK
    have key : 1 / Real.sqrt ((K : ℝ) + 1) ≤ 2 * Real.sqrt ((K : ℝ) + 1) - 2 * Real.sqrt K := by
      rw [div_le_iff₀ ha]
      nlinarith [Real.sqrt_nonneg (K : ℝ)]
    push_cast
    linarith

/-! ### The explicit-formula error -/

lemma Icc_zero_eq_range' (n : ℕ) : Finset.Icc 0 n = Finset.range (n + 1) := by
  ext k; simp [Nat.lt_succ_iff]

lemma norm_signedPhase (x : ℝ) : ‖signedPhase x‖ = 1 := by
  unfold signedPhase
  rw [show (2 * (Real.pi : ℂ) * I * (x : ℂ)) = ((2 * Real.pi * x : ℝ) : ℂ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

set_option maxHeartbeats 1600000 in
lemma err_bound {q Y t T MH LV cH cV : ℝ} (hq : 1 ≤ q) (hY : 2 ≤ Y) (ht2 : 2 ≤ t) (htY : t ≤ Y)
    (hT1 : Y ^ 3 ≤ T) (hT2 : T ≤ Y ^ 3 + 1) (hMH0 : 0 ≤ MH) (hLV0 : 0 ≤ LV)
    (hMH : MH ≤ cH * Real.log (q * Y) ^ 2) (hLV : LV ≤ cV * Real.log (q * Y)) :
    (E4RH.KΛ * t ^ 2 * (t + 1) / (Real.pi * T) +
        2 * Real.log (t + 1) * (1 + 4 * Real.log (T + 1) / Real.pi)) +
        1 / (2 * Real.pi) * (2 * ((19 / 10) * (MH * t ^ 2 / T)) +
          LV * t ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) ≤
      (8 * E4RH.KΛ / Real.pi + 8 + 64 / Real.pi + cH / Real.pi + 8 * cV / Real.pi) *
        (Y ^ (1 / 10 : ℝ) * Real.log (q * Y) ^ 2) := by
  set ℓ := Real.log (q * Y) with hℓdef
  have hl2 := Real.log_two_gt_d9
  have hℓ : 1 / 2 ≤ ℓ := by have := ell_ge hq hY; linarith
  have hℓ2 : 1 / 4 ≤ ℓ ^ 2 := by nlinarith
  have hpi := Real.pi_pos
  have hY0 : 0 < Y := by linarith
  have hY3 : 8 ≤ Y ^ 3 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3
  have hT0 : 0 < T := by linarith
  have ht0 : 0 < t := by linarith
  have hYp : 1 ≤ Y ^ (1 / 10 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hK := E4RH.KΛ_nonneg
  have hcH : 0 ≤ cH := by
    by_contra h; push_neg at h; nlinarith
  have hcV : 0 ≤ cV := by
    by_contra h; push_neg at h; nlinarith
  -- the four terms
  have h1 : E4RH.KΛ * t ^ 2 * (t + 1) / (Real.pi * T) ≤ 8 * E4RH.KΛ / Real.pi * ℓ ^ 2 := by
    have ht3 : t ^ 2 * (t + 1) ≤ 2 * T := by
      have : t ^ 2 * (t + 1) ≤ Y ^ 2 * (Y + 1) := by
        have := pow_le_pow_left₀ ht0.le htY 2
        exact mul_le_mul this (by linarith) (by linarith) (by positivity)
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have e : 8 * E4RH.KΛ / Real.pi * ℓ ^ 2 * (Real.pi * T) = 8 * E4RH.KΛ * ℓ ^ 2 * T := by
      field_simp
    rw [e]
    calc E4RH.KΛ * t ^ 2 * (t + 1) = E4RH.KΛ * (t ^ 2 * (t + 1)) := by ring
      _ ≤ E4RH.KΛ * (2 * T) := mul_le_mul_of_nonneg_left ht3 hK
      _ ≤ 8 * E4RH.KΛ * ℓ ^ 2 * T := by nlinarith [mul_nonneg hK hT0.le]
  have hlt : Real.log (t + 1) ≤ 2 * ℓ := by
    have := log_le_ell hq hY 1 1 le_rfl (by linarith) (show t + 1 ≤ 2 ^ 1 * q * Y ^ 1 by nlinarith)
    norm_num at this; linarith
  have hlT : Real.log (T + 1) ≤ 4 * ℓ := by
    have := log_le_ell hq hY 1 3 (by norm_num) (by linarith)
      (show T + 1 ≤ 2 ^ 1 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hlt0 : 0 ≤ Real.log (t + 1) := Real.log_nonneg (by linarith)
  have hlT0 : 0 ≤ Real.log (T + 1) := Real.log_nonneg (by linarith)
  have h2 : 2 * Real.log (t + 1) * (1 + 4 * Real.log (T + 1) / Real.pi) ≤ (8 + 64 / Real.pi) * ℓ ^ 2 := by
    have e1 : 1 + 4 * Real.log (T + 1) / Real.pi ≤ 2 * ℓ + 16 * ℓ / Real.pi := by
      have : 4 * Real.log (T + 1) / Real.pi ≤ 16 * ℓ / Real.pi :=
        div_le_div_of_nonneg_right (by linarith) hpi.le
      linarith
    have e0 : 0 ≤ 1 + 4 * Real.log (T + 1) / Real.pi := by positivity
    calc 2 * Real.log (t + 1) * (1 + 4 * Real.log (T + 1) / Real.pi)
        ≤ 2 * (2 * ℓ) * (2 * ℓ + 16 * ℓ / Real.pi) := by
          apply mul_le_mul (by linarith) e1 e0 (by linarith)
      _ = (8 + 64 / Real.pi) * ℓ ^ 2 := by ring
  have h3 : 1 / (2 * Real.pi) * (2 * ((19 / 10) * (MH * t ^ 2 / T))) ≤ cH / Real.pi * ℓ ^ 2 := by
    have ht2T : t ^ 2 / T ≤ 1 / 2 := by
      rw [div_le_iff₀ hT0]
      have : t ^ 2 ≤ Y ^ 2 := pow_le_pow_left₀ ht0.le htY 2
      nlinarith
    have hm : MH * t ^ 2 / T ≤ MH / 2 := by
      rw [mul_div_assoc]; nlinarith
    have e : 1 / (2 * Real.pi) * (2 * ((19 / 10) * (MH * t ^ 2 / T))) =
        (19 / 10) * (MH * t ^ 2 / T) / Real.pi := by field_simp
    rw [e, div_le_iff₀ hpi]
    have e2 : cH / Real.pi * ℓ ^ 2 * Real.pi = cH * ℓ ^ 2 := by field_simp
    rw [e2]
    nlinarith
  have hl20 : Real.log (2 * (T / (1 / 10)) + 1) ≤ 8 * ℓ := by
    have := log_le_ell hq hY 5 3 (by norm_num) (by positivity)
      (show 2 * (T / (1 / 10)) + 1 ≤ 2 ^ 5 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hl200 : 0 ≤ Real.log (2 * (T / (1 / 10)) + 1) := Real.log_nonneg (by nlinarith)
  have htp : t ^ (1 / 10 : ℝ) ≤ Y ^ (1 / 10 : ℝ) := Real.rpow_le_rpow ht0.le htY (by norm_num)
  have htp0 : 0 ≤ t ^ (1 / 10 : ℝ) := Real.rpow_nonneg ht0.le _
  have h4 : 1 / (2 * Real.pi) * (LV * t ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) ≤
      8 * cV / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) := by
    have hA : LV * t ^ (1 / 10 : ℝ) ≤ cV * ℓ * Y ^ (1 / 10 : ℝ) :=
      mul_le_mul hLV htp htp0 (mul_nonneg hcV (by linarith))
    have hB : LV * t ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1)) ≤
        cV * ℓ * Y ^ (1 / 10 : ℝ) * (2 * (8 * ℓ)) :=
      mul_le_mul hA (by linarith) (by linarith)
        (mul_nonneg (mul_nonneg hcV (by linarith)) (Real.rpow_nonneg hY0.le _))
    calc 1 / (2 * Real.pi) * (LV * t ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1)))
        ≤ 1 / (2 * Real.pi) * (cV * ℓ * Y ^ (1 / 10 : ℝ) * (2 * (8 * ℓ))) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = 8 * cV / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) := by field_simp
  have hYℓ : ℓ ^ 2 ≤ Y ^ (1 / 10 : ℝ) * ℓ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hYp
  have g1 : 8 * E4RH.KΛ / Real.pi * ℓ ^ 2 ≤ 8 * E4RH.KΛ / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left hYℓ (by positivity)
  have g2 : (8 + 64 / Real.pi) * ℓ ^ 2 ≤ (8 + 64 / Real.pi) * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left hYℓ (by positivity)
  have g3 : cH / Real.pi * ℓ ^ 2 ≤ cH / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) :=
    mul_le_mul_of_nonneg_left hYℓ (by positivity)
  have e : (8 * E4RH.KΛ / Real.pi + 8 + 64 / Real.pi + cH / Real.pi + 8 * cV / Real.pi) *
      (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) = 8 * E4RH.KΛ / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) +
        (8 + 64 / Real.pi) * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) + cH / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) +
        8 * cV / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) := by ring
  have h34 : 1 / (2 * Real.pi) * (2 * ((19 / 10) * (MH * t ^ 2 / T)) +
      LV * t ^ (1 / 10 : ℝ) * (2 * Real.log (2 * (T / (1 / 10)) + 1))) ≤
      cH / Real.pi * ℓ ^ 2 + 8 * cV / Real.pi * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) := by
    rw [mul_add]; linarith
  rw [e]
  linarith

/-! ### Zero data for one character at one scale -/

/-- `M ≤ cM ℓ` -/
def cM : ℝ := 78 / Real.log (4 / 3)
/-- `M_H ≤ cH ℓ²` -/
def cH : ℝ := 2 * cM * (cM + 2) + 26 * KLd
/-- `L_V ≤ cV ℓ` -/
def cV : ℝ := 65 / Real.log (4 / 3) + 13 * KLd
/-- `|R| ≤ KE Y^{1/10} ℓ²` -/
def KE : ℝ := 8 * E4RH.KΛ / Real.pi + 8 + 64 / Real.pi + cH / Real.pi + 8 * cV / Real.pi
/-- the `Z(2)` constant -/
def KZ : ℝ := 2016 / Real.log (4 / 3)
/-- the zero-integral constant -/
def KJ : ℝ := 215040 / Real.log (4 / 3)

lemma l43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
lemma cM_nonneg : 0 ≤ cM := div_nonneg (by norm_num) l43_pos.le
lemma cH_nonneg : 0 ≤ cH := by
  unfold cH; have := cM_nonneg; have := KLd_pos; positivity
lemma cV_nonneg : 0 ≤ cV := by
  unfold cV; have := l43_pos; have := KLd_pos; positivity
lemma KE_nonneg : 0 ≤ KE := by
  unfold KE; have := E4RH.KΛ_nonneg; have := cH_nonneg; have := cV_nonneg; have := Real.pi_pos
  positivity
lemma KZ_pos : 0 < KZ := div_pos (by norm_num) l43_pos
lemma KJ_pos : 0 < KJ := div_pos (by norm_num) l43_pos

lemma pow3_ge {Y : ℝ} (hY : 2 ≤ Y) : 8 ≤ Y ^ 3 := by
  calc (8 : ℝ) = 2 ^ 3 := by norm_num
    _ ≤ Y ^ 3 := pow_le_pow_left₀ (by norm_num) hY 3

set_option maxHeartbeats 1600000 in
/-- the horizontal and left-edge bounds at the height `T` -/
lemma edge_constants {q Y T : ℝ} (hq : 1 ≤ q) (hY : 2 ≤ Y) (hT1 : Y ^ 3 ≤ T) (hT2 : T ≤ Y ^ 3 + 1) :
    2 * (6 * (Real.log (420 * q * (Y ^ 3 + 5)) / Real.log (4 / 3))) *
        (6 * (Real.log (420 * q * (Y ^ 3 + 5)) / Real.log (4 / 3)) + 1) +
        KLd * Real.log (300 * q * (T + 3)) ≤ cH * Real.log (q * Y) ^ 2 ∧
    5 * (Real.log (420 * q * (T + 4)) / Real.log (4 / 3)) + KLd * Real.log (300 * q * (T + 3)) ≤
      cV * Real.log (q * Y) := by
  set ℓ := Real.log (q * Y) with hℓdef
  have hl2 := Real.log_two_gt_d9
  have hℓ : 1 / 2 ≤ ℓ := by have := ell_ge hq hY; linarith
  have hY3 := pow3_ge hY
  have hq0 : 0 < q := by linarith
  have h43 := l43_pos
  have hK := KLd_pos
  have hA : Real.log (420 * q * (Y ^ 3 + 5)) ≤ 13 * ℓ := by
    have := log_le_ell hq hY 10 3 (by norm_num) (by positivity)
      (show 420 * q * (Y ^ 3 + 5) ≤ 2 ^ 10 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hA0 : 0 ≤ Real.log (420 * q * (Y ^ 3 + 5)) := Real.log_nonneg (by nlinarith)
  have hB : Real.log (300 * q * (T + 3)) ≤ 13 * ℓ := by
    have := log_le_ell hq hY 10 3 (by norm_num) (by nlinarith)
      (show 300 * q * (T + 3) ≤ 2 ^ 10 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hC : Real.log (420 * q * (T + 4)) ≤ 13 * ℓ := by
    have := log_le_ell hq hY 10 3 (by norm_num) (by nlinarith)
      (show 420 * q * (T + 4) ≤ 2 ^ 10 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  set Mv := 6 * (Real.log (420 * q * (Y ^ 3 + 5)) / Real.log (4 / 3)) with hMv
  have hMv0 : 0 ≤ Mv := by positivity
  have hMv1 : Mv ≤ cM * ℓ := by
    rw [hMv, cM, div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right h43]; linarith
  have hcM := cM_nonneg
  constructor
  · have e1 : 2 * Mv * (Mv + 1) ≤ 2 * (cM * ℓ) * (cM * ℓ + 2 * ℓ) := by
      have : Mv + 1 ≤ cM * ℓ + 2 * ℓ := by linarith
      have := mul_le_mul hMv1 this (by linarith) (by positivity)
      nlinarith
    have e2 : KLd * Real.log (300 * q * (T + 3)) ≤ 26 * KLd * ℓ ^ 2 := by
      have h1 : KLd * Real.log (300 * q * (T + 3)) ≤ KLd * (13 * ℓ) := mul_le_mul_of_nonneg_left hB hK.le
      have h2 : 13 * ℓ ≤ 26 * ℓ ^ 2 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 hK.le
      linarith
    have e3 : cH * ℓ ^ 2 = 2 * (cM * ℓ) * (cM * ℓ + 2 * ℓ) + 26 * KLd * ℓ ^ 2 := by unfold cH; ring
    rw [e3]; linarith
  · have e1 : 5 * (Real.log (420 * q * (T + 4)) / Real.log (4 / 3)) ≤ 65 / Real.log (4 / 3) * ℓ := by
      rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right h43]; linarith
    have e2 : KLd * Real.log (300 * q * (T + 3)) ≤ 13 * KLd * ℓ := by
      have := mul_le_mul_of_nonneg_left hB hK.le; linarith
    have e3 : cV * ℓ = 65 / Real.log (4 / 3) * ℓ + 13 * KLd * ℓ := by unfold cV; ring
    rw [e3]; linarith

/-- the window weights for the zero integrals -/
def vW (Y G : ℝ) (n : ℕ) : ℝ :=
  160 * Real.sqrt Y * (1 / ((n : ℝ) + 1) + if (n : ℝ) < G then 1 / Real.sqrt ((n : ℝ) + 1) else 0)

lemma vW_nonneg (Y G : ℝ) (n : ℕ) : 0 ≤ vW Y G n := by
  unfold vW; apply mul_nonneg (by positivity)
  apply add_nonneg (by positivity); split_ifs <;> positivity

lemma zeroIntegral_le_vW {Y β γ : ℝ} (hY : 2 ≤ Y) (n : ℕ) (hn : (n : ℝ) ≤ |γ|) :
    ‖zeroIntegral Y β γ‖ ≤ vW Y (4 * Real.pi * |β| * Y) n := by
  obtain ⟨h1, h2⟩ := zeroIntegral_bound_explicit Y β γ hY
  have hsY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
  have hn0 : (0 : ℝ) ≤ n := by positivity
  unfold vW
  split_ifs with hG
  · refine h1.trans ?_
    have hs : Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (1 + |γ|) := Real.sqrt_le_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have : 160 * Real.sqrt Y / Real.sqrt (1 + |γ|) ≤ 160 * Real.sqrt Y * (1 / Real.sqrt ((n : ℝ) + 1)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) hs0 hs
    have h3 : 0 ≤ 160 * Real.sqrt Y * (1 / ((n : ℝ) + 1)) := by positivity
    rw [mul_add]; linarith
  · push_neg at hG
    refine (h2 (hG.trans hn)).trans ?_
    have : 160 * Real.sqrt Y / (1 + |γ|) ≤ 160 * Real.sqrt Y * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div]; exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    rw [add_zero]; exact this

lemma sum_vW_le {Y β T : ℝ} (hY : 2 ≤ Y) (hT : 2 ≤ T) :
    ∑ n ∈ range (⌈T⌉₊ + 1), vW Y (4 * Real.pi * |β| * Y) n ≤
      160 * Real.sqrt Y * (2 * Real.log (T + 2) + 8 * Real.sqrt (1 + |β| * Y)) := by
  set G := 4 * Real.pi * |β| * Y with hG
  have hT0 : (0 : ℝ) ≤ T := by linarith
  have hG0 : 0 ≤ G := by positivity
  unfold vW
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := sum_inv_succ_le (⌈T⌉₊ + 1)
  have hlogM : Real.log ((⌈T⌉₊ + 1 : ℕ) : ℝ) ≤ Real.log (T + 2) := by
    apply Real.log_le_log (by positivity)
    push_cast; linarith [Nat.ceil_lt_add_one hT0]
  have hl1 := one_le_log_add_two T hT
  have hs : ∑ n ∈ range (⌈T⌉₊ + 1), (if (n : ℝ) < G then 1 / Real.sqrt ((n : ℝ) + 1) else 0) ≤
      8 * Real.sqrt (1 + |β| * Y) := by
    rw [← Finset.sum_filter]
    have hsub : (range (⌈T⌉₊ + 1)).filter (fun n : ℕ => (n : ℝ) < G) ⊆ range ⌈G⌉₊ := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢
      exact Nat.lt_ceil.2 hn.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by positivity)).trans ?_
    refine (sum_inv_sqrt_le _).trans ?_
    have hc : ((⌈G⌉₊ : ℕ) : ℝ) ≤ 16 * (1 + |β| * Y) := by
      have := Nat.ceil_lt_add_one hG0
      have hpi := Real.pi_le_four
      have : G ≤ 16 * (|β| * Y) := by
        rw [hG]; have : 0 ≤ |β| * Y := by positivity
        nlinarith
      linarith
    have : Real.sqrt ((⌈G⌉₊ : ℕ) : ℝ) ≤ 4 * Real.sqrt (1 + |β| * Y) := by
      calc Real.sqrt ((⌈G⌉₊ : ℕ) : ℝ) ≤ Real.sqrt (16 * (1 + |β| * Y)) := Real.sqrt_le_sqrt hc
        _ = 4 * Real.sqrt (1 + |β| * Y) := by
          rw [Real.sqrt_mul (by norm_num)]
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  linarith

set_option maxHeartbeats 1600000 in
/-- **Zero data for one character at one scale.** -/
theorem char_data (hgrh : DirichletLZerosOnLine) (hright : DirichletLNonvanishingRightOfHalf)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (Y : ℝ) (hY : 2 ≤ Y) :
    ∃ T : ℝ, ∃ S : Finset ℂ, (↑S : Set ℂ) = lineZeros χ (-T) T ∧
      (∀ t ∈ Set.Icc 2 Y, ‖psiTwist χ ⌊t⌋₊ + ∑ s ∈ S, E4RH.pk t s * (zeroMult χ s : ℂ)‖ ≤
        KE * (Y ^ (1 / 10 : ℝ) * Real.log (q * Y) ^ 2)) ∧
      (∑ s ∈ S, (zeroMult χ s : ℝ) / ‖s‖) ≤ 1344 / Real.log (4 / 3) * Real.log (q * Y) ^ 2 ∧
      (∀ β : ℝ, ∑ s ∈ S, (zeroMult χ s : ℝ) * ‖zeroIntegral Y β s.im‖ ≤
        KJ * (Real.sqrt Y * Real.sqrt (1 + |β| * Y) * Real.log (q * Y) ^ 2)) := by
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  set ℓ := Real.log (q * Y) with hℓdef
  have hl2 := Real.log_two_gt_d9
  have hℓ : 1 / 2 ≤ ℓ := by have := ell_ge hq1 hY; linarith
  have hY3 := pow3_ge hY
  have hq0 : (0 : ℝ) < q := by linarith
  have h43 := l43_pos
  obtain ⟨T, hT1, hT2, hgap, hH⟩ := horizontal_bound hgrh hright χ hχ (Y ^ 3) (by linarith)
  have hT : 2 ≤ T := by linarith
  obtain ⟨hMHle, hLVle⟩ := edge_constants hq1 hY hT1 hT2
  -- the left edge
  have hV : ∀ u ∈ Set.Icc (-T) T, ‖dLogL χ ((1 / 10 : ℂ) + (u : ℂ) * I)‖ ≤
      5 * (Real.log (420 * q * (T + 4)) / Real.log (4 / 3)) + KLd * Real.log (300 * q * (T + 3)) := by
    intro u hu
    have hu' : |u| ≤ T := abs_le.2 hu
    refine (left_edge_bound hgrh hright χ hχ u).trans ?_
    have e1 : Real.log (420 * q * (|u| + 4)) ≤ Real.log (420 * q * (T + 4)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have e2 : Real.log (300 * q * (|u| + 3)) ≤ Real.log (300 * q * (T + 3)) :=
      Real.log_le_log (by positivity) (by nlinarith)
    have := KLd_pos
    have e3 := mul_le_mul_of_nonneg_left e2 this.le
    have e4 : 5 * (Real.log (420 * q * (|u| + 4)) / Real.log (4 / 3)) ≤
        5 * (Real.log (420 * q * (T + 4)) / Real.log (4 / 3)) := by
      gcongr
    linarith
  have hLV0 : 0 ≤ 5 * (Real.log (420 * q * (T + 4)) / Real.log (4 / 3)) +
      KLd * Real.log (300 * q * (T + 3)) := (norm_nonneg _).trans (hV 0 ⟨by linarith, by linarith⟩)
  have hMH0 := (norm_nonneg _).trans (hH 1 (by norm_num) (by norm_num)).1
  -- the zeros as a set
  set Zs : Set ℂ := {s | s.re = 1 / 2 ∧ χ.LFunction s = 0} with hZs
  have hm : ∀ s, 0 ≤ (zeroMult χ s : ℝ) := fun s => by positivity
  have hloc : ∀ t : ℝ, ∃ S : Finset ℂ, (↑S : Set ℂ) = strip Zs t (t + 1) ∧
      (∑ s ∈ S, (zeroMult χ s : ℝ)) ≤ 1 / Real.log (4 / 3) * Real.log (630 * q * (|t| + 2)) := by
    intro t
    obtain ⟨S, hS, hsum⟩ := line_zero_count χ hχ t
    refine ⟨S, by rw [hS, lineZeros_eq_strip], hsum.trans ?_⟩
    rw [one_div_mul_eq_div]
    apply div_le_div_of_nonneg_right _ h43.le
    apply Real.log_le_log (by positivity)
    have := abs_nonneg t
    nlinarith
  have hQ : (1 : ℝ) ≤ 630 * q := by linarith
  have hZre : ∀ s ∈ Zs, 1 / 2 ≤ |s.re| := by
    intro s hs; rw [hs.1]; norm_num
  obtain ⟨S, hS, hrec⟩ := strip_sum_bound Zs hZre (fun s => (zeroMult χ s : ℝ)) hm _ _
    (by positivity) hQ hloc T hT
  have hS' : (↑S : Set ℂ) = lineZeros χ (-T) T := by rw [hS, lineZeros_eq_strip]
  have hL630 : Real.log (630 * q * (T + 2)) ≤ 14 * ℓ := by
    have := log_le_ell hq1 hY 11 3 (by norm_num) (by positivity)
      (show 630 * q * (T + 2) ≤ 2 ^ 11 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hL630' : 0 ≤ Real.log (630 * q * (T + 2)) := Real.log_nonneg (by nlinarith)
  have hLT : Real.log (T + 2) ≤ 4 * ℓ := by
    have := log_le_ell hq1 hY 1 3 (by norm_num) (by positivity)
      (show T + 2 ≤ 2 ^ 1 * q * Y ^ 3 by nlinarith)
    norm_num at this; linarith
  have hLT0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  refine ⟨T, S, hS', ?_, ?_, ?_⟩
  · intro t ht
    have h := explicit_twist_real hgrh hright χ hχ t ht.1 hT hMH0 hLV0 S hS' hgap hH hV
    refine h.trans ?_
    exact err_bound hq1 hY ht.1 ht.2 hT1 hT2 hMH0 hLV0 hMHle hLVle
  · refine hrec.trans ?_
    have e : 1344 / Real.log (4 / 3) * ℓ ^ 2 = 24 * (1 / Real.log (4 / 3)) * (14 * ℓ) * (4 * ℓ) := by
      field_simp; ring
    rw [e]
    have hc : 0 ≤ 24 * (1 / Real.log (4 / 3)) := by positivity
    have := mul_le_mul (mul_le_mul_of_nonneg_left hL630 hc) hLT hLT0 (by positivity)
    exact this
  · intro β
    set G := 4 * Real.pi * |β| * Y with hG
    obtain ⟨S₂, hS₂, hJ⟩ := strip_weight_bound Zs (fun s => (zeroMult χ s : ℝ)) hm _ _
      (by positivity) hQ hloc T hT (fun s => (zeroMult χ s : ℝ) * ‖zeroIntegral Y β s.im‖)
      (fun s => by positivity) (vW Y G) (vW_nonneg Y G) (by
        intro s _ n hn
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (zeroIntegral_le_vW hY n hn) (hm s))
    have hSS : S₂ = S := Finset.coe_injective (hS₂.trans hS.symm)
    rw [hSS] at hJ
    refine hJ.trans ?_
    have hv := sum_vW_le (β := β) hY hT
    have hsY : 0 ≤ Real.sqrt Y := Real.sqrt_nonneg _
    have hsb : 1 ≤ Real.sqrt (1 + |β| * Y) := by
      rw [Real.one_le_sqrt]; have : 0 ≤ |β| * Y := by positivity
      linarith
    have hv' : ∑ n ∈ range (⌈T⌉₊ + 1), vW Y G n ≤
        160 * Real.sqrt Y * (8 * ℓ + 8 * Real.sqrt (1 + |β| * Y)) := by
      refine hv.trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have hc : 0 ≤ 4 * (1 / Real.log (4 / 3)) := by positivity
    have hsv : 0 ≤ ∑ n ∈ range (⌈T⌉₊ + 1), vW Y G n :=
      Finset.sum_nonneg fun n _ => vW_nonneg Y G n
    calc 4 * (1 / Real.log (4 / 3)) * Real.log (630 * q * (T + 2)) * ∑ n ∈ range (⌈T⌉₊ + 1), vW Y G n
        ≤ 4 * (1 / Real.log (4 / 3)) * (14 * ℓ) *
            (160 * Real.sqrt Y * (8 * ℓ + 8 * Real.sqrt (1 + |β| * Y))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL630 hc) hv' hsv (by positivity)
      _ = 71680 / Real.log (4 / 3) * Real.sqrt Y * (ℓ * ℓ + ℓ * Real.sqrt (1 + |β| * Y)) := by
          field_simp; ring
      _ ≤ 71680 / Real.log (4 / 3) * Real.sqrt Y * (3 * (Real.sqrt (1 + |β| * Y) * ℓ ^ 2)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have h1 : ℓ * ℓ ≤ Real.sqrt (1 + |β| * Y) * ℓ ^ 2 := by
            rw [← sq]; exact le_mul_of_one_le_left (sq_nonneg _) hsb
          have h2 : ℓ * Real.sqrt (1 + |β| * Y) ≤ 2 * (Real.sqrt (1 + |β| * Y) * ℓ ^ 2) := by
            have : ℓ ≤ 2 * ℓ ^ 2 := by nlinarith
            nlinarith
          linarith
      _ = KJ * (Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2) := by unfold KJ; ring

lemma cpow_line {s : ℂ} (hs : s.re = 1 / 2) (t : ℂ) :
    t ^ (s - 1) = t ^ ((s.im : ℂ) * I - 1 / 2) := by
  congr 1
  apply Complex.ext <;> simp [hs] <;> norm_num

set_option maxHeartbeats 1600000 in
/-- **`NonprincipalTwistBound` from GRH.** -/
theorem nonprincipalTwistBound_of_grh (hgrh : DirichletLZerosOnLine)
    (hright : DirichletLNonvanishingRightOfHalf) : NonprincipalTwistBound := by
  have hKE := KE_nonneg
  have hKZ := KZ_pos
  have hKJ := KJ_pos
  have hpi := Real.pi_pos
  refine ⟨2 * Real.pi * KE + KZ + KJ, by positivity, ?_⟩
  intro q hq χ hχ Y hY β
  haveI : NeZero q := ⟨by omega⟩
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  set ℓ := Real.log (q * Y) with hℓdef
  have hl2 := Real.log_two_gt_d9
  have hℓ : 1 / 2 ≤ ℓ := by have := ell_ge hq1 hY; linarith
  obtain ⟨T, S, hS, hR, hrec, hJ⟩ := char_data hgrh hright χ hχ Y hY
  have hS0 : ∀ s ∈ S, s ≠ 0 := by
    intro s hs h
    have : s ∈ lineZeros χ (-T) T := by rw [← hS]; exact hs
    have h1 : s.re = 1 / 2 := this.1
    rw [h, Complex.zero_re] at h1; norm_num at h1
  have habel := abel_twist (twistCoeff χ) (by simp [twistCoeff]) (by simp [twistCoeff]) β Y hY S
    (fun s => (zeroMult χ s : ℂ)) hS0
  have hA : ∀ t : ℝ, ∑ k ∈ Icc 0 ⌊t⌋₊, twistCoeff χ k = psiTwist χ ⌊t⌋₊ := by
    intro t; rw [Icc_zero_eq_range']; rfl
  simp only [hA] at habel
  have htw : twistedSum χ Y β = ∑ k ∈ Icc 0 ⌊Y⌋₊, signedPhase ((k : ℝ) * β) * twistCoeff χ k := by
    have hsub : ∑ k ∈ Icc 1 ⌊Y⌋₊, signedPhase ((k : ℝ) * β) * twistCoeff χ k =
        ∑ k ∈ Icc 0 ⌊Y⌋₊, signedPhase ((k : ℝ) * β) * twistCoeff χ k := by
      apply Finset.sum_subset
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k hk hk'
        simp only [Finset.mem_Icc, not_and, not_le] at hk hk'
        have : k = 0 := by omega
        subst this; simp [twistCoeff]
    unfold twistedSum
    rw [← hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold twistCoeff; ring
  rw [htw, habel]
  -- the pieces
  set E := KE * (Y ^ (1 / 10 : ℝ) * ℓ ^ 2) with hE
  have hE0 : 0 ≤ E := by positivity
  have hYmem : Y ∈ Set.Icc (2 : ℝ) Y := ⟨hY, le_rfl⟩
  have P1 : ‖signedPhase (Y * β) * (psiTwist χ ⌊Y⌋₊ + ∑ s ∈ S, E4RH.pk Y s * (zeroMult χ s : ℂ))‖ ≤ E := by
    rw [norm_mul, norm_signedPhase, one_mul]; exact hR Y hYmem
  have P2 : ‖signedPhase (2 * β) * ∑ s ∈ S, E4RH.pk 2 s * (zeroMult χ s : ℂ)‖ ≤ KZ * ℓ ^ 2 := by
    rw [norm_mul, norm_signedPhase, one_mul]
    refine (norm_zero_terms χ (by norm_num : (0 : ℝ) < 2) S hS).trans ?_
    have h2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hr0 : 0 ≤ ∑ s ∈ S, (zeroMult χ s : ℝ) / ‖s‖ := Finset.sum_nonneg fun s _ => by positivity
    calc Real.sqrt 2 * ∑ s ∈ S, (zeroMult χ s : ℝ) / ‖s‖
        ≤ 3 / 2 * (1344 / Real.log (4 / 3) * ℓ ^ 2) :=
          mul_le_mul h2 hrec hr0 (by norm_num)
      _ = KZ * ℓ ^ 2 := by unfold KZ; ring
  have P3 : ‖∑ s ∈ S, (zeroMult χ s : ℂ) *
      ∫ t in (2 : ℝ)..Y, (t : ℂ) ^ (s - 1) * signedPhase (t * β)‖ ≤
      KJ * (Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2) := by
    refine (norm_sum_le _ _).trans ((le_of_eq ?_).trans (hJ β))
    refine Finset.sum_congr rfl fun s hs => ?_
    have hl : s ∈ lineZeros χ (-T) T := by rw [← hS]; exact hs
    have hre : s.re = 1 / 2 := hl.1
    rw [norm_mul, Complex.norm_natCast]
    congr 2
    unfold zeroIntegral
    apply intervalIntegral.integral_congr
    intro t _
    simp only
    rw [cpow_line hre]
  have P4 : ‖2 * Real.pi * I * β * ∫ t in (2 : ℝ)..Y, signedPhase (t * β) *
      (psiTwist χ ⌊t⌋₊ + ∑ s ∈ S, E4RH.pk t s * (zeroMult χ s : ℂ))‖ ≤ 2 * Real.pi * |β| * Y * E := by
    have hn : ‖(2 * Real.pi * I * β : ℂ)‖ = 2 * Real.pi * |β| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
        Complex.norm_ofNat, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hpi]; ring
    rw [norm_mul, hn]
    have hI : ‖∫ t in (2 : ℝ)..Y, signedPhase (t * β) *
        (psiTwist χ ⌊t⌋₊ + ∑ s ∈ S, E4RH.pk t s * (zeroMult χ s : ℂ))‖ ≤ E * |Y - 2| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [Set.uIoc_of_le hY] at ht
      rw [norm_mul, norm_signedPhase, one_mul]
      exact hR t ⟨ht.1.le, ht.2⟩
    rw [abs_of_nonneg (by linarith)] at hI
    have : E * (Y - 2) ≤ Y * E := by nlinarith
    calc 2 * Real.pi * |β| * ‖∫ t in (2 : ℝ)..Y, signedPhase (t * β) *
          (psiTwist χ ⌊t⌋₊ + ∑ s ∈ S, E4RH.pk t s * (zeroMult χ s : ℂ))‖
        ≤ 2 * Real.pi * |β| * (Y * E) :=
          mul_le_mul_of_nonneg_left (hI.trans this) (by positivity)
      _ = 2 * Real.pi * |β| * Y * E := by ring
  -- assemble
  have htri := norm_sub_le_of_le (norm_sub_le_of_le (norm_sub_le_of_le P1 P2) P3) P4
  refine htri.trans ?_
  have hsY : 1 ≤ Real.sqrt Y := by rw [Real.one_le_sqrt]; linarith
  have hsb : 1 ≤ Real.sqrt (1 + |β| * Y) := by
    rw [Real.one_le_sqrt]; have : 0 ≤ |β| * Y := by positivity
    linarith
  have hℓ2 : 0 ≤ ℓ ^ 2 := sq_nonneg _
  have hbY : 0 ≤ |β| * Y := by positivity
  have hPQ : ℓ ^ 2 ≤ Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 := by
    apply le_mul_of_one_le_left hℓ2; nlinarith
  have hEpart : E + 2 * Real.pi * |β| * Y * E ≤
      2 * Real.pi * KE * (Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2) := by
    have e : 2 * Real.pi * KE * (Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2) =
        2 * Real.pi * E + 2 * Real.pi * |β| * Y * E := by rw [hE]; ring
    rw [e]
    have : E ≤ 2 * Real.pi * E := by
      have := Real.pi_gt_three; nlinarith
    linarith
  unfold twistEnvelope
  set P := Real.sqrt Y * Real.sqrt (1 + |β| * Y) * ℓ ^ 2 with hP
  set Q := Y ^ (1 / 10 : ℝ) * (1 + |β| * Y) * ℓ ^ 2 with hQ
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have h1 : KZ * ℓ ^ 2 ≤ KZ * P := mul_le_mul_of_nonneg_left hPQ hKZ.le
  have h2 : 2 * Real.pi * KE * P ≥ 0 := by positivity
  have e : (2 * Real.pi * KE + KZ + KJ) * (P + Q) =
      2 * Real.pi * KE * Q + KZ * P + KJ * P + (2 * Real.pi * KE * P + KZ * Q + KJ * Q) := by ring
  have h3 : 0 ≤ KZ * Q := by positivity
  have h4 : 0 ≤ KJ * Q := by positivity
  rw [e]
  linarith

end

end DyadicGRH
