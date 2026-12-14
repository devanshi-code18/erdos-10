import E4.Optim
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified logarithm bounds for the `e_RH(λ)` table

`log((1+t)/(1-t))` from the two series for `log(1 ∓ t)` (Mathlib `abs_log_sub_add_sum_range_le`),
`log 2` from Mathlib `log_two_near_10`; `H₂` lower bounds through `binEntropy`.
-/

namespace E4

open Real Finset

/-- `log((1+t)/(1-t)) = Σ_{i<n} (t^{i+1} - (-t)^{i+1})/(i+1) ± 2 r^{n+1}/(1-r)` for `|t| ≤ r < 1` -/
lemma log_ratio_bound (t r : ℝ) (htr : |t| ≤ r) (hr : r < 1) (n : ℕ) :
    |Real.log ((1 + t) / (1 - t)) - (∑ i ∈ range n, t ^ (i + 1) / (i + 1) -
      ∑ i ∈ range n, (-t) ^ (i + 1) / (i + 1))| ≤ 2 * (r ^ (n + 1) / (1 - r)) := by
  have ht : |t| < 1 := lt_of_le_of_lt htr hr
  have h1 := Real.abs_log_sub_add_sum_range_le ht n
  have ht' : |-t| < 1 := by rwa [abs_neg]
  have h2 := Real.abs_log_sub_add_sum_range_le ht' n
  rw [abs_neg, sub_neg_eq_add] at h2
  have hp : 0 < 1 + t := by have := neg_abs_le t; linarith
  have hq : 0 < 1 - t := by have := le_abs_self t; linarith
  have hr0 : 0 ≤ r := le_trans (abs_nonneg t) htr
  have herr : |t| ^ (n + 1) / (1 - |t|) ≤ r ^ (n + 1) / (1 - r) := by
    apply div_le_div₀ (pow_nonneg hr0 _) (pow_le_pow_left₀ (abs_nonneg t) htr _) (by linarith)
      (by linarith)
  rw [Real.log_div hp.ne' hq.ne']
  have e : Real.log (1 + t) - Real.log (1 - t) - (∑ i ∈ range n, t ^ (i + 1) / (i + 1) -
      ∑ i ∈ range n, (-t) ^ (i + 1) / (i + 1)) =
      ((∑ i ∈ range n, (-t) ^ (i + 1) / (i + 1)) + Real.log (1 + t)) -
      ((∑ i ∈ range n, t ^ (i + 1) / (i + 1)) + Real.log (1 - t)) := by ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith

/-- upper bound for `log q`, `q = ((1+t)/(1-t))/2^k` -/
lemma log_upper (q t r : ℝ) (k n : ℕ) (hq : q = (1 + t) / (1 - t) / 2 ^ k) (htr : |t| ≤ r)
    (hr : r < 1) :
    Real.log q ≤ (∑ i ∈ range n, t ^ (i + 1) / (i + 1) - ∑ i ∈ range n, (-t) ^ (i + 1) / (i + 1)) +
      2 * (r ^ (n + 1) / (1 - r)) - k * (287209 / 414355 - 1 / 10 ^ 10) := by
  have ht : |t| < 1 := lt_of_le_of_lt htr hr
  have hp : 0 < 1 + t := by have := neg_abs_le t; linarith
  have hq' : 0 < 1 - t := by have := le_abs_self t; linarith
  have h := log_ratio_bound t r htr hr n
  have h2 := Real.log_two_near_10
  rw [abs_le] at h h2
  rw [hq, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- lower bound for `log q`, `q = ((1+t)/(1-t))/2^k` -/
lemma log_lower (q t r : ℝ) (k n : ℕ) (hq : q = (1 + t) / (1 - t) / 2 ^ k) (htr : |t| ≤ r)
    (hr : r < 1) :
    (∑ i ∈ range n, t ^ (i + 1) / (i + 1) - ∑ i ∈ range n, (-t) ^ (i + 1) / (i + 1)) -
      2 * (r ^ (n + 1) / (1 - r)) - k * (287209 / 414355 + 1 / 10 ^ 10) ≤ Real.log q := by
  have ht : |t| < 1 := lt_of_le_of_lt htr hr
  have hp : 0 < 1 + t := by have := neg_abs_le t; linarith
  have hq' : 0 < 1 - t := by have := le_abs_self t; linarith
  have h := log_ratio_bound t r htr hr n
  have h2 := Real.log_two_near_10
  rw [abs_le] at h h2
  rw [hq, Real.log_div (by positivity) (by positivity), Real.log_pow]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

lemma binEntropy_eq (a : ℝ) : binEntropy a = -(a * Real.log a) - (1 - a) * Real.log (1 - a) := by
  unfold binEntropy; rw [Real.log_inv, Real.log_inv]; ring

/-- `v ≤ ϑ + (1-ϑ) H₂(a)` from a numeric inequality on `binEntropy a` -/
lemma e_lower_helper (v ϑ a : ℝ) (hv : 0 ≤ v - ϑ) (h1 : 0 ≤ 1 - ϑ)
    (h : (v - ϑ) * (287209 / 414355 + 1 / 10 ^ 10) ≤ (1 - ϑ) * binEntropy a) :
    v ≤ ϑ + (1 - ϑ) * H2 a := by
  have h2 := Real.log_two_near_10
  rw [abs_le] at h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold H2
  have : (v - ϑ) * Real.log 2 ≤ (1 - ϑ) * binEntropy a := by nlinarith
  rw [mul_div_assoc']
  have : v - ϑ ≤ (1 - ϑ) * binEntropy a / Real.log 2 := by rw [le_div_iff₀ hl]; linarith
  linarith

/-- `1 - 2ϑ < (1-ϑ) H₂(a)` from a numeric inequality on `binEntropy a` -/
lemma con_helper (ϑ a : ℝ) (h0 : 0 ≤ 1 - 2 * ϑ)
    (h : (1 - 2 * ϑ) * (287209 / 414355 + 1 / 10 ^ 10) < (1 - ϑ) * binEntropy a) :
    1 - 2 * ϑ < (1 - ϑ) * H2 a := by
  have h2 := Real.log_two_near_10
  rw [abs_le] at h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold H2
  have : (1 - 2 * ϑ) * Real.log 2 < (1 - ϑ) * binEntropy a := by nlinarith
  rw [mul_div_assoc']
  rw [lt_div_iff₀ hl]; linarith

end E4

namespace E4

open Real

/-- `a(λ, ϑ) = (λ - ϑ/2)/(1 - ϑ)` -/
noncomputable def aF (lam ϑ : ℝ) : ℝ := (lam - ϑ / 2) / (1 - ϑ)

/-- the exponent `ϑ + (1-ϑ) H₂(a)` of Theorem 6.9 -/
noncomputable def eF (lam ϑ : ℝ) : ℝ := ϑ + (1 - ϑ) * H2 (aF lam ϑ)

/-- the admissible `ϑ` of Theorem 6.9 -/
def feasible (lam ϑ : ℝ) : Prop :=
  0 < ϑ ∧ ϑ ≤ 1 / 2 ∧ 0 < aF lam ϑ ∧ aF lam ϑ ≤ 1 / 2 ∧ 1 - 2 * ϑ < (1 - ϑ) * H2 (aF lam ϑ)

/-- `e_RH(λ) = sup { ϑ + (1-ϑ) H₂(a) : ϑ admissible }` -/
noncomputable def eRH (lam : ℝ) : ℝ := sSup (eF lam '' {ϑ | feasible lam ϑ})

/-- one interval of the upper-bound subdivision: on `[p, q]`, `H₂(a(ϑ)) ≤ H₂(a(p)) ≤ Hp`, so either
no `ϑ` is admissible or `e(ϑ) ≤ q + (1-q) Hp ≤ U` -/
lemma interval_step (lam p q Hp U ϑ : ℝ) (hlam : lam ≤ 1 / 2) (hp0 : 0 ≤ p) (hpq : p ≤ ϑ)
    (hϑq : ϑ ≤ q) (hq1 : q < 1) (hHp1 : Hp ≤ 1)
    (hHp : binEntropy (aF lam p) ≤ Hp * (287209 / 414355 - 1 / 10 ^ 10))
    (hcheck : (1 - q) * Hp - (1 - 2 * q) < 0 ∨ q + (1 - q) * Hp ≤ U)
    (hf : feasible lam ϑ) : eF lam ϑ ≤ U := by
  obtain ⟨h0, h1, ha0, ha1, hcon⟩ := hf
  have h2 := Real.log_two_near_10
  rw [abs_le] at h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hϑ1 : 0 < 1 - ϑ := by linarith
  have hp1 : 0 < 1 - p := by linarith
  -- `a(ϑ) ≤ a(p) ≤ 1/2`
  have hap : aF lam ϑ ≤ aF lam p := by
    unfold aF; rw [div_le_div_iff₀ hϑ1 hp1]; nlinarith
  have hap2 : aF lam p ≤ 1 / 2 := by
    unfold aF; rw [div_le_iff₀ hp1]; linarith
  have hmono : binEntropy (aF lam ϑ) ≤ binEntropy (aF lam p) :=
    binEntropy_strictMonoOn.monotoneOn ⟨ha0.le, by norm_num; linarith⟩
      ⟨le_trans ha0.le hap, by norm_num; linarith⟩ hap
  have hB0 : 0 ≤ binEntropy (aF lam ϑ) := binEntropy_nonneg ha0.le (by linarith)
  have hH : H2 (aF lam ϑ) ≤ Hp := by
    unfold H2
    rw [div_le_iff₀ hl]
    have hHp0 : 0 ≤ Hp := by
      by_contra hc; push Not at hc
      have : Hp * (287209 / 414355 - 1 / 10 ^ 10) < 0 := by
        apply mul_neg_of_neg_of_pos hc; norm_num
      linarith
    nlinarith
  unfold eF
  rcases hcheck with hc | hc
  · exfalso
    have : (1 - ϑ) * H2 (aF lam ϑ) ≤ (1 - ϑ) * Hp := mul_le_mul_of_nonneg_left hH hϑ1.le
    nlinarith
  · have : (1 - ϑ) * H2 (aF lam ϑ) ≤ (1 - ϑ) * Hp := mul_le_mul_of_nonneg_left hH hϑ1.le
    nlinarith

/-- an upper bound for `binEntropy a` from lower bounds for `log a`, `log (1-a)` -/
lemma binEntropy_le_of (a LA LB : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA : LA ≤ Real.log a)
    (hB : LB ≤ Real.log (1 - a)) : binEntropy a ≤ -(a * LA) - (1 - a) * LB := by
  rw [binEntropy_eq]
  have : a * LA ≤ a * Real.log a := mul_le_mul_of_nonneg_left hA ha
  have : (1 - a) * LB ≤ (1 - a) * Real.log (1 - a) := mul_le_mul_of_nonneg_left hB (by linarith)
  linarith

/-- a lower bound for `binEntropy a` from upper bounds for `log a`, `log (1-a)` -/
lemma binEntropy_ge_of (a LA LB : ℝ) (ha : 0 ≤ a) (ha1 : a ≤ 1) (hA : Real.log a ≤ LA)
    (hB : Real.log (1 - a) ≤ LB) : -(a * LA) - (1 - a) * LB ≤ binEntropy a := by
  rw [binEntropy_eq]
  have : a * Real.log a ≤ a * LA := mul_le_mul_of_nonneg_left hA ha
  have : (1 - a) * Real.log (1 - a) ≤ (1 - a) * LB := mul_le_mul_of_nonneg_left hB (by linarith)
  linarith

lemma H2_le_of (a v : ℝ) (hv : 0 ≤ v) (h : binEntropy a ≤ v * (287209 / 414355 - 1 / 10 ^ 10)) :
    H2 a ≤ v := by
  have h2 := Real.log_two_near_10
  rw [abs_le] at h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold H2; rw [div_le_iff₀ hl]; nlinarith

lemma H2_ge_of (a v : ℝ) (hv : 0 ≤ v) (h : v * (287209 / 414355 + 1 / 10 ^ 10) ≤ binEntropy a) :
    v ≤ H2 a := by
  have h2 := Real.log_two_near_10
  rw [abs_le] at h2
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold H2; rw [le_div_iff₀ hl]; nlinarith

/-- from a lower witness and an upper bound over all admissible `ϑ`, `|e_RH(λ) - v| ≤ δ` -/
lemma eRH_bounds (lam v δ : ℝ) (hlo : ∃ ϑ, feasible lam ϑ ∧ v - δ ≤ eF lam ϑ)
    (hup : ∀ ϑ, feasible lam ϑ → eF lam ϑ ≤ v + δ) : |eRH lam - v| ≤ δ := by
  obtain ⟨ϑ0, hf0, he0⟩ := hlo
  have hne : (eF lam '' {ϑ | feasible lam ϑ}).Nonempty := ⟨_, ϑ0, hf0, rfl⟩
  have hbdd : BddAbove (eF lam '' {ϑ | feasible lam ϑ}) := by
    refine ⟨v + δ, ?_⟩; rintro _ ⟨ϑ, hϑ, rfl⟩; exact hup ϑ hϑ
  have h1 : eF lam ϑ0 ≤ eRH lam := le_csSup hbdd ⟨ϑ0, hf0, rfl⟩
  have h2 : eRH lam ≤ v + δ := csSup_le hne (by rintro _ ⟨ϑ, hϑ, rfl⟩; exact hup ϑ hϑ)
  rw [abs_le]; constructor <;> linarith

end E4
