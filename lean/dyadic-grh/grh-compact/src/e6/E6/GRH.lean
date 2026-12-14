import E6.Deduction
import E6.Totient

/-!
# Proposition 8.7 (`prop:fixed-grh`, "GRH falls short pointwise"), modulo the GRH major-arc estimate

`S(α) = Σ_{m ∈ I'} Λ(m) e(mα)`, `v(β) = Σ_{m ∈ I'} e(mβ)`, `I' = [3X/4, 2X]`.
Named input (`GRHMajorArc`): under GRH for Dirichlet `L`-functions,
`|S(a/q + β) - μ(q)/φ(q) v(β)| ≤ C √(qX) (1 + |β| X)^{1/2} log² X`.
(i) `prop_fixed_grh_i`: for every Dirichlet rational `a/q` of `α` at level `√X`, the localized
approximant is within `C √2 X^{3/4} log² X` of `S(α)`.
-/

open Finset Filter Real
open scoped Classical
open Erdos10.Totient

namespace Erdos10.GRH

/-- `e(x) = exp(2πi x)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (Complex.I * ((2 * π * x : ℝ) : ℂ))

/-- The range `I' = [3X/4, 2X]`. -/
noncomputable def Irange (X : ℝ) : Finset ℕ := Icc ⌈3 * X / 4⌉₊ ⌊2 * X⌋₊

/-- `S(α) = Σ_{m ∈ I'} Λ(m) e(mα)`. -/
noncomputable def S (X α : ℝ) : ℂ :=
  ∑ m ∈ Irange X, (ArithmeticFunction.vonMangoldt m : ℂ) * ee (m * α)

/-- `v(β) = Σ_{m ∈ I'} e(mβ)`. -/
noncomputable def v (X β : ℝ) : ℂ := ∑ m ∈ Irange X, ee (m * β)

/-- **Named input (GRH major-arc estimate).** The standard Hardy–Littlewood major-arc estimate
under GRH for Dirichlet `L`-functions: for `X ≥ 2`, `q ≥ 1`, `(a, q) = 1` and real `β`,
`|S(a/q + β) - μ(q)/φ(q) v(β)| ≤ C √(qX) (1 + |β|X)^{1/2} log² X`. -/
def GRHMajorArc : Prop :=
  ∃ C > 0, ∀ X : ℝ, 2 ≤ X → ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, Int.gcd a q = 1 → ∀ β : ℝ,
    ‖S X (a / q + β) - ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℂ) * v X β‖ ≤
      C * Real.sqrt (q * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2

/-- Only the Dirichlet arcs at height `√X` are needed for Proposition 8.7. -/
def DirichletArcMajorBound : Prop :=
  ∃ C > 0, ∀ X : ℝ, 2 ≤ X → ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt X →
    ∀ a : ℤ, Int.gcd a q = 1 → ∀ β : ℝ, |β| ≤ 1 / (q * Real.sqrt X) →
      ‖S X (a / q + β) - ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℂ) * v X β‖ ≤
        C * Real.sqrt (q * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2

/-- The localized approximation consequence, in the exact form used in part (ii). -/
def FixedLocalBound : Prop :=
  ∃ C > 0, ∀ X : ℝ, 2 ≤ X → ∀ α : ℝ, ∀ q : ℕ, 1 ≤ q → (q : ℝ) ≤ Real.sqrt X →
    ∀ a : ℤ, Int.gcd a q = 1 → |α - a / q| ≤ 1 / (q * Real.sqrt X) →
      ‖S X α - ((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℂ) * v X (α - a / q)‖ ≤
        C * X ^ ((3 : ℝ) / 4) * Real.log X ^ 2

/-- **Proposition 8.7 (i), deduction from the restricted major-arc estimate.** -/
theorem prop_fixed_grh_i_of_dirichlet_arc (hGRH : DirichletArcMajorBound) : FixedLocalBound := by
  obtain ⟨C, hC, hb⟩ := hGRH
  refine ⟨C * Real.sqrt 2, by positivity, fun X hX α q hq hqX a ha hα => ?_⟩
  have h := hb X hX q hq hqX a ha (α - a / q) hα
  rw [show (a : ℝ) / q + (α - a / q) = α by ring] at h
  refine h.trans ?_
  have hX0 : 0 < X := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
  -- (1 + |β| X) ≤ 2 √X / q
  have h1 : 1 + |α - a / q| * X ≤ 2 * Real.sqrt X / q := by
    have hβX : |α - a / q| * X ≤ Real.sqrt X / q := by
      calc |α - a / q| * X ≤ 1 / (q * Real.sqrt X) * X := mul_le_mul_of_nonneg_right hα hX0.le
        _ = Real.sqrt X / q := by
            field_simp
            rw [Real.sq_sqrt hX0.le]
    have h1q : 1 ≤ Real.sqrt X / q := by rw [le_div_iff₀ hq0]; linarith
    have : 2 * Real.sqrt X / q = Real.sqrt X / q + Real.sqrt X / q := by ring
    linarith
  have h2 : Real.sqrt (q * X) * Real.sqrt (1 + |α - a / q| * X) ≤ Real.sqrt 2 * X ^ ((3 : ℝ) / 4) := by
    rw [← Real.sqrt_mul (by positivity)]
    have h3 : q * X * (1 + |α - a / q| * X) ≤ 2 * X ^ ((3 : ℝ) / 2) := by
      calc q * X * (1 + |α - a / q| * X) ≤ q * X * (2 * Real.sqrt X / q) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (X * Real.sqrt X) := by field_simp
        _ = 2 * X ^ ((3 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hX0.le (by norm_num)]; norm_num
    calc Real.sqrt (q * X * (1 + |α - a / q| * X)) ≤ Real.sqrt (2 * X ^ ((3 : ℝ) / 2)) :=
          Real.sqrt_le_sqrt h3
      _ = Real.sqrt 2 * X ^ ((3 : ℝ) / 4) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_eq_rpow (X ^ _), ← Real.rpow_mul hX0.le]
          norm_num
  have hlog : 0 ≤ Real.log X ^ 2 := sq_nonneg _
  calc C * Real.sqrt (q * X) * Real.sqrt (1 + |α - a / q| * X) * Real.log X ^ 2
      = C * (Real.sqrt (q * X) * Real.sqrt (1 + |α - a / q| * X)) * Real.log X ^ 2 := by ring
    _ ≤ C * (Real.sqrt 2 * X ^ ((3 : ℝ) / 4)) * Real.log X ^ 2 := by gcongr
    _ = C * Real.sqrt 2 * X ^ ((3 : ℝ) / 4) * Real.log X ^ 2 := by ring

/-- **Proposition 8.7 (i)** from the unrestricted named input, for compatibility. -/
theorem prop_fixed_grh_i (hGRH : GRHMajorArc) : FixedLocalBound := by
  apply prop_fixed_grh_i_of_dirichlet_arc
  obtain ⟨C, hC, hb⟩ := hGRH
  exact ⟨C, hC, fun X hX q hq _ a ha β _ => hb X hX q hq a ha β⟩

/-! ## Elementary lemmas for part (ii) -/

/-- Distance to the nearest integer. -/
noncomputable def dZ (x : ℝ) : ℝ := |x - round x|

lemma dZ_le_half (x : ℝ) : dZ x ≤ 1 / 2 := abs_sub_round x

lemma dZ_nonneg (x : ℝ) : 0 ≤ dZ x := abs_nonneg _

lemma ee_nat_mul (m : ℕ) (β : ℝ) : ee (m * β) = ee β ^ m := by
  unfold ee
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

lemma norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee; rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I _

/-- `|sin(πβ)| ≥ 2 ‖β‖`. -/
lemma abs_sin_ge (β : ℝ) : 2 * dZ β ≤ |Real.sin (π * β)| := by
  set r := round β
  set t := β - r
  have ht : |t| ≤ 1 / 2 := abs_sub_round β
  have h1 : Real.sin (π * β) = (-1) ^ r * Real.sin (π * t) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; simp only [t]; ring
  rw [h1, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have h2 : |Real.sin (π * t)| = Real.sin (π * |t|) := by
    have hnn : 0 ≤ Real.sin (π * |t|) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos, abs_nonneg t])
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hnn ⊢; exact abs_of_nonneg hnn
    · rw [abs_of_nonpos h] at hnn ⊢
      rw [show π * -t = -(π * t) by ring, Real.sin_neg] at hnn ⊢
      exact abs_of_nonpos (by linarith)
  rw [h2]
  have h3 := Real.mul_le_sin (x := π * |t|) (by positivity) (by nlinarith [Real.pi_pos])
  have : 2 / π * (π * |t|) = 2 * |t| := by field_simp
  rw [this] at h3
  exact h3

/-- **Geometric-sum bound.** `|v(β)| ≤ 1/(2‖β‖)` for `β ∉ ℤ`. -/
theorem norm_v_le (X β : ℝ) (hβ : 0 < dZ β) : ‖v X β‖ ≤ 1 / (2 * dZ β) := by
  set z := ee β
  have hz1 : ‖z‖ = 1 := norm_ee β
  have hsin := abs_sin_ge β
  have hzm1 : ‖z - 1‖ = 2 * |Real.sin (π * β)| := by
    simp only [z, ee]
    rw [Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    rw [show 2 * π * β / 2 = π * β by ring]; norm_num
  have hzne : z ≠ 1 := by
    intro h; rw [h, sub_self, norm_zero] at hzm1; linarith
  unfold v Irange
  simp only [ee_nat_mul]
  set A := ⌈3 * X / 4⌉₊
  set B := ⌊2 * X⌋₊
  have hsum : ∑ m ∈ Icc A B, z ^ m = z ^ A * ∑ i ∈ range (B + 1 - A), z ^ i := by
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [pow_add]
  rw [hsum, norm_mul, norm_pow, hz1, one_pow, one_mul, geom_sum_eq hzne, norm_div]
  have hnum : ‖z ^ (B + 1 - A) - 1‖ ≤ 2 := by
    calc ‖z ^ (B + 1 - A) - 1‖ ≤ ‖z ^ (B + 1 - A)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hz1, one_pow, norm_one]; norm_num
  have hden : 4 * dZ β ≤ ‖z - 1‖ := by rw [hzm1]; linarith
  have hpos : 0 < ‖z - 1‖ := by linarith
  calc ‖z ^ (B + 1 - A) - 1‖ / ‖z - 1‖ ≤ 2 / ‖z - 1‖ := div_le_div_of_nonneg_right hnum hpos.le
    _ ≤ 2 / (4 * dZ β) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    _ = 1 / (2 * dZ β) := by field_simp; ring

/-- **Spacing lemma.** For points `y + b/q`, `b ∈ B ⊆ [0, q)`, all at distance `≥ η` from `ℤ`:
`Σ_{b ∈ B} 1/(2‖y + b/q‖) ≤ 1/η + q (1 + log q)`. -/
theorem spacing_sum (y : ℝ) (q : ℕ) (hq : 1 ≤ q) (η : ℝ) (hη : 0 < η) (B : Finset ℕ)
    (hB : B ⊆ range q) (hdist : ∀ b ∈ B, η ≤ dZ (y + b / q)) :
    ∑ b ∈ B, 1 / (2 * dZ (y + b / q)) ≤ 1 / η + q * (1 + Real.log q) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set d : ℕ → ℝ := fun b => dZ (y + b / q)
  set t : ℕ → ℝ := fun b => q * (y + b / q - round (y + b / q))
  have htd : ∀ b, |t b| = q * d b := by
    intro b; simp only [t, d, dZ]; rw [abs_mul, abs_of_pos hq0]
  set kf : ℕ → ℕ := fun b => ⌊q * d b⌋₊
  have hk_range : ∀ b ∈ B, kf b ∈ range (q + 1) := by
    intro b _
    simp only [kf, mem_range]
    have : q * d b ≤ q * (1 / 2) := mul_le_mul_of_nonneg_left (dZ_le_half _) hq0.le
    have h2 : (⌊q * d b⌋₊ : ℝ) ≤ q * d b := Nat.floor_le (mul_nonneg hq0.le (dZ_nonneg _))
    have : (⌊q * d b⌋₊ : ℝ) < q + 1 := by linarith
    exact_mod_cast this
  rw [← Finset.sum_fiberwise_of_maps_to hk_range]
  -- each fiber has at most two elements
  have hfib : ∀ k, (B.filter fun b => kf b = k).card ≤ 2 := by
    intro k
    have hinj : Set.InjOn (fun b => decide (0 ≤ t b)) ((B.filter fun b => kf b = k) : Set ℕ) := by
      intro b hb b' hb' hsign
      simp only [coe_filter, Set.mem_setOf_eq] at hb hb'
      simp only [decide_eq_decide] at hsign
      have hbq : b < q := mem_range.1 (hB hb.1)
      have hbq' : b' < q := mem_range.1 (hB hb'.1)
      -- |t b - t b'| < 1
      have hfl : ∀ c, kf c = k → (k : ℝ) ≤ |t c| ∧ |t c| < k + 1 := by
        intro c hc
        rw [htd]
        have h0 : 0 ≤ q * d c := mul_nonneg hq0.le (dZ_nonneg _)
        constructor
        · rw [← hc]; exact Nat.floor_le h0
        · rw [← hc]; exact Nat.lt_floor_add_one _
      obtain ⟨h1, h2⟩ := hfl b hb.2
      obtain ⟨h1', h2'⟩ := hfl b' hb'.2
      have hlt : |t b - t b'| < 1 := by
        by_cases hs : 0 ≤ t b
        · have hs' : 0 ≤ t b' := hsign.1 hs
          rw [abs_of_nonneg hs] at h1 h2; rw [abs_of_nonneg hs'] at h1' h2'
          rw [abs_lt]; constructor <;> linarith
        · have hs' : ¬ 0 ≤ t b' := fun h => hs (hsign.2 h)
          push_neg at hs hs'
          rw [abs_of_neg hs] at h1 h2; rw [abs_of_neg hs'] at h1' h2'
          rw [abs_lt]; constructor <;> linarith
      have hint : t b - t b' = (((b : ℤ) - b' - q * (round (y + b / q) - round (y + b' / q)) : ℤ) : ℝ) := by
        simp only [t]; push_cast; field_simp; ring
      rw [hint] at hlt
      have hz : (b : ℤ) - b' - q * (round (y + b / q) - round (y + b' / q)) = 0 :=
        Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
      have hdvd : (q : ℤ) ∣ (b : ℤ) - b' := ⟨_, sub_eq_zero.1 hz⟩
      have habs : |(b : ℤ) - b'| < q := by rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hdvd habs
      omega
    calc (B.filter fun b => kf b = k).card ≤ (univ : Finset Bool).card :=
          card_le_card_of_injOn _ (fun _ _ => mem_coe.2 (mem_univ _)) hinj
      _ = 2 := by simp
  -- bound on each fiber
  have hbound : ∀ k ∈ range (q + 1), ∑ b ∈ B.filter (fun b => kf b = k), 1 / (2 * d b) ≤
      if k = 0 then 1 / η else q / k := by
    intro k _
    have hterm : ∀ b ∈ B.filter (fun b => kf b = k), 1 / (2 * d b) ≤ if k = 0 then 1 / (2 * η) else q / (2 * k) := by
      intro b hb
      simp only [mem_filter] at hb
      have hdb : η ≤ d b := hdist b hb.1
      have hdpos : 0 < d b := lt_of_lt_of_le hη hdb
      split_ifs with hk0
      · exact one_div_le_one_div_of_le (by positivity) (by linarith)
      · have hkpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hkd : (k : ℝ) ≤ q * d b := by rw [← hb.2]; exact Nat.floor_le (mul_nonneg hq0.le (dZ_nonneg _))
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
    calc ∑ b ∈ B.filter (fun b => kf b = k), 1 / (2 * d b)
        ≤ ∑ b ∈ B.filter (fun b => kf b = k), (if k = 0 then 1 / (2 * η) else q / (2 * k)) := sum_le_sum hterm
      _ = (B.filter fun b => kf b = k).card * (if k = 0 then 1 / (2 * η) else q / (2 * k)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ 2 * (if k = 0 then 1 / (2 * η) else q / (2 * k)) := by
          apply mul_le_mul_of_nonneg_right (by exact_mod_cast hfib k)
          split_ifs <;> positivity
      _ = if k = 0 then 1 / η else q / k := by
          split_ifs
          · field_simp
          · field_simp
  calc ∑ k ∈ range (q + 1), ∑ b ∈ B.filter (fun b => kf b = k), 1 / (2 * dZ (y + b / q))
      ≤ ∑ k ∈ range (q + 1), (if k = 0 then 1 / η else (q : ℝ) / k) := sum_le_sum hbound
    _ = 1 / η + ∑ k ∈ range q, (q : ℝ) / (k + 1 : ℕ) := by
        rw [Finset.sum_range_succ']
        simp only [if_pos, Nat.succ_ne_zero, if_false]
        ring
    _ = 1 / η + q * (harmonic q : ℝ) := by
        congr 1
        rw [harmonic, Rat.cast_sum, mul_sum]
        refine sum_congr rfl (fun k _ => ?_)
        push_cast; field_simp
    _ ≤ 1 / η + q * (1 + Real.log q) := by
        gcongr; exact harmonic_le_one_add_log q


/-! ## Expansion of `S_Q` into rationals -/

open Erdos10.Explicit in
/-- `S_Q(α) = Σ_{m ∈ I'} Λ_Q(m) e(mα)` (the Ramanujan-sum approximant over all `q ≤ Q`). -/
noncomputable def SQ (X Q α : ℝ) : ℂ := ∑ m ∈ Irange X, (LambdaQ Q m : ℂ) * ee (m * α)

/-- The odd moduli `q ≤ Q`. -/
noncomputable def Qset (Q : ℝ) : Finset ℕ := (Icc 1 ⌊Q⌋₊).filter Odd

/-- Reduced residues `0 ≤ b < q`. -/
def cop (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)

lemma ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ee_int (n : ℤ) : ee n = 1 := by
  unfold ee
  rw [show Complex.I * ((2 * π * (n : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * π * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma ee_periodic (x : ℝ) (n : ℤ) : ee (x + n) = ee x := by rw [ee_add, ee_int, mul_one]

lemma v_periodic (X β : ℝ) (n : ℤ) : v X (β + n) = v X β := by
  unfold v
  refine sum_congr rfl (fun m _ => ?_)
  rw [show (m : ℝ) * (β + n) = m * β + ((m * n : ℤ) : ℝ) by push_cast; ring, ee_periodic]

lemma ee_half (m : ℕ) : ee (m * (1 / 2)) = (-1) ^ m := by
  unfold ee
  rw [show Complex.I * ((2 * π * (m * (1 / 2)) : ℝ) : ℂ) = (m : ℂ) * (π * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_pi_mul_I]

/-- The sine sum over reduced residues vanishes. -/
lemma sum_sin_cop (q m : ℕ) :
    ∑ b ∈ cop q, Real.sin (2 * π * b * m / q) = 0 := by
  rcases Nat.lt_or_ge q 2 with hq | hq
  · interval_cases q <;> simp [cop]
  set σ : ℕ → ℕ := fun b => q - b
  have hmem : ∀ b ∈ cop q, σ b ∈ cop q := by
    intro b hb
    simp only [cop, mem_filter, mem_range] at hb ⊢
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb; omega
    simp only [σ]
    refine ⟨by omega, ?_⟩
    exact (Nat.coprime_self_sub_left hb.1.le).2 hb.2
  have h : ∑ b ∈ cop q, Real.sin (2 * π * b * m / q) = -∑ b ∈ cop q, Real.sin (2 * π * b * m / q) := by
    rw [← sum_neg_distrib]
    apply Finset.sum_nbij' σ σ hmem hmem
    · intro b hb; simp only [cop, mem_filter, mem_range] at hb; simp only [σ]; omega
    · intro b hb; simp only [cop, mem_filter, mem_range] at hb; simp only [σ]; omega
    · intro b hb
      simp only [cop, mem_filter, mem_range] at hb
      simp only [σ]
      have hq0 : (q : ℝ) ≠ 0 := by positivity
      rw [Nat.cast_sub hb.1.le]
      rw [show 2 * π * ((q : ℝ) - b) * m / q = (m : ℕ) * (2 * π) - 2 * π * b * m / q by field_simp]
      rw [Real.sin_nat_mul_two_pi_sub, neg_neg]
  linarith

/-- The complex Ramanujan sum equals the real one. -/
lemma ramanujan_complex (q m : ℕ) :
    ∑ b ∈ cop q, ee (m * (b / q)) = (Erdos10.Explicit.ramanujanSum q m : ℂ) := by
  have h : ∀ b, ee (m * (b / q)) = (Real.cos (2 * π * b * m / q) : ℂ) + (Real.sin (2 * π * b * m / q) : ℂ) * Complex.I := by
    intro b
    unfold ee
    have harg : 2 * π * (m * (b / q)) = 2 * π * b * m / q := by ring
    rw [harg, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [h, sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, sum_sin_cop, Complex.ofReal_zero, zero_mul,
    add_zero]
  rfl

open Erdos10.Explicit in
lemma LambdaQ_expand (Q : ℝ) (m : ℕ) :
    (LambdaQ Q m : ℂ) = ∑ q ∈ Qset Q, (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
      ∑ b ∈ cop q, (ee (m * (b / q)) - ee (m * (b / q + 1 / 2))) := by
  have hfac : ∀ q, ∑ b ∈ cop q, (ee (m * (b / q)) - ee (m * (b / q + 1 / 2))) =
      (1 - (-1) ^ m) * (ramanujanSum q m : ℂ) := by
    intro q
    have : ∀ b : ℕ, ee (m * (b / q + 1 / 2)) = ee (m * (b / q)) * (-1) ^ m := by
      intro b; rw [mul_add, ee_add, ee_half]
    simp only [this, ← mul_one_sub, ← sum_mul, ramanujan_complex]; ring
  simp only [hfac]
  unfold LambdaQ
  split_ifs with hodd
  · rw [hodd.neg_one_pow]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl (fun q _ => ?_)
    ring
  · rw [(Nat.not_odd_iff_even.1 hodd).neg_one_pow]
    simp

/-- **Expansion.** `S_Q(α) = Σ_{q ≤ Q odd} μ(q)/φ(q) Σ_{(b,q)=1} [v(α + b/q) - v(α + b/q + 1/2)]`. -/
theorem SQ_expand (X Q α : ℝ) :
    SQ X Q α = ∑ q ∈ Qset Q, (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
      ∑ b ∈ cop q, (v X (α + b / q) - v X (α + b / q + 1 / 2)) := by
  unfold SQ
  have h1 : ∀ m : ℕ, (Erdos10.Explicit.LambdaQ Q m : ℂ) * ee (m * α) =
      ∑ q ∈ Qset Q, (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        ∑ b ∈ cop q, (ee (m * (α + b / q)) - ee (m * (α + b / q + 1 / 2))) := by
    intro m
    rw [LambdaQ_expand, Finset.sum_mul]
    refine sum_congr rfl (fun q _ => ?_)
    rw [mul_assoc, Finset.sum_mul]
    congr 1
    refine sum_congr rfl (fun b _ => ?_)
    rw [sub_mul, ← ee_add, ← ee_add]
    congr 2 <;> ring
  simp only [h1]
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun q _ => ?_)
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine sum_congr rfl (fun b _ => ?_)
  unfold v
  rw [Finset.sum_sub_distrib]

/-! ## Which rationals of `S_Q` match the Dirichlet rational `a₀/q₀` -/

lemma int_coprime_of_gcd {a : ℤ} {q : ℕ} (h : Int.gcd a q = 1) : IsCoprime a (q : ℤ) :=
  Int.isCoprime_iff_gcd_eq_one.2 h

/-- `b/q + a₀/q₀ ∈ ℤ` iff `q = q₀` and `q ∣ b + a₀` (for `(b, q) = 1`, `(a₀, q₀) = 1`). -/
lemma match0_iff {q q0 b : ℕ} {a0 : ℤ} (hq : 1 ≤ q) (hq0 : 1 ≤ q0) (hb : Nat.Coprime b q)
    (ha : Int.gcd a0 q0 = 1) :
    (∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k) ↔ (q = q0 ∧ (q : ℤ) ∣ b + a0) := by
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hq0r : (q0 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hint : (b : ℤ) * q0 + a0 * q = k * q * q0 := by
      have : (b : ℝ) * q0 + a0 * q = k * q * q0 := by field_simp at hk; linarith
      exact_mod_cast this
    -- q ∣ b q0, hence q ∣ q0
    have h1 : (q : ℤ) ∣ (b : ℤ) * q0 := ⟨k * q0 - a0, by linarith⟩
    have hcop : IsCoprime (q : ℤ) (b : ℤ) := Int.isCoprime_iff_gcd_eq_one.2 (by
      rw [Int.gcd_natCast_natCast]; exact Nat.coprime_comm.1 hb)
    have h2 : (q : ℤ) ∣ q0 := hcop.dvd_of_dvd_mul_left h1
    have h3 : (q0 : ℤ) ∣ a0 * q := ⟨k * q - b, by linarith⟩
    have hcop0 : IsCoprime (q0 : ℤ) a0 := (int_coprime_of_gcd ha).symm
    have h4 : (q0 : ℤ) ∣ q := hcop0.dvd_of_dvd_mul_left h3
    have heq : q = q0 := by
      have := Int.dvd_antisymm (by positivity) (by positivity) h2 h4
      exact_mod_cast this
    subst heq
    refine ⟨rfl, ⟨k, ?_⟩⟩
    have : ((b : ℤ) + a0) * q = k * q * q := by linarith
    have hqz : (q : ℤ) ≠ 0 := by positivity
    have := mul_right_cancel₀ hqz (show ((b : ℤ) + a0) * q = (q * k) * q by linarith)
    exact this
  · rintro ⟨rfl, k, hk⟩
    refine ⟨k, ?_⟩
    have : ((b : ℤ) + a0 : ℝ) = q * k := by exact_mod_cast hk
    field_simp
    push_cast at this
    linarith

/-- `b/q + 1/2 + a₀/q₀ ∈ ℤ` iff `q₀ = 2q` and `2q ∣ 2b + q + a₀` (for odd `q`, `(b,q) = 1`). -/
lemma match1_iff {q q0 b : ℕ} {a0 : ℤ} (hq : Odd q) (hq0 : 1 ≤ q0) (hb : Nat.Coprime b q)
    (ha : Int.gcd a0 q0 = 1) :
    (∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k) ↔ (q0 = 2 * q ∧ (2 * q : ℤ) ∣ 2 * b + q + a0) := by
  have hq1 : 1 ≤ q := hq.pos
  have hqr : (q : ℝ) ≠ 0 := by positivity
  have hq0r : (q0 : ℝ) ≠ 0 := by positivity
  constructor
  · rintro ⟨k, hk⟩
    have hint : (2 * (b : ℤ) + q) * q0 + 2 * a0 * q = 2 * k * q * q0 := by
      have : (2 * (b : ℝ) + q) * q0 + 2 * a0 * q = 2 * k * q * q0 := by field_simp at hk; linarith
      exact_mod_cast this
    -- parity: q0 even
    have hq0even : Even q0 := by
      by_contra hodd
      rw [Nat.not_even_iff_odd] at hodd
      have h1 : Odd ((2 * (b : ℤ) + q) * q0) := by
        apply Odd.mul
        · exact (even_two_mul (b : ℤ)).add_odd (by exact_mod_cast hq)
        · exact_mod_cast hodd
      have h2 : Even ((2 * (b : ℤ) + q) * q0) := ⟨k * q * q0 - a0 * q, by linarith⟩
      exact (Int.not_even_iff_odd.2 h1) h2
    obtain ⟨q1, hq1def⟩ := hq0even
    have hq0eq : q0 = 2 * q1 := by omega
    subst hq0eq
    push_cast at hint
    have hint' : (2 * (b : ℤ) + q) * q1 + a0 * q = 2 * k * q * q1 := by linarith
    have hcop : IsCoprime (q : ℤ) (2 * b + q : ℤ) := by
      have : IsCoprime (q : ℤ) (2 * b : ℤ) := by
        apply IsCoprime.mul_right
        · have : IsCoprime (q : ℤ) ((2 : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_two_right).2 hq)
          simpa using this
        · exact Nat.isCoprime_iff_coprime.2 (Nat.coprime_comm.1 hb)
      simpa using this.add_mul_left_right 1
    have h1 : (q : ℤ) ∣ (2 * b + q : ℤ) * q1 := ⟨2 * k * q1 - a0, by linarith⟩
    have h2 : (q : ℤ) ∣ q1 := hcop.dvd_of_dvd_mul_left h1
    have h3 : ((2 * q1 : ℕ) : ℤ) ∣ a0 * (2 * q) := ⟨2 * k * q - (2 * b + q), by push_cast; linarith⟩
    have hcop0 : IsCoprime ((2 * q1 : ℕ) : ℤ) a0 := (int_coprime_of_gcd ha).symm
    have h4 : ((2 * q1 : ℕ) : ℤ) ∣ 2 * q := hcop0.dvd_of_dvd_mul_left h3
    push_cast at h4
    have h5 : (q1 : ℤ) ∣ q := by
      obtain ⟨c, hc⟩ := h4; exact ⟨c, by linarith⟩
    have heq : q1 = q := by
      have := Int.dvd_antisymm (by positivity) (by positivity) h5 h2
      exact_mod_cast this
    subst heq
    refine ⟨rfl, ⟨k, ?_⟩⟩
    have hqz : (q1 : ℤ) ≠ 0 := by positivity
    have := mul_right_cancel₀ hqz (show (2 * (b : ℤ) + q1 + a0) * q1 = (2 * q1 * k) * q1 by linarith)
    exact this
  · rintro ⟨rfl, k, hk⟩
    refine ⟨k, ?_⟩
    have : (2 * (b : ℝ) + q + a0) = 2 * q * k := by exact_mod_cast hk
    push_cast
    field_simp
    linarith

/-- Exactly one reduced residue `b` modulo `q` has `q ∣ b + a₀` (when `(a₀, q) = 1`). -/
lemma card_match0 {q : ℕ} (hq : 1 ≤ q) {a0 : ℤ} (ha : Int.gcd a0 q = 1) :
    ((cop q).filter (fun b : ℕ => (q : ℤ) ∣ (b : ℤ) + a0)).card = 1 := by
  rw [card_eq_one]
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hnn : 0 ≤ (-a0) % q := Int.emod_nonneg _ hq'.ne'
  have hlt : (-a0) % q < q := Int.emod_lt_of_pos _ hq'
  refine ⟨((-a0) % q).toNat, ?_⟩
  have hb0 : ((((-a0) % q).toNat : ℕ) : ℤ) = (-a0) % q := Int.toNat_of_nonneg hnn
  ext b
  simp only [cop, mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨⟨hb, _⟩, hdvd⟩
    have h1 : (b : ℤ) % q = (-a0) % q := by
      apply Int.emod_eq_emod_iff_emod_sub_eq_zero.2
      rw [sub_neg_eq_add]; exact Int.emod_eq_zero_of_dvd hdvd
    have hbq : (b : ℤ) % q = b := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)
    omega
  · rintro rfl
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : Int.gcd ((-a0) % q) q = 1 := by rw [Int.gcd_emod, Int.neg_gcd]; exact ha
      rw [← hb0, Int.gcd_natCast_natCast] at h1
      exact h1
    · rw [hb0]
      exact ⟨-((-a0) / q), by rw [Int.emod_def]; ring⟩

/-- Exactly one reduced residue `b` modulo odd `q` has `2q ∣ 2b + q + a₀` (when `(a₀, 2q) = 1`). -/
lemma card_match1 {q : ℕ} (hq : Odd q) {a0 : ℤ} (ha : Int.gcd a0 (2 * q : ℕ) = 1) :
    ((cop q).filter (fun b : ℕ => (2 * q : ℤ) ∣ 2 * (b : ℤ) + q + a0)).card = 1 := by
  have hq1 : 1 ≤ q := hq.pos
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq1
  -- a0 is odd
  have ha_odd : Odd a0 := by
    by_contra hev
    rw [Int.not_odd_iff_even] at hev
    have h2 : (2 : ℤ) ∣ Int.gcd a0 (2 * q : ℕ) := Int.dvd_coe_gcd (even_iff_two_dvd.1 hev)
      ⟨q, by push_cast; ring⟩
    rw [ha] at h2; norm_num at h2
  obtain ⟨j, hj⟩ := ha_odd
  obtain ⟨i, hi⟩ := hq
  -- c = (-a0 - q)/2 = -j - i - 1
  set c : ℤ := -j - i - 1
  have hc : 2 * c = -a0 - q := by simp only [c]; rw [hj, hi]; push_cast; ring
  have hnn : 0 ≤ c % q := Int.emod_nonneg _ hq'.ne'
  have hlt : c % q < q := Int.emod_lt_of_pos _ hq'
  have hb0 : (((c % q).toNat : ℕ) : ℤ) = c % q := Int.toNat_of_nonneg hnn
  rw [card_eq_one]
  refine ⟨(c % q).toNat, ?_⟩
  ext b
  simp only [cop, mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨⟨hb, _⟩, hdvd⟩
    -- 2q ∣ 2(b - c) ⇒ q ∣ b - c
    have h1 : (2 * q : ℤ) ∣ 2 * ((b : ℤ) - c) := by
      have : 2 * ((b : ℤ) - c) = 2 * (b : ℤ) + q + a0 := by linarith
      rw [this]; exact hdvd
    have h2 : (q : ℤ) ∣ (b : ℤ) - c := by
      obtain ⟨t, ht⟩ := h1; exact ⟨t, by linarith⟩
    have h3 : (b : ℤ) % q = c % q := Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd h2)
    have hbq : (b : ℤ) % q = b := Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hb)
    omega
  · rintro rfl
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · -- coprime: 2b ≡ -a0 (mod q)
      have hdiv : (q : ℤ) ∣ 2 * (c % q) + a0 := by
        refine ⟨-(2 * (c / q)) - 1, ?_⟩
        have := Int.emod_def c q
        linarith
      have hg : Int.gcd (c % q) q = 1 := by
        have hga : Int.gcd a0 q = 1 := by
          have h1 : (Int.gcd a0 q : ℤ) ∣ Int.gcd a0 (2 * q : ℕ) :=
            Int.dvd_coe_gcd (Int.gcd_dvd_left _ _) ((Int.gcd_dvd_right _ _).trans ⟨2, by push_cast; ring⟩)
          rw [ha] at h1
          exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h1
        obtain ⟨t, ht⟩ := hdiv
        have hdl : (Int.gcd (c % q) q : ℤ) ∣ c % q := Int.gcd_dvd_left _ _
        have hdr : (Int.gcd (c % q) q : ℤ) ∣ q := Int.gcd_dvd_right _ _
        have hda : (Int.gcd (c % q) q : ℤ) ∣ a0 := by
          have : a0 = q * t - 2 * (c % q) := by linarith
          rw [this]
          exact dvd_sub (dvd_mul_of_dvd_left hdr t) (dvd_mul_of_dvd_right hdl 2)
        have h2 : (Int.gcd (c % q) q : ℤ) ∣ Int.gcd a0 q := Int.dvd_coe_gcd hda hdr
        rw [hga] at h2
        exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h2
      rw [← hb0, Int.gcd_natCast_natCast] at hg
      exact hg
    · rw [hb0]
      refine ⟨-(c / q), ?_⟩
      have := Int.emod_def c q
      linarith

/-- If `M x ∈ ℤ` (`M ≥ 1`) and `x ∉ ℤ`, then `‖x‖ ≥ 1/M`. -/
lemma dZ_ge_of_mul_int {x : ℝ} {M : ℕ} (hM : 1 ≤ M) (hx : ∃ N : ℤ, x * M = N) (hnot : ¬ ∃ k : ℤ, x = k) :
    1 / (M : ℝ) ≤ dZ x := by
  obtain ⟨N, hN⟩ := hx
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set r := round x
  have hne : N - r * M ≠ 0 := by
    intro h
    apply hnot
    refine ⟨r, ?_⟩
    have : (N : ℝ) = r * M := by exact_mod_cast (sub_eq_zero.1 h)
    exact mul_right_cancel₀ hM0.ne' (by rw [hN, this])
  have h1 : (1 : ℝ) ≤ |((N - r * M : ℤ) : ℝ)| := by
    have := Int.one_le_abs hne
    exact_mod_cast this
  unfold dZ
  have h2 : ((N - r * M : ℤ) : ℝ) = (x - r) * M := by push_cast; rw [← hN]; ring
  rw [h2, abs_mul, abs_of_pos hM0] at h1
  rw [div_le_iff₀ hM0]; linarith

/-- `‖·‖` is 1-Lipschitz. -/
lemma dZ_sub_le (x y : ℝ) : dZ x - |y| ≤ dZ (x + y) := by
  unfold dZ
  have h1 : |x - round x| ≤ |x - round (x + y)| := round_le x _
  have h2 : |x - round (x + y)| ≤ |x + y - round (x + y)| + |y| := by
    calc |x - round (x + y)| = |(x + y - round (x + y)) - y| := by ring_nf
      _ ≤ |x + y - round (x + y)| + |y| := abs_sub _ _
  linarith

lemma card_Irange_le (X : ℝ) (hX : 2 ≤ X) : ((Irange X).card : ℝ) ≤ 2 * X := by
  unfold Irange
  rw [Nat.card_Icc]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : 3 * X / 4 ≤ (⌈3 * X / 4⌉₊ : ℝ) := Nat.le_ceil _
  rcases le_or_gt ⌈3 * X / 4⌉₊ (⌊2 * X⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h.le]; push_cast; linarith

lemma norm_v_le_card (X β : ℝ) : ‖v X β‖ ≤ (Irange X).card := by
  unfold v
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ee]

/-! ## The main (non-asymptotic) bound -/

/-- `μ(q)/φ(q)` as a real number. -/
noncomputable def cq (q : ℕ) : ℝ := (ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ)

lemma abs_cq_le (q : ℕ) : |cq q| ≤ 1 / (Nat.totient q : ℝ) := by
  unfold cq
  rw [abs_div, Nat.abs_cast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have := ArithmeticFunction.abs_moebius_le_one (n := q)
  exact_mod_cast this

section Main

variable (X Q α : ℝ) (q0 : ℕ) (a0 : ℤ)

/-- Per-modulus decomposition into the matching term and the non-matching sums. -/
lemma inner_decomp (q : ℕ) (hq : q ∈ Qset Q) (hq0 : 1 ≤ q0) (ha : Int.gcd a0 q0 = 1) :
    ∑ b ∈ cop q, (v X (α + b / q) - v X (α + b / q + 1 / 2)) =
      (((if q = q0 then 1 else 0) - (if q0 = 2 * q then 1 else 0) : ℝ) : ℂ) * v X (α - a0 / q0) +
      ∑ b ∈ (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k), v X (α + b / q) -
      ∑ b ∈ (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k),
        v X (α + b / q + 1 / 2) := by
  simp only [Qset, mem_filter, mem_Icc] at hq
  have hq1 : 1 ≤ q := hq.1.1
  have hqodd : Odd q := hq.2
  rw [sum_sub_distrib, ← sum_filter_add_sum_filter_not (cop q) (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k)
    (fun b : ℕ => v X (α + b / q)),
    ← sum_filter_add_sum_filter_not (cop q) (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k)
    (fun b : ℕ => v X (α + b / q + 1 / 2))]
  -- matching sums are multiples of v(β)
  have hm0 : ∑ b ∈ (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k), v X (α + b / q) =
      ((if q = q0 then 1 else 0 : ℝ) : ℂ) * v X (α - a0 / q0) := by
    have hv : ∀ b ∈ (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k),
        v X (α + b / q) = v X (α - a0 / q0) := by
      intro b hb
      obtain ⟨k, hk⟩ := (mem_filter.1 hb).2
      rw [show α + b / q = (α - a0 / q0) + k by rw [← hk]; ring, v_periodic]
    rw [sum_congr rfl hv, sum_const, nsmul_eq_mul]
    congr 1
    have hfilter : (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k) =
        (cop q).filter (fun b : ℕ => q = q0 ∧ (q : ℤ) ∣ (b : ℤ) + a0) := by
      apply filter_congr
      intro b hb
      exact match0_iff hq1 hq0 (mem_filter.1 hb).2 ha
    rw [hfilter]
    split_ifs with hqq
    · subst hqq
      simp only [true_and]
      rw [card_match0 hq1 ha]; simp
    · simp [hqq]
  have hm1 : ∑ b ∈ (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k),
      v X (α + b / q + 1 / 2) = ((if q0 = 2 * q then 1 else 0 : ℝ) : ℂ) * v X (α - a0 / q0) := by
    have hv : ∀ b ∈ (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k),
        v X (α + b / q + 1 / 2) = v X (α - a0 / q0) := by
      intro b hb
      obtain ⟨k, hk⟩ := (mem_filter.1 hb).2
      rw [show α + b / q + 1 / 2 = (α - a0 / q0) + k by rw [← hk]; ring, v_periodic]
    rw [sum_congr rfl hv, sum_const, nsmul_eq_mul]
    congr 1
    have hfilter : (cop q).filter (fun b : ℕ => ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k) =
        (cop q).filter (fun b : ℕ => q0 = 2 * q ∧ (2 * q : ℤ) ∣ 2 * (b : ℤ) + q + a0) := by
      apply filter_congr
      intro b hb
      exact match1_iff hqodd hq0 (mem_filter.1 hb).2 ha
    rw [hfilter]
    split_ifs with hqq
    · simp only [hqq, true_and]
      rw [card_match1 hqodd (by rw [← hqq]; exact ha)]; simp
    · simp [hqq]
  rw [hm0, hm1]
  push_cast
  ring

end Main

lemma mem_Qset {Q : ℝ} (hQ : 0 ≤ Q) {q : ℕ} : q ∈ Qset Q ↔ 1 ≤ q ∧ (q : ℝ) ≤ Q ∧ Odd q := by
  simp only [Qset, mem_filter, mem_Icc, Nat.le_floor_iff hQ, and_assoc]

lemma cq_two_mul {q : ℕ} (hq : Odd q) : cq (2 * q) = -cq q := by
  unfold cq
  have hcop : Nat.Coprime 2 q := (Nat.coprime_two_left).2 hq
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.totient_mul hcop,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, Nat.totient_two]
  push_cast; ring

lemma cq_four_mul (q : ℕ) : cq (2 * (2 * q)) = 0 := by
  unfold cq
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree]
  · simp
  · intro h
    have := h 2 ⟨q, by ring⟩
    exact absurd (Nat.isUnit_iff.1 this) (by norm_num)

/-- The total coefficient of `v(β)` in `S_Q` is `μ(q₀)/φ(q₀)`, except when `q₀ > Q`. -/
lemma coef_match {Q : ℝ} (hQ : 0 ≤ Q) {q0 : ℕ} (hq0 : 1 ≤ q0) :
    |cq q0 - ∑ q ∈ Qset Q, cq q * ((if q = q0 then 1 else 0) - (if q0 = 2 * q then 1 else 0))| ≤
      if Q < q0 then 1 / (Nat.totient q0 : ℝ) else 0 := by
  have hsplit : ∑ q ∈ Qset Q, cq q * ((if q = q0 then 1 else 0) - (if q0 = 2 * q then 1 else 0)) =
      (if q0 ∈ Qset Q then cq q0 else 0) -
        (if Even q0 ∧ q0 / 2 ∈ Qset Q then cq (q0 / 2) else 0) := by
    simp only [mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero]
    congr 1
    · rw [sum_ite_eq']
    · have : ∀ q, (q0 = 2 * q) ↔ (Even q0 ∧ q = q0 / 2) := by
        intro q; constructor
        · rintro rfl; exact ⟨even_two_mul q, by omega⟩
        · rintro ⟨⟨r, hr⟩, rfl⟩; omega
      simp only [this]
      by_cases he : Even q0
      · simp only [he, true_and]; rw [sum_ite_eq']
      · simp [he]
  rw [hsplit]
  have habs := abs_cq_le q0
  rcases Nat.even_or_odd q0 with ⟨q1, hq1⟩ | hodd
  · -- q0 even
    have hq0even : Even q0 := ⟨q1, hq1⟩
    have hnot : q0 ∉ Qset Q := fun h => (Nat.not_even_iff_odd.2 ((mem_Qset hQ).1 h).2.2) hq0even
    have hq1' : q0 / 2 = q1 := by omega
    have hq0eq : q0 = 2 * q1 := by omega
    simp only [hnot, if_false, hq0even, true_and, hq1', zero_sub]
    rcases Nat.even_or_odd q1 with ⟨q2, hq2⟩ | hq1odd
    · -- 4 ∣ q0: μ(q0) = 0
      have hnot1 : q1 ∉ Qset Q := fun h =>
        (Nat.not_even_iff_odd.2 ((mem_Qset hQ).1 h).2.2) ⟨q2, hq2⟩
      have h0 : cq q0 = 0 := by rw [hq0eq, show q1 = 2 * q2 by omega]; exact cq_four_mul q2
      simp only [hnot1, if_false, neg_zero, sub_zero, h0, abs_zero]
      split_ifs <;> positivity
    · by_cases hin : q1 ∈ Qset Q
      · simp only [hin, if_true]
        rw [hq0eq, cq_two_mul hq1odd]; simp only [sub_neg_eq_add, neg_add_cancel, abs_zero]
        split_ifs <;> positivity
      · simp only [hin, if_false, neg_zero, sub_zero]
        have hgt : Q < q0 := by
          have : ¬ (q1 : ℝ) ≤ Q := fun h => hin ((mem_Qset hQ).2 ⟨by omega, h, hq1odd⟩)
          push_neg at this
          have : (q1 : ℝ) ≤ q0 := by exact_mod_cast (show q1 ≤ q0 by omega)
          linarith
        rw [if_pos hgt]; exact habs
  · -- q0 odd
    have hnoteven : ¬ Even q0 := Nat.not_even_iff_odd.2 hodd
    simp only [hnoteven, false_and, if_false, sub_zero]
    by_cases hin : q0 ∈ Qset Q
    · simp only [hin, if_true, sub_self, abs_zero]; split_ifs <;> positivity
    · simp only [hin, if_false, sub_zero]
      have hgt : Q < q0 := by
        have : ¬ (q0 : ℝ) ≤ Q := fun h => hin ((mem_Qset hQ).2 ⟨hq0, h, hodd⟩)
        push_neg at this; exact this
      rw [if_pos hgt]; exact habs

/-- The non-matching rationals of one modulus contribute at most `4 q q₀ + q (1 + log q)`. -/
lemma nonmatch_sum (X α : ℝ) (q0 : ℕ) (a0 : ℤ) (hX : 2 ≤ X) (hq0 : 1 ≤ q0)
    (hα : |α - a0 / q0| ≤ 1 / (q0 * Real.sqrt X)) (q : ℕ) (hq : 1 ≤ q) (hqX : 4 * (q : ℝ) ≤ Real.sqrt X)
    (c : ℝ) (M : ℕ) (hM : 1 ≤ M) (hM2 : (M : ℝ) ≤ 2 * q * q0)
    (hint : ∀ b : ℕ, ∃ N : ℤ, ((b : ℝ) / q + c + a0 / q0) * M = N) :
    ‖∑ b ∈ (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + c + a0 / q0 = k), v X (α + c + b / q)‖ ≤
      4 * q * q0 + q * (1 + Real.log q) := by
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq
  have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hq0
  have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 (by linarith)
  set η : ℝ := 1 / (4 * q * q0)
  have hη : 0 < η := by positivity
  set B := (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + c + a0 / q0 = k)
  have hBsub : B ⊆ range q := (filter_subset _ _).trans (filter_subset _ _)
  have hβ : |α - a0 / q0| ≤ 1 / (4 * q * q0) := by
    refine hα.trans (one_div_le_one_div_of_le (by positivity) ?_)
    calc 4 * (q : ℝ) * q0 = q0 * (4 * q) := by ring
      _ ≤ q0 * Real.sqrt X := mul_le_mul_of_nonneg_left hqX hq0r.le
  have hdist : ∀ b ∈ B, η ≤ dZ (α + c + b / q) := by
    intro b hb
    have hnot := (mem_filter.1 hb).2
    have h1 : 1 / (M : ℝ) ≤ dZ ((b : ℝ) / q + c + a0 / q0) := dZ_ge_of_mul_int hM (hint b) hnot
    have h2 : 1 / (2 * q * q0 : ℝ) ≤ 1 / (M : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hM) hM2
    have h3 := dZ_sub_le ((b : ℝ) / q + c + a0 / q0) (α - a0 / q0)
    rw [show (b : ℝ) / q + c + a0 / q0 + (α - a0 / q0) = α + c + b / q by ring] at h3
    have h4 : 1 / (2 * q * q0 : ℝ) - 1 / (4 * q * q0) = 1 / (4 * q * q0) := by field_simp; ring
    simp only [η]; linarith
  have hnz : ∀ b ∈ B, 0 < dZ (α + c + b / q) := fun b hb => lt_of_lt_of_le hη (hdist b hb)
  calc ‖∑ b ∈ B, v X (α + c + b / q)‖ ≤ ∑ b ∈ B, ‖v X (α + c + b / q)‖ := norm_sum_le _ _
    _ ≤ ∑ b ∈ B, 1 / (2 * dZ (α + c + b / q)) := sum_le_sum (fun b hb => norm_v_le X _ (hnz b hb))
    _ ≤ 1 / η + q * (1 + Real.log q) := spacing_sum (α + c) q hq η hη B hBsub hdist
    _ = 4 * q * q0 + q * (1 + Real.log q) := by simp only [η]; field_simp

/-- **Main bound (non-asymptotic).** For a Dirichlet rational `a₀/q₀` of `α`
(`|α - a₀/q₀| ≤ 1/(q₀√X)`, `(a₀,q₀) = 1`) and `4Q ≤ √X`:
`|S - S_Q| ≤ |S - μ(q₀)/φ(q₀) v(β)| + 1_{q₀ > Q} 2X/φ(q₀) + Σ_{q ≤ Q odd} 2(4qq₀ + q(1 + log q))/φ(q)`. -/
theorem S_sub_SQ_le (X Q α : ℝ) (q0 : ℕ) (a0 : ℤ) (hX : 2 ≤ X) (hQ0 : 0 ≤ Q)
    (hQX : 4 * Q ≤ Real.sqrt X) (hq0 : 1 ≤ q0) (ha : Int.gcd a0 q0 = 1)
    (hα : |α - a0 / q0| ≤ 1 / (q0 * Real.sqrt X)) :
    ‖S X α - SQ X Q α‖ ≤ ‖S X α - (cq q0 : ℂ) * v X (α - a0 / q0)‖ +
      (if Q < q0 then 1 / (Nat.totient q0 : ℝ) else 0) * (2 * X) +
      ∑ q ∈ Qset Q, 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q))) := by
  set β := α - a0 / q0
  set A : ℕ → ℝ := fun q => (if q = q0 then 1 else 0) - (if q0 = 2 * q then 1 else 0)
  set N0 : ℕ → ℂ := fun q => ∑ b ∈ (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + a0 / q0 = k),
    v X (α + b / q)
  set N1 : ℕ → ℂ := fun q => ∑ b ∈ (cop q).filter (fun b : ℕ => ¬ ∃ k : ℤ, (b : ℝ) / q + 1 / 2 + a0 / q0 = k),
    v X (α + b / q + 1 / 2)
  set Mc : ℝ := ∑ q ∈ Qset Q, cq q * A q
  have hSQ : SQ X Q α = (Mc : ℂ) * v X β + ∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q) := by
    rw [SQ_expand]
    have : ∀ q ∈ Qset Q, (((ArithmeticFunction.moebius q : ℝ) / (Nat.totient q : ℝ) : ℝ) : ℂ) *
        ∑ b ∈ cop q, (v X (α + b / q) - v X (α + b / q + 1 / 2)) =
        ((cq q * A q : ℝ) : ℂ) * v X β + (cq q : ℂ) * (N0 q - N1 q) := by
      intro q hq
      rw [inner_decomp X Q α q0 a0 q hq hq0 ha]
      simp only [cq, A, N0, N1, β]
      push_cast; ring
    rw [sum_congr rfl this, sum_add_distrib, ← sum_mul]
    simp only [Mc]; push_cast; rfl
  have hdecomp : S X α - SQ X Q α = (S X α - (cq q0 : ℂ) * v X β) + ((cq q0 - Mc : ℝ) : ℂ) * v X β -
      ∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q) := by
    rw [hSQ]; push_cast; ring
  rw [hdecomp]
  have hcoef := coef_match hQ0 hq0 (Q := Q)
  have hvβ : ‖v X β‖ ≤ 2 * X := (norm_v_le_card X β).trans (card_Irange_le X hX)
  have h2 : ‖((cq q0 - Mc : ℝ) : ℂ) * v X β‖ ≤ (if Q < q0 then 1 / (Nat.totient q0 : ℝ) else 0) * (2 * X) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hcoef hvβ (norm_nonneg _) (by split_ifs <;> positivity)
  have h3 : ‖∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q)‖ ≤
      ∑ q ∈ Qset Q, 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q))) := by
    refine (norm_sum_le _ _).trans (sum_le_sum (fun q hq => ?_))
    have hqm := (mem_Qset hQ0).1 hq
    have hq1 : 1 ≤ q := hqm.1
    have hqX : 4 * (q : ℝ) ≤ Real.sqrt X := by linarith [hqm.2.1]
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hq0
    have hN0 : ‖N0 q‖ ≤ 4 * q * q0 + q * (1 + Real.log q) := by
      have := nonmatch_sum X α q0 a0 hX hq0 hα q hq1 hqX 0 (q * q0) (Nat.one_le_iff_ne_zero.2 (by positivity))
        (by push_cast; nlinarith)
        (fun b => ⟨b * q0 + a0 * q, by push_cast; field_simp; ring⟩)
      simp only [add_zero] at this
      exact this
    have hN1 : ‖N1 q‖ ≤ 4 * q * q0 + q * (1 + Real.log q) := by
      have := nonmatch_sum X α q0 a0 hX hq0 hα q hq1 hqX (1 / 2) (2 * q * q0)
        (Nat.one_le_iff_ne_zero.2 (by positivity)) (le_of_eq (by push_cast; ring))
        (fun b => ⟨2 * b * q0 + q * q0 + 2 * a0 * q, by push_cast; field_simp⟩)
      simp only [N1]
      rw [show (fun b : ℕ => v X (α + b / q + 1 / 2)) = (fun b : ℕ => v X (α + 1 / 2 + b / q)) by
        funext b; ring_nf]
      exact this
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |cq q| * ‖N0 q - N1 q‖ ≤ 1 / (Nat.totient q : ℝ) * (‖N0 q‖ + ‖N1 q‖) :=
          mul_le_mul (abs_cq_le q) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q))) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
  calc ‖(S X α - (cq q0 : ℂ) * v X β) + ((cq q0 - Mc : ℝ) : ℂ) * v X β -
        ∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q)‖
      ≤ ‖(S X α - (cq q0 : ℂ) * v X β) + ((cq q0 - Mc : ℝ) : ℂ) * v X β‖ +
          ‖∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q)‖ := norm_sub_le _ _
    _ ≤ ‖S X α - (cq q0 : ℂ) * v X β‖ + ‖((cq q0 - Mc : ℝ) : ℂ) * v X β‖ +
          ‖∑ q ∈ Qset Q, (cq q : ℂ) * (N0 q - N1 q)‖ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr

/-- **Dirichlet's approximation theorem** at level `√X`, in reduced form. -/
lemma dirichlet_sqrt (α X : ℝ) (hX : 1 ≤ X) :
    ∃ q0 : ℕ, ∃ a0 : ℤ, 1 ≤ q0 ∧ (q0 : ℝ) ≤ Real.sqrt X ∧ Int.gcd a0 q0 = 1 ∧
      |α - a0 / q0| ≤ 1 / (q0 * Real.sqrt X) := by
  set n := ⌊Real.sqrt X⌋₊
  have hsX : 1 ≤ Real.sqrt X := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX
  have hn : 0 < n := Nat.floor_pos.2 hsX
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le α hn
  set r : ℚ := (j : ℚ) / k
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have hrdiv : r = Rat.divInt j k := by simp only [r]; rw [Rat.divInt_eq_div]
  have hden_dvd : (r.den : ℤ) ∣ k := by rw [hrdiv]; exact Rat.den_dvd j k
  have hden_le : (r.den : ℤ) ≤ k := Int.le_of_dvd hk0 hden_dvd
  have hcast : ((r.num : ℝ) / (r.den : ℝ)) = (j : ℝ) / k := by
    rw [← Rat.cast_def]; simp only [r]; push_cast; rfl
  refine ⟨r.den, r.num, r.den_pos, ?_, ?_, ?_⟩
  · have h1 : (r.den : ℝ) ≤ k := by exact_mod_cast hden_le
    have h2 : (k : ℝ) ≤ n := by exact_mod_cast hkn
    have h3 : (n : ℝ) ≤ Real.sqrt X := Nat.floor_le (by positivity)
    linarith
  · rw [Int.gcd, Int.natAbs_natCast]; exact r.reduced
  · rw [hcast]
    have hden0 : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
    have h1 : (r.den : ℝ) ≤ k := by exact_mod_cast hden_le
    have h2 : Real.sqrt X ≤ n + 1 := by
      have := Nat.lt_floor_add_one (Real.sqrt X); linarith
    have heq : α - j / k = (k * α - j) / k := by field_simp
    rw [heq, abs_div, abs_of_pos hk0']
    calc |(k : ℝ) * α - j| / k ≤ (1 / (n + 1)) / k := div_le_div_of_nonneg_right hjk hk0'.le
      _ = 1 / (k * (n + 1)) := by field_simp
      _ ≤ 1 / (r.den * Real.sqrt X) := by
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul h1 h2 (by positivity) hk0'.le

/-- **Proposition 8.7 (ii), deduction from (i).** For `0 < δ < 1/4` and every
`ε > 0`, eventually `sup_α |S(α) - S_Q(α)| ≤ X^{3/4 + δ + ε}` with `Q = X^{1/4 - δ}`. -/
theorem prop_fixed_grh_ii_of_local (hLocal : FixedLocalBound) (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ ε > 0, ∀ᶠ X in atTop, ∀ α : ℝ,
      ‖S X α - SQ X (X ^ ((1 : ℝ) / 4 - δ)) α‖ ≤ X ^ ((3 : ℝ) / 4 + δ + ε) := by
  intro ε hε
  set ε' := min (ε / 2) (1 / 2) with hε'def
  have hε'0 : 0 < ε' := lt_min (by positivity) (by norm_num)
  have hε'1 : ε' ≤ 1 / 2 := min_le_right _ _
  have hε'2 : ε' ≤ ε / 2 := min_le_left _ _
  obtain ⟨c, hc, hφ⟩ := Erdos10.Totient.totient_ge ε' hε'0
  obtain ⟨C1, hC1, hi⟩ := hLocal
  set t := (δ + ε) / 4
  have ht : 0 < t := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 + δ by positivity)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < (δ + ε) / 2 by positivity)).eventually_ge_atTop (3 * C1 / t ^ 2),
    (tendsto_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).eventually_ge_atTop (6 / c),
    (tendsto_rpow_atTop (show (0 : ℝ) < ε / 2 by positivity)).eventually_ge_atTop (42 / c)]
    with X hX hE2 hE3 hE4 hE5
  intro α
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  set Q := X ^ ((1 : ℝ) / 4 - δ)
  have hQ0 : 0 ≤ Q := by positivity
  have hsX : Real.sqrt X = X ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow X
  have hQX : 4 * Q ≤ Real.sqrt X := by
    rw [hsX]
    have : X ^ ((1 : ℝ) / 2) = Q * X ^ ((1 : ℝ) / 4 + δ) := by
      simp only [Q]; rw [← Real.rpow_add hX0]; ring_nf
    rw [this]; nlinarith
  obtain ⟨q0, a0, hq0, hq0X, ha, hα⟩ := dirichlet_sqrt α X hX1
  have hmain := S_sub_SQ_le X Q α q0 a0 hX hQ0 hQX hq0 ha hα
  -- T1
  have hT1 : ‖S X α - (cq q0 : ℂ) * v X (α - a0 / q0)‖ ≤ C1 * X ^ ((3 : ℝ) / 4) * Real.log X ^ 2 := by
    have := hi X hX α q0 hq0 hq0X a0 ha hα
    simpa [cq] using this
  -- T2
  have hT2 : (if Q < q0 then 1 / (Nat.totient q0 : ℝ) else 0) * (2 * X) ≤
      2 / c * X ^ ((3 : ℝ) / 4 + δ + ε' / 4) := by
    split_ifs with hQq
    · have h1 : c * (q0 : ℝ) ^ (1 - ε') ≤ Nat.totient q0 := hφ q0 hq0
      have h2 : Q ^ (1 - ε') ≤ (q0 : ℝ) ^ (1 - ε') :=
        Real.rpow_le_rpow hQ0 hQq.le (by linarith)
      have hQpos : 0 < Q ^ (1 - ε') := by
        have : 0 < Q := Real.rpow_pos_of_pos hX0 _
        positivity
      have h3 : 1 / (Nat.totient q0 : ℝ) ≤ 1 / (c * Q ^ (1 - ε')) :=
        one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have h4 : X / Q ^ (1 - ε') = X ^ ((1 : ℝ) + ((1 : ℝ) / 4 - δ) * (ε' - 1)) := by
        simp only [Q]
        rw [← Real.rpow_mul hX0.le, Real.rpow_add hX0, Real.rpow_one,
          show ((1 : ℝ) / 4 - δ) * (ε' - 1) = -(((1 : ℝ) / 4 - δ) * (1 - ε')) by ring, Real.rpow_neg hX0.le]
        field_simp
      have h5 : X ^ ((1 : ℝ) + ((1 : ℝ) / 4 - δ) * (ε' - 1)) ≤ X ^ ((3 : ℝ) / 4 + δ + ε' / 4) :=
        Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
      calc 1 / (Nat.totient q0 : ℝ) * (2 * X) ≤ 1 / (c * Q ^ (1 - ε')) * (2 * X) :=
            mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = 2 / c * (X / Q ^ (1 - ε')) := by field_simp
        _ ≤ 2 / c * X ^ ((3 : ℝ) / 4 + δ + ε' / 4) := by rw [h4]; gcongr
    · rw [zero_mul]; positivity
  -- T3
  have hT3 : ∑ q ∈ Qset Q, 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q))) ≤
      14 / c * X ^ ((3 : ℝ) / 4 + ε' / 4) := by
    have hlogX : Real.log X ≤ 2 * Real.sqrt X := by
      have := Real.log_le_rpow_div hX0.le (show (0 : ℝ) < 1 / 2 by norm_num)
      rw [hsX]; linarith
    have hsX1 : 1 ≤ Real.sqrt X := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hX1
    have hQX' : Q ≤ X := by
      simp only [Q]
      calc X ^ ((1 : ℝ) / 4 - δ) ≤ X ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
        _ = X := Real.rpow_one X
    have hterm : ∀ q ∈ Qset Q, 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q))) ≤
        Q ^ ε' / c * (14 * Real.sqrt X) := by
      intro q hq
      have hqm := (mem_Qset hQ0).1 hq
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hqm.1
      have hqQ : (q : ℝ) ≤ Q := hqm.2.1
      have hφq : c * (q : ℝ) ^ (1 - ε') ≤ Nat.totient q := hφ q hqm.1
      have hqpow : 0 < (q : ℝ) ^ (1 - ε') := by positivity
      have h1 : (q : ℝ) / Nat.totient q ≤ (q : ℝ) ^ ε' / c := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hφq) hc]
        calc (q : ℝ) * c = (q : ℝ) ^ ε' * (c * (q : ℝ) ^ (1 - ε')) := by
              rw [show (q : ℝ) ^ ε' * (c * (q : ℝ) ^ (1 - ε')) = c * ((q : ℝ) ^ ε' * (q : ℝ) ^ (1 - ε')) by ring,
                ← Real.rpow_add (by linarith), show ε' + (1 - ε') = 1 by ring, Real.rpow_one]; ring
          _ ≤ (q : ℝ) ^ ε' * Nat.totient q := mul_le_mul_of_nonneg_left hφq (by positivity)
      have h2 : (q : ℝ) ^ ε' ≤ Q ^ ε' := Real.rpow_le_rpow (by linarith) hqQ hε'0.le
      have h3 : Real.log q ≤ Real.log X := Real.log_le_log (by linarith) (hqQ.trans hQX')
      have h4 : 4 * (q0 : ℝ) + 1 + Real.log q ≤ 7 * Real.sqrt X := by linarith
      have hlogq : 0 ≤ Real.log q := Real.log_nonneg hq1
      calc 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q)))
          = (q : ℝ) / Nat.totient q * (2 * (4 * q0 + 1 + Real.log q)) := by ring
        _ ≤ Q ^ ε' / c * (2 * (7 * Real.sqrt X)) := by
            apply mul_le_mul (h1.trans (div_le_div_of_nonneg_right h2 hc.le)) (by linarith)
              (by positivity) (by positivity)
        _ = Q ^ ε' / c * (14 * Real.sqrt X) := by ring
    have hcard : ((Qset Q).card : ℝ) ≤ Q := by
      have : (Qset Q).card ≤ ⌊Q⌋₊ := by
        calc (Qset Q).card ≤ (Icc 1 ⌊Q⌋₊).card := card_le_card (filter_subset _ _)
          _ = ⌊Q⌋₊ := by simp
      calc ((Qset Q).card : ℝ) ≤ ⌊Q⌋₊ := by exact_mod_cast this
        _ ≤ Q := Nat.floor_le hQ0
    have hexp : Q * Q ^ ε' * Real.sqrt X ≤ X ^ ((3 : ℝ) / 4 + ε' / 4) := by
      have : Q * Q ^ ε' * Real.sqrt X = X ^ (((1 : ℝ) / 4 - δ) * (1 + ε') + 1 / 2) := by
        simp only [Q]
        rw [hsX, ← Real.rpow_mul hX0.le, ← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
      rw [this]
      exact Real.rpow_le_rpow_of_exponent_le hX1 (by nlinarith)
    calc ∑ q ∈ Qset Q, 1 / (Nat.totient q : ℝ) * (2 * (4 * q * q0 + q * (1 + Real.log q)))
        ≤ ∑ q ∈ Qset Q, Q ^ ε' / c * (14 * Real.sqrt X) := sum_le_sum hterm
      _ = (Qset Q).card * (Q ^ ε' / c * (14 * Real.sqrt X)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Q * (Q ^ ε' / c * (14 * Real.sqrt X)) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = 14 / c * (Q * Q ^ ε' * Real.sqrt X) := by ring
      _ ≤ 14 / c * X ^ ((3 : ℝ) / 4 + ε' / 4) := by gcongr
  -- final comparison
  have hF1 : C1 * X ^ ((3 : ℝ) / 4) * Real.log X ^ 2 ≤ X ^ ((3 : ℝ) / 4 + δ + ε) / 3 := by
    have hl := Real.log_le_rpow_div hX0.le ht
    have hl0 : 0 ≤ Real.log X := Real.log_nonneg hX1
    have hl2 : Real.log X ^ 2 ≤ X ^ ((δ + ε) / 2) / t ^ 2 := by
      calc Real.log X ^ 2 ≤ (X ^ t / t) ^ 2 := pow_le_pow_left₀ hl0 hl 2
        _ = X ^ ((δ + ε) / 2) / t ^ 2 := by
            rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; congr 2; simp only [t]; ring
    have hsplit : X ^ ((3 : ℝ) / 4 + δ + ε) = X ^ ((3 : ℝ) / 4) * (X ^ ((δ + ε) / 2) * X ^ ((δ + ε) / 2)) := by
      rw [← Real.rpow_add hX0, ← Real.rpow_add hX0]; ring_nf
    rw [hsplit]
    have hA : 0 < X ^ ((3 : ℝ) / 4) := by positivity
    have hB : 0 < X ^ ((δ + ε) / 2) := by positivity
    have : C1 * Real.log X ^ 2 ≤ X ^ ((δ + ε) / 2) * X ^ ((δ + ε) / 2) / 3 := by
      calc C1 * Real.log X ^ 2 ≤ C1 * (X ^ ((δ + ε) / 2) / t ^ 2) := by gcongr
        _ = (3 * C1 / t ^ 2) * X ^ ((δ + ε) / 2) / 3 := by ring
        _ ≤ X ^ ((δ + ε) / 2) * X ^ ((δ + ε) / 2) / 3 := by gcongr
    calc C1 * X ^ ((3 : ℝ) / 4) * Real.log X ^ 2 = X ^ ((3 : ℝ) / 4) * (C1 * Real.log X ^ 2) := by ring
      _ ≤ X ^ ((3 : ℝ) / 4) * (X ^ ((δ + ε) / 2) * X ^ ((δ + ε) / 2) / 3) := by gcongr
      _ = _ := by ring
  have hF2 : 2 / c * X ^ ((3 : ℝ) / 4 + δ + ε' / 4) ≤ X ^ ((3 : ℝ) / 4 + δ + ε) / 3 := by
    have h1 : X ^ ((3 : ℝ) / 4 + δ + ε' / 4) * X ^ (ε / 2) ≤ X ^ ((3 : ℝ) / 4 + δ + ε) := by
      rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hpos : 0 < X ^ ((3 : ℝ) / 4 + δ + ε' / 4) := by positivity
    calc 2 / c * X ^ ((3 : ℝ) / 4 + δ + ε' / 4) = X ^ ((3 : ℝ) / 4 + δ + ε' / 4) * (6 / c) / 3 := by ring
      _ ≤ X ^ ((3 : ℝ) / 4 + δ + ε' / 4) * X ^ (ε / 2) / 3 := by gcongr
      _ ≤ X ^ ((3 : ℝ) / 4 + δ + ε) / 3 := by gcongr
  have hF3 : 14 / c * X ^ ((3 : ℝ) / 4 + ε' / 4) ≤ X ^ ((3 : ℝ) / 4 + δ + ε) / 3 := by
    have h1 : X ^ ((3 : ℝ) / 4 + ε' / 4) * X ^ (ε / 2) ≤ X ^ ((3 : ℝ) / 4 + δ + ε) := by
      rw [← Real.rpow_add hX0]; exact Real.rpow_le_rpow_of_exponent_le hX1 (by linarith)
    have hpos : 0 < X ^ ((3 : ℝ) / 4 + ε' / 4) := by positivity
    calc 14 / c * X ^ ((3 : ℝ) / 4 + ε' / 4) = X ^ ((3 : ℝ) / 4 + ε' / 4) * (42 / c) / 3 := by ring
      _ ≤ X ^ ((3 : ℝ) / 4 + ε' / 4) * X ^ (ε / 2) / 3 := by gcongr
      _ ≤ X ^ ((3 : ℝ) / 4 + δ + ε) / 3 := by gcongr
  linarith

/-- **Proposition 8.7 (ii)** from the unrestricted named input, for compatibility. -/
theorem prop_fixed_grh_ii (hGRH : GRHMajorArc) (δ : ℝ) (hδ : 0 < δ) (hδ4 : δ < 1 / 4) :
    ∀ ε > 0, ∀ᶠ X in atTop, ∀ α : ℝ,
      ‖S X α - SQ X (X ^ ((1 : ℝ) / 4 - δ)) α‖ ≤ X ^ ((3 : ℝ) / 4 + δ + ε) :=
  prop_fixed_grh_ii_of_local (prop_fixed_grh_i hGRH) δ hδ hδ4

end Erdos10.GRH
