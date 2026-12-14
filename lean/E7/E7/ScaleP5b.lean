import E7.ScaleP5
import E7.ScaleB

/-!
# E7 / Theorem 8.6, piece P5 (ii): the model off the arcs

`p5_floor_ii`: `|S_Q(α)| ≤ K(X/Q) log²X log log X` when `|2α − a/q| > Q/(qX)` for all `q ≤ Q`, modulo the
named inputs `Vinogradov` (Vinogradov's lemma) and `MertensIII`. Route: the divisor form
`Λ_Q(m) = 2·1_{m odd} Σ_{d∣m, d≤Q odd} w_d` (`lamQ_divisor_form`, from `c_q(m) = Σ_{d∣(q,m)} μ(q/d)d`),
`|w_d| ≤ (d/φ(d)) Σ_{e≤Q} μ²(e)/φ(e)` (`w_bound`), the odd multiples of `d` in `I'` as an arithmetic
progression of difference `2d` (`ap_sum_le`), Dirichlet's approximation `2α ≈ a/q`, `q ≤ X/Q`, which the
off-arc condition forces to have `q > Q`, and Vinogradov's lemma for `Σ_{d≤Q} min(X/d, ‖2dα‖⁻¹)`.
-/

open Finset Filter Real

namespace E7.Scale

open E7.Char

/-! ## Odd multiples of `d` in an interval -/

lemma odd_mul_iff {d m : ℕ} (hd : Odd d) : (Odd m ∧ d ∣ m) ↔ ∃ j, m = d * (2 * j + 1) := by
  constructor
  · rintro ⟨hm, c, rfl⟩
    have hc : Odd c := (Nat.odd_mul.mp hm).2
    obtain ⟨j, rfl⟩ := hc
    exact ⟨j, by ring⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Nat.odd_mul.mpr ⟨hd, ⟨j, by ring⟩⟩, dvd_mul_right d _⟩

lemma inj_odd {d : ℕ} (hd : 0 < d) : Function.Injective (fun j : ℕ => d * (2 * j + 1)) := by
  intro i j h
  have := Nat.eq_of_mul_eq_mul_left hd h
  omega

/-- `j ↦ d(2j+1)` -/
def oddEmb {d : ℕ} (hd : 0 < d) : ℕ ↪ ℕ := ⟨fun j => d * (2 * j + 1), inj_odd hd⟩

/-- the odd multiples of `d` in `[A, B]` are `d(2j+1)`, `j ∈ [j₀, j₁)` -/
lemma odd_mult_eq (d A B : ℕ) (hd : Odd d) :
    (Icc A B).filter (fun m => Odd m ∧ d ∣ m) =
      (Ico ((A + d - 1) / (2 * d)) ((B + d) / (2 * d))).map (oddEmb hd.pos) := by
  have hd0 : 0 < d := hd.pos
  have h2d : 0 < 2 * d := by omega
  ext m
  simp only [mem_filter, mem_Icc, Finset.mem_map, mem_Ico, oddEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨hA, hB⟩, hmd⟩
    obtain ⟨j, rfl⟩ := (odd_mul_iff hd).1 hmd
    refine ⟨j, ⟨?_, ?_⟩, rfl⟩
    · rw [Nat.div_le_iff_le_mul_add_pred h2d]
      have : d * (2 * j + 1) = 2 * d * j + d := by ring
      omega
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h2d]
      have : d * (2 * j + 1) = 2 * d * j + d := by ring
      have : (j + 1) * (2 * d) = 2 * d * j + 2 * d := by ring
      omega
  · rintro ⟨j, ⟨hj0, hj1⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, (odd_mul_iff hd).2 ⟨j, rfl⟩⟩
    · rw [Nat.div_le_iff_le_mul_add_pred h2d] at hj0
      have : d * (2 * j + 1) = 2 * d * j + d := by ring
      omega
    · rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le h2d] at hj1
      have : d * (2 * j + 1) = 2 * d * j + d := by ring
      have : (j + 1) * (2 * d) = 2 * d * j + 2 * d := by ring
      omega

/-- the AP sum: `‖Σ_{m∈[A,B], m odd, d∣m} e(mα)‖ ≤ 1/|sin(2πdα)|` (when the sine is nonzero) and `≤ (B−A)/(2d) + 1` -/
lemma ap_sum_le (d A B : ℕ) (hd : Odd d) (hAB : A ≤ B) (α : ℝ) :
    ‖∑ m ∈ (Icc A B).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ ≤ ((B : ℝ) - A) / (2 * d) + 1 ∧
      (Real.sin (Real.pi * (2 * d * α)) ≠ 0 →
        ‖∑ m ∈ (Icc A B).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ ≤ 1 / |Real.sin (Real.pi * (2 * d * α))|) := by
  have hd0 : 0 < d := hd.pos
  have h2d : 0 < 2 * d := by omega
  set j₀ := (A + d - 1) / (2 * d)
  set j₁ := (B + d) / (2 * d)
  rw [odd_mult_eq d A B hd, sum_map]
  simp only [oddEmb, Function.Embedding.coeFn_mk]
  have hj₁ : j₁ * (2 * d) ≤ B + d := Nat.div_mul_le_self _ _
  have hj₀ : A + d - 1 < (j₀ + 1) * (2 * d) := by
    have := Nat.lt_div_mul_add (a := A + d - 1) h2d
    rw [add_mul, one_mul]; exact this
  constructor
  · calc ‖∑ j ∈ Ico j₀ j₁, ee (((d * (2 * j + 1) : ℕ) : ℝ) * α)‖
        ≤ ∑ j ∈ Ico j₀ j₁, ‖ee (((d * (2 * j + 1) : ℕ) : ℝ) * α)‖ := norm_sum_le _ _
      _ = ((j₁ - j₀ : ℕ) : ℝ) := by simp [norm_ee]
      _ ≤ ((B : ℝ) - A) / (2 * d) + 1 := by
          have hdr : (0 : ℝ) < 2 * d := by exact_mod_cast h2d
          rcases le_or_gt j₁ j₀ with h | h
          · rw [Nat.sub_eq_zero_of_le h]; simp
            have : (A : ℝ) ≤ B := by exact_mod_cast hAB
            have : 0 ≤ ((B : ℝ) - A) / (2 * d) := div_nonneg (by linarith) hdr.le
            linarith
          · rw [Nat.cast_sub h.le]
            have h1 : ((j₁ : ℕ) : ℝ) * (2 * d) ≤ B + d := by exact_mod_cast hj₁
            have h2 : (A : ℝ) + d ≤ ((j₀ : ℝ) + 1) * (2 * d) := by
              have : A + d ≤ (j₀ + 1) * (2 * d) := by omega
              exact_mod_cast this
            rw [div_add_one hdr.ne', le_div_iff₀ hdr]
            nlinarith
  · intro hs
    have e : ∀ y : ℕ, ee (((d * (2 * (j₀ + y) + 1) : ℕ) : ℝ) * α) =
        ee (((d * (2 * j₀ + 1) : ℕ) : ℝ) * α) * ee ((2 * d * α) * y) := by
      intro y; rw [← ee_add]; congr 1; push_cast; ring
    have h1 : ∑ j ∈ Ico j₀ j₁, ee (((d * (2 * j + 1) : ℕ) : ℝ) * α) =
        ee (((d * (2 * j₀ + 1) : ℕ) : ℝ) * α) * ∑ y ∈ range (j₁ - j₀), ee ((2 * d * α) * y) := by
      rw [Finset.sum_Ico_eq_sum_range, mul_sum]
      exact sum_congr rfl (fun y _ => e y)
    rw [h1, norm_mul, norm_ee, one_mul]
    exact norm_geom_ee_le _ hs _

/-! ## The divisor form of `Λ_Q` -/

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-- `w_d = Σ_{q ≤ Q odd, d ∣ q} μ(q)μ(q/d)·d/φ(q)` -/
noncomputable def wQ (Q d : ℕ) : ℝ :=
  ∑ q ∈ ((Icc 1 Q).filter Odd).filter (fun q => d ∣ q),
    (μ q : ℝ) * (μ (q / d) : ℝ) * d / Nat.totient q

lemma cq_divisors (q m : ℕ) (hq : 0 < q) :
    E7.LS.cq q m = ∑ d ∈ q.divisors.filter (· ∣ m), (μ (q / d) : ℝ) * d := by
  rw [cq_eq m q hq, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun i j => ((μ : ArithmeticFunction ℝ) i) * Em m j), sum_filter]
  refine sum_congr rfl (fun d _ => ?_)
  simp only [intCoe_apply, Em_apply]
  split_ifs <;> simp

/-- **divisor form**: `Λ_Q(m) = 2·1_{m odd} Σ_{d ≤ Q odd, d ∣ m} w_d` -/
theorem lamQ_divisor_form (Q m : ℕ) :
    E7.LS.LamQ Q m = if Odd m then 2 * ∑ d ∈ ((Icc 1 Q).filter Odd).filter (· ∣ m), wQ Q d else 0 := by
  unfold E7.LS.LamQ
  split_ifs with hm
  · congr 1
    have h1 : ∀ q ∈ (Icc 1 Q).filter Odd, (μ q : ℝ) * E7.LS.cq q m / Nat.totient q =
        ∑ d ∈ q.divisors.filter (· ∣ m), (μ q : ℝ) * (μ (q / d) : ℝ) * d / Nat.totient q := by
      intro q hq
      have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
      rw [cq_divisors q m hq0, mul_sum, sum_div]
      exact sum_congr rfl (fun d _ => by ring)
    rw [sum_congr rfl h1]
    unfold wQ
    refine Finset.sum_comm' (fun q d => ?_)
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨⟨hq1, hqQ⟩, hqo⟩, ⟨hdq, hq0⟩, hdm⟩
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdq (by omega)
      exact ⟨⟨⟨⟨hq1, hqQ⟩, hqo⟩, hdq⟩, ⟨⟨hd0, (Nat.le_of_dvd (by omega) hdq).trans hqQ⟩, hqo.of_dvd_nat hdq⟩, hdm⟩
    · rintro ⟨⟨⟨⟨hq1, hqQ⟩, hqo⟩, hdq⟩, ⟨⟨hd0, hdQ⟩, hdo⟩, hdm⟩
      exact ⟨⟨⟨hq1, hqQ⟩, hqo⟩, ⟨hdq, by omega⟩, hdm⟩
  · rfl

/-- `|w_d| ≤ (d/φ(d)) Σ_{e ≤ Q squarefree} 1/φ(e)` -/
theorem w_bound (Q d : ℕ) (hd : 0 < d) :
    |wQ Q d| ≤ (d : ℝ) / Nat.totient d * ∑ e ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient e := by
  have hφd : (0 : ℝ) < Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
  set S := ((Icc 1 Q).filter Odd).filter (fun q => d ∣ q)
  have hmem : ∀ q ∈ S, 0 < q ∧ q ≤ Q ∧ d ∣ q := fun q hq => by
    simp only [S, mem_filter, mem_Icc] at hq; exact ⟨hq.1.1.1, hq.1.1.2, hq.2⟩
  -- termwise
  have hterm : ∀ q ∈ S, |(μ q : ℝ) * (μ (q / d) : ℝ) * d / Nat.totient q| ≤
      (if Squarefree q then (d : ℝ) / Nat.totient d * (1 / Nat.totient (q / d)) else 0) := by
    intro q hq
    obtain ⟨hq0, -, hdq⟩ := hmem q hq
    have hφq : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.mpr hq0
    have hqd0 : 0 < q / d := Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd
    have hφqd : (0 : ℝ) < Nat.totient (q / d) := by exact_mod_cast Nat.totient_pos.mpr hqd0
    split_ifs with hsq
    · have h1 : |(μ q : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have h2 : |(μ (q / d) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one
      have hsuper : (Nat.totient d : ℝ) * Nat.totient (q / d) ≤ Nat.totient q := by
        have := Nat.totient_super_multiplicative d (q / d)
        rw [Nat.mul_div_cancel' hdq] at this
        exact_mod_cast this
      rw [abs_div, abs_mul, abs_mul, abs_of_pos hφq, Nat.abs_cast]
      have h3 : |(μ q : ℝ)| * |(μ (q / d) : ℝ)| * d ≤ d := by
        have : |(μ q : ℝ)| * |(μ (q / d) : ℝ)| ≤ 1 := by
          calc |(μ q : ℝ)| * |(μ (q / d) : ℝ)| ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
            _ = 1 := by ring
        have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
        nlinarith
      calc |(μ q : ℝ)| * |(μ (q / d) : ℝ)| * d / Nat.totient q ≤ d / Nat.totient q :=
            div_le_div_of_nonneg_right h3 hφq.le
        _ ≤ d / (Nat.totient d * Nat.totient (q / d)) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg d) (by positivity) hsuper
        _ = (d : ℝ) / Nat.totient d * (1 / Nat.totient (q / d)) := by field_simp
    · rw [moebius_eq_zero_of_not_squarefree hsq]; simp
  calc |wQ Q d| ≤ ∑ q ∈ S, |(μ q : ℝ) * (μ (q / d) : ℝ) * d / Nat.totient q| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ q ∈ S, (if Squarefree q then (d : ℝ) / Nat.totient d * (1 / Nat.totient (q / d)) else 0) :=
        sum_le_sum hterm
    _ = (d : ℝ) / Nat.totient d * ∑ q ∈ S.filter Squarefree, (1 : ℝ) / Nat.totient (q / d) := by
        rw [← sum_filter, mul_sum]
    _ = (d : ℝ) / Nat.totient d * ∑ e ∈ (S.filter Squarefree).image (· / d), (1 : ℝ) / Nat.totient e := by
        rw [sum_image]
        intro a ha b hb hab
        obtain ⟨-, -, hda⟩ := hmem a (mem_filter.mp ha).1
        obtain ⟨-, -, hdb⟩ := hmem b (mem_filter.mp hb).1
        exact (Nat.div_left_inj hda hdb).mp hab
    _ ≤ (d : ℝ) / Nat.totient d * ∑ e ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient e := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_le_sum_of_subset_of_nonneg
        · intro e he
          simp only [mem_image, mem_filter] at he
          obtain ⟨q, ⟨hqS, hsq⟩, rfl⟩ := he
          obtain ⟨hq0, hqQ, hdq⟩ := hmem q hqS
          simp only [mem_filter, mem_Icc]
          refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hq0 hdq) hd, (Nat.div_le_self q d).trans hqQ⟩, ?_⟩
          exact hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hdq)
        · intro e _ _; positivity

/-! ## Vinogradov's lemma (named input) and Dirichlet's approximation -/

/-- `‖x‖`, the distance to the nearest integer -/
noncomputable def dnint (x : ℝ) : ℝ := |x - round x|

/-- `min(A, ‖x‖⁻¹)`, read as `A` when `‖x‖ = 0` -/
noncomputable def minInv (A x : ℝ) : ℝ := if dnint x = 0 then A else min A (dnint x)⁻¹

/-- **named input**: Vinogradov's lemma (Vaughan, *The Hardy–Littlewood method*, 2nd ed., Lemma 2.2, with
`XY ↦ X`, `X ↦ Y`): if `q ≥ 1`, `(a, q) = 1` and `|β − a/q| ≤ q⁻²`, then for `1 ≤ Y ≤ X`,
`Σ_{n ≤ Y} min(X/n, ‖βn‖⁻¹) ≤ C (X/q + Y + q) log(2qX)`. -/
def Vinogradov : Prop :=
  ∃ C : ℝ, ∀ (β : ℝ) (a : ℤ) (q Y : ℕ) (X : ℝ), 1 ≤ q → 1 ≤ Y → (Y : ℝ) ≤ X → IsCoprime a (q : ℤ) →
    |β - a / q| ≤ 1 / (q : ℝ) ^ 2 →
      ∑ n ∈ Icc 1 Y, minInv (X / n) (β * n) ≤ C * (X / q + Y + q) * Real.log (2 * q * X)

lemma minInv_nonneg {A x : ℝ} (hA : 0 ≤ A) : 0 ≤ minInv A x := by
  unfold minInv; split_ifs with h
  · exact hA
  · have : 0 ≤ dnint x := abs_nonneg _
    exact le_min hA (inv_nonneg.mpr this)

/-- `|sin(πx)| ≥ 2‖x‖` -/
lemma two_dnint_le_sin (x : ℝ) : 2 * dnint x ≤ |Real.sin (Real.pi * x)| := by
  set t := x - round x
  have ht : |t| ≤ 1 / 2 := abs_sub_round x
  have hx : Real.pi * x = Real.pi * t + (round x : ℤ) * Real.pi := by simp only [t]; ring
  have h1 : |((-1 : ℝ) ^ (round x))| = 1 := by simp
  rw [hx, Real.sin_add_int_mul_pi, abs_mul, h1, one_mul]
  have hpi := Real.pi_pos
  have key : 2 * |t| ≤ |Real.sin (Real.pi * t)| := by
    have h0 : 0 ≤ Real.pi * |t| := by positivity
    have h1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith
    have h2 := Real.mul_le_sin h0 h1
    have h3 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rw [h3] at h2
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at h2 ⊢
      exact h2.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at h2 ⊢
      have : Real.sin (Real.pi * t) = -Real.sin (Real.pi * -t) := by rw [mul_neg, Real.sin_neg, neg_neg]
      rw [this, abs_neg]
      exact h2.trans (le_abs_self _)
  exact key

/-- Dirichlet's approximation in lowest terms -/
lemma dirichlet_reduced (ξ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ (a : ℤ) (q : ℕ), 1 ≤ q ∧ q ≤ n ∧ IsCoprime a (q : ℤ) ∧ |ξ - a / q| ≤ 1 / (q * ((n : ℝ) + 1)) := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le ξ hn
  have hk0' : k ≠ 0 := hk0.ne'
  have hcop := isCoprime_div_gcd_div_gcd (p := j) hk0'
  set g := GCDMonoid.gcd j k
  have hg0 : g ≠ 0 := gcd_ne_zero_of_right hk0'
  have hgnn : 0 ≤ g := by simp only [g]; rw [← Int.coe_gcd]; positivity
  have hgpos : 0 < g := lt_of_le_of_ne hgnn (Ne.symm hg0)
  obtain ⟨a', ha'⟩ := gcd_dvd_left j k
  obtain ⟨q', hq'⟩ := gcd_dvd_right j k
  have hj' : j / g = a' := by rw [ha']; exact Int.mul_ediv_cancel_left _ hg0
  have hk' : k / g = q' := by rw [hq']; exact Int.mul_ediv_cancel_left _ hg0
  rw [hj', hk'] at hcop
  have hkpos : 0 < GCDMonoid.gcd j k * q' := hq' ▸ hk0
  have hq'pos : 0 < q' := pos_of_mul_pos_right hkpos hgnn
  have hq'k : q' ≤ k := by
    have hg1 : (1 : ℤ) ≤ GCDMonoid.gcd j k := hgpos
    calc q' = 1 * q' := by ring
      _ ≤ GCDMonoid.gcd j k * q' := mul_le_mul_of_nonneg_right hg1 hq'pos.le
      _ = k := hq'.symm
  refine ⟨a', q'.toNat, by omega, by omega, by rwa [Int.toNat_of_nonneg hq'pos.le], ?_⟩
  have hqr : ((q'.toNat : ℕ) : ℝ) = (q' : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hq'pos.le]
  rw [hqr]
  have hgr : (0 : ℝ) < g := by exact_mod_cast hgpos
  have hqr0 : (0 : ℝ) < q' := by exact_mod_cast hq'pos
  have hkr : (k : ℝ) = g * q' := by rw [hq']; push_cast; ring
  have hjr : (j : ℝ) = g * a' := by rw [ha']; push_cast; ring
  have hkr0 : (0 : ℝ) < k := by exact_mod_cast hk0
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : ξ - (a' : ℝ) / q' = ((k : ℝ) * ξ - j) / k := by
    rw [hkr, hjr]; field_simp
  rw [e, abs_div, abs_of_pos hkr0, div_le_div_iff₀ hkr0 (by positivity)]
  have hqk : (q' : ℝ) ≤ k := by exact_mod_cast hq'k
  rw [le_div_iff₀ hn1] at hjk
  have h0 : 0 ≤ |(k : ℝ) * ξ - j| := abs_nonneg _
  nlinarith

/-! ## Assembly -/

/-- the inner sum over the odd multiples of `d` in `I'`, in Vinogradov's form -/
lemma inner_le (X d : ℕ) (hd : Odd d) (α : ℝ) :
    ‖∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ ≤ minInv ((X : ℝ) / d) (2 * α * d) + 1 := by
  have hd0 : 0 < d := hd.pos
  have hdr : (0 : ℝ) < d := by exact_mod_cast hd0
  have hAB : 3 * X / 4 ≤ 2 * X := by omega
  obtain ⟨h1, h2⟩ := ap_sum_le d (3 * X / 4) (2 * X) hd hAB α
  have hcount : (((2 * X : ℕ) : ℝ) - ((3 * X / 4 : ℕ) : ℝ)) / (2 * d) + 1 ≤ X / d + 1 := by
    have h3 : ((2 * X : ℕ) : ℝ) - ((3 * X / 4 : ℕ) : ℝ) ≤ 2 * X := by
      have : (0 : ℝ) ≤ ((3 * X / 4 : ℕ) : ℝ) := Nat.cast_nonneg _
      push_cast; linarith
    have h4 : (((2 * X : ℕ) : ℝ) - ((3 * X / 4 : ℕ) : ℝ)) / (2 * d) ≤ 2 * X / (2 * d) :=
      div_le_div_of_nonneg_right h3 (by positivity)
    have e : (2 * X : ℝ) / (2 * d) = X / d := by field_simp
    linarith
  have hA : ‖∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ ≤ X / d + 1 := h1.trans hcount
  unfold minInv
  split_ifs with h0
  · exact hA
  · have hdpos : 0 < dnint (2 * α * d) := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
    have hsin := two_dnint_le_sin (2 * α * d)
    have e2 : Real.pi * (2 * α * d) = Real.pi * (2 * d * α) := by ring
    rw [e2] at hsin
    have hs : Real.sin (Real.pi * (2 * d * α)) ≠ 0 := by
      intro h; rw [h, abs_zero] at hsin; linarith
    have hB := h2 hs
    have hB' : 1 / |Real.sin (Real.pi * (2 * d * α))| ≤ (dnint (2 * α * d))⁻¹ := by
      rw [one_div]; apply inv_anti₀ hdpos; linarith
    have hB2 : ‖∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ ≤ (dnint (2 * α * d))⁻¹ :=
      hB.trans hB'
    rcases le_total ((X : ℝ) / d) (dnint (2 * α * d))⁻¹ with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith

/-- `S_Q` in divisor form -/
lemma SQ_divisor_form (Q X : ℕ) (α : ℝ) :
    SQexp Q X α = ∑ d ∈ (Icc 1 Q).filter Odd,
      ((2 * wQ Q d : ℝ) : ℂ) * ∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α) := by
  unfold SQexp
  have h1 : ∀ m ∈ Ip X, ((E7.LS.LamQ Q m : ℝ) : ℂ) * ee (m * α) =
      ∑ d ∈ (Icc 1 Q).filter Odd, (if Odd m ∧ d ∣ m then ((2 * wQ Q d : ℝ) : ℂ) * ee (m * α) else 0) := by
    intro m _
    rw [lamQ_divisor_form]
    by_cases ho : Odd m
    · simp only [ho, if_true, true_and]
      rw [mul_sum, sum_filter, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl (fun d _ => ?_)
      split_ifs <;> push_cast <;> ring
    · simp [ho]
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl (fun d _ => ?_)
  rw [← sum_filter, mul_sum]

set_option maxHeartbeats 1000000 in
/-- **P5 (ii)**: the model off the arcs, modulo `Vinogradov` and `MertensIII` -/
theorem p5_floor_ii (hM : MertensIII) (hV : Vinogradov) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop, ∀ Q : ℕ, 1 ≤ Q → 4 * Q ^ 2 ≤ X → ∀ α : ℝ,
      (∀ q : ℕ, 1 ≤ q → q ≤ Q → ∀ a : ℤ, (Q : ℝ) / (q * X) < |2 * α - a / q|) →
        ‖SQexp Q X α‖ ≤ K * (X / Q) * Real.log X ^ 2 * Real.log (Real.log X) := by
  obtain ⟨C, hC⟩ := hV
  obtain ⟨K₁, hK₁0, hK₁⟩ := E7.LS.sum_inv_totient_le
  obtain ⟨K₂, hK₂0, hK₂⟩ := totient_ratio_le hM
  set eγ := Real.exp Real.eulerMascheroniConstant
  have heγ : 0 < eγ := Real.exp_pos _
  set D := eγ + K₂ + Real.exp 60
  have hD : 0 < D := by positivity
  refine ⟨2 * D * K₁ * (9 * |C| + 1), ?_⟩
  filter_upwards [eventually_ge_atTop ⌈Real.exp (Real.exp 1)⌉₊, eventually_ge_atTop 3] with
    X hXe hX3 Q hQ1 hQX α hoff
  have hXr : Real.exp (Real.exp 1) ≤ X := (Nat.le_ceil _).trans (by exact_mod_cast hXe)
  have hX0 : (0 : ℝ) < X := lt_of_lt_of_le (Real.exp_pos _) hXr
  have hX3r : (3 : ℝ) ≤ X := by exact_mod_cast hX3
  have hlogX : Real.exp 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hX0]; exact hXr
  have hlogX1 : 1 ≤ Real.log X := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hll : 1 ≤ Real.log (Real.log X) := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact hlogX
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ1
  have hQX' : (Q : ℝ) ^ 2 ≤ X := by
    have : ((4 * Q ^ 2 : ℕ) : ℝ) ≤ X := by exact_mod_cast hQX
    push_cast at this; nlinarith
  have hQleX : (Q : ℝ) ≤ X := by nlinarith
  have hQXQ : (Q : ℝ) ≤ X / Q := by rw [le_div_iff₀ (by linarith)]; nlinarith
  -- `d/φ(d) ≤ D log log X` for `d ≤ X`
  have hdphi : ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ X → (d : ℝ) / Nat.totient d ≤ D * Real.log (Real.log X) := by
    intro d hd hdX
    have hφ : (1 : ℝ) ≤ Nat.totient d := by exact_mod_cast Nat.totient_pos.mpr hd
    by_cases h60 : Real.exp 60 ≤ d
    · have h1 := hK₂ d h60
      have hdpos : (0 : ℝ) < d := lt_of_lt_of_le (Real.exp_pos _) h60
      have hld : 60 ≤ Real.log d := by rw [Real.le_log_iff_exp_le hdpos]; exact h60
      have h2 : Real.log (Real.log d) ≤ Real.log (Real.log X) :=
        Real.log_le_log (by linarith) (Real.log_le_log hdpos hdX)
      have h3 : eγ * Real.log (Real.log d) ≤ eγ * Real.log (Real.log X) := mul_le_mul_of_nonneg_left h2 heγ.le
      have h4 : K₂ ≤ K₂ * Real.log (Real.log X) := le_mul_of_one_le_right hK₂0 hll
      have h5 : 0 ≤ Real.exp 60 * Real.log (Real.log X) := by positivity
      have e : D * Real.log (Real.log X) = eγ * Real.log (Real.log X) + K₂ * Real.log (Real.log X) +
          Real.exp 60 * Real.log (Real.log X) := by simp only [D]; ring
      rw [e]; linarith
    · push_neg at h60
      have h1 : (d : ℝ) / Nat.totient d ≤ d := div_le_self (Nat.cast_nonneg _) hφ
      have h2 : Real.exp 60 ≤ Real.exp 60 * Real.log (Real.log X) :=
        le_mul_of_one_le_right (Real.exp_pos 60).le hll
      have h3 : 0 ≤ (eγ + K₂) * Real.log (Real.log X) := by positivity
      have e : D * Real.log (Real.log X) = (eγ + K₂) * Real.log (Real.log X) +
          Real.exp 60 * Real.log (Real.log X) := by simp only [D]; ring
      rw [e]; linarith
  -- the squarefree sum
  have hW : ∑ e ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient e ≤ K₁ * Real.log X := by
    have h1 : ∑ e ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient e ≤
        ∑ e ∈ (Icc 1 (max Q 3)).filter Squarefree, (1 : ℝ) / Nat.totient e := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he; simp only [mem_filter, mem_Icc] at he ⊢; exact ⟨⟨he.1.1, he.1.2.trans (le_max_left _ _)⟩, he.2⟩
      · intro e _ _; positivity
    have h2 := hK₁ (max Q 3) (le_max_right _ _)
    have h3 : Real.log (max Q 3 : ℕ) ≤ Real.log X := by
      apply Real.log_le_log (by positivity)
      have : ((max Q 3 : ℕ) : ℝ) = max (Q : ℝ) 3 := by push_cast; rfl
      rw [this]; exact max_le hQleX hX3r
    calc _ ≤ _ := h1
      _ ≤ K₁ * Real.log (max Q 3 : ℕ) := h2
      _ ≤ K₁ * Real.log X := mul_le_mul_of_nonneg_left h3 hK₁0
  set Wd := D * Real.log (Real.log X) * (K₁ * Real.log X)
  have hWd0 : 0 ≤ Wd := by positivity
  have hwd : ∀ d ∈ (Icc 1 Q).filter Odd, |wQ Q d| ≤ Wd := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    have hdX : (d : ℝ) ≤ X := (by exact_mod_cast hd.1.2 : (d : ℝ) ≤ Q).trans hQleX
    calc |wQ Q d| ≤ (d : ℝ) / Nat.totient d * ∑ e ∈ (Icc 1 Q).filter Squarefree, (1 : ℝ) / Nat.totient e :=
          w_bound Q d hd.1.1
      _ ≤ D * Real.log (Real.log X) * (K₁ * Real.log X) :=
          mul_le_mul (hdphi d hd.1.1 hdX) hW (by positivity) (by positivity)
  -- the norm
  have hnorm : ‖SQexp Q X α‖ ≤ 2 * Wd * (∑ d ∈ Icc 1 Q, minInv ((X : ℝ) / d) (2 * α * d) + Q) := by
    rw [SQ_divisor_form]
    calc ‖∑ d ∈ (Icc 1 Q).filter Odd, ((2 * wQ Q d : ℝ) : ℂ) *
          ∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖
        ≤ ∑ d ∈ (Icc 1 Q).filter Odd, ‖((2 * wQ Q d : ℝ) : ℂ) *
          ∑ m ∈ (Ip X).filter (fun m => Odd m ∧ d ∣ m), ee (m * α)‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ (Icc 1 Q).filter Odd, 2 * Wd * (minInv ((X : ℝ) / d) (2 * α * d) + 1) := by
          apply sum_le_sum; intro d hd
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two]
          have hodd : Odd d := (mem_filter.mp hd).2
          have h1 := inner_le X d hodd α
          have h2 := hwd d hd
          exact mul_le_mul (by linarith) h1 (norm_nonneg _) (by positivity)
      _ ≤ ∑ d ∈ Icc 1 Q, 2 * Wd * (minInv ((X : ℝ) / d) (2 * α * d) + 1) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro d _ _
          have := minInv_nonneg (A := (X : ℝ) / d) (x := 2 * α * d) (by positivity)
          positivity
      _ = 2 * Wd * (∑ d ∈ Icc 1 Q, minInv ((X : ℝ) / d) (2 * α * d) + Q) := by
          rw [← mul_sum, sum_add_distrib]; simp
  -- Dirichlet and Vinogradov
  set n := X / Q
  have hn : 0 < n := Nat.div_pos (by exact_mod_cast hQleX) (by omega)
  have hnr : (n : ℝ) ≤ X / Q := by
    rw [le_div_iff₀ (by linarith)]; exact_mod_cast Nat.div_mul_le_self X Q
  have hn1 : (X : ℝ) / Q < n + 1 := by
    rw [div_lt_iff₀ (by linarith)]
    have := Nat.lt_div_mul_add (a := X) (show 0 < Q by omega)
    have : X < (n + 1) * Q := by rw [add_mul, one_mul]; exact this
    exact_mod_cast this
  obtain ⟨a, q, hq1, hqn, hcop, happ⟩ := dirichlet_reduced (2 * α) n hn
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hqQ : Q < q := by
    by_contra hle; push_neg at hle
    have h1 := hoff q hq1 hle a
    have h2 : (Q : ℝ) / (q * X) < 1 / (q * ((n : ℝ) + 1)) := lt_of_lt_of_le h1 happ
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h2
    have h3 : (X : ℝ) < Q * (n + 1) := by rw [div_lt_iff₀ (by linarith)] at hn1; linarith
    nlinarith
  have hqQr : (Q : ℝ) < q := by exact_mod_cast hqQ
  have happ2 : |2 * α - a / q| ≤ 1 / (q : ℝ) ^ 2 := by
    refine happ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, one_mul, sq]
    have : (q : ℝ) ≤ n := by exact_mod_cast hqn
    nlinarith
  have hvin := hC (2 * α) a q Q X hq1 hQ1 hQleX hcop happ2
  have hqX : (q : ℝ) ≤ X / Q := (by exact_mod_cast hqn : (q : ℝ) ≤ n).trans hnr
  have hsum3 : (X : ℝ) / q + Q + q ≤ 3 * (X / Q) := by
    have : (X : ℝ) / q ≤ X / Q := div_le_div_of_nonneg_left hX0.le (by linarith) hqQr.le
    linarith
  have hlog3 : Real.log (2 * q * X) ≤ 3 * Real.log X := by
    have hqX' : (q : ℝ) ≤ X := hqX.trans (div_le_self hX0.le hQr)
    have h1 : (2 : ℝ) * q * X ≤ 2 * X * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqX' (by norm_num)) hX0.le
    have h2 : (2 : ℝ) * X * X ≤ X * X * X :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hX0.le) hX0.le
    have : (2 : ℝ) * q * X ≤ X ^ 3 := by rw [pow_three]; nlinarith
    calc Real.log (2 * q * X) ≤ Real.log (X ^ 3) := Real.log_le_log (by positivity) this
      _ = 3 * Real.log X := by rw [Real.log_pow]; norm_num
  have hvin2 : ∑ d ∈ Icc 1 Q, minInv ((X : ℝ) / d) (2 * α * d) ≤ 9 * |C| * (X / Q) * Real.log X := by
    refine hvin.trans ?_
    have h0 : 0 ≤ ((X : ℝ) / q + Q + q) * Real.log (2 * q * X) := by
      have h1 : (1 : ℝ) * 3 ≤ q * X := mul_le_mul hqr hX3r (by norm_num) (by positivity)
      apply mul_nonneg (by positivity) (Real.log_nonneg (by linarith))
    calc C * ((X : ℝ) / q + Q + q) * Real.log (2 * q * X) = C * (((X : ℝ) / q + Q + q) * Real.log (2 * q * X)) := by ring
      _ ≤ |C| * (((X : ℝ) / q + Q + q) * Real.log (2 * q * X)) := mul_le_mul_of_nonneg_right (le_abs_self C) h0
      _ ≤ |C| * ((3 * (X / Q)) * (3 * Real.log X)) := by
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg C)
          have h1 : (1 : ℝ) * 3 ≤ q * X := mul_le_mul hqr hX3r (by norm_num) (by positivity)
          exact mul_le_mul hsum3 hlog3 (Real.log_nonneg (by linarith)) (by positivity)
      _ = 9 * |C| * (X / Q) * Real.log X := by ring
  have hQlog : (Q : ℝ) ≤ X / Q * Real.log X := hQXQ.trans (le_mul_of_one_le_right (by positivity) hlogX1)
  calc ‖SQexp Q X α‖ ≤ 2 * Wd * (∑ d ∈ Icc 1 Q, minInv ((X : ℝ) / d) (2 * α * d) + Q) := hnorm
    _ ≤ 2 * Wd * (9 * |C| * (X / Q) * Real.log X + X / Q * Real.log X) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = 2 * D * K₁ * (9 * |C| + 1) * (X / Q) * Real.log X ^ 2 * Real.log (Real.log X) := by
        simp only [Wd]; ring

/-- **P5** (the floor), modulo the named inputs `MertensIII` and `Vinogradov` -/
theorem p5Floor (hM : MertensIII) (hV : Vinogradov) (k : ℕ) (hk : 1 ≤ k) : P5Floor k :=
  ⟨p5_floor_i hM k hk, p5_floor_ii hM hV⟩

end E7.Scale
