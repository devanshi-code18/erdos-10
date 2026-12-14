import E2.WG8

/-!
# Proposition 6.16(ii), part 9: coefficient extraction and the Fourier bound for the ball

`ball_sum χ n β K = Σ_{t<2^K, wt t ≤ βK} χ(n − t)`. The roots-of-unity filter on `N = K + 1` points
of the circle `|z| = y` gives `|c_w| ≤ y^{−w} max |Pz|` for the coefficients of `Pz`, hence
(`ball_sum_bound`) for a character of conductor `2^{r+s}`:
`|ball_sum| ≤ C 2^{K H2(β)} 2^{−s b}` with `b = min(D2(δ‖β), β(1−β)(1 − (1+2δ)^{−1/2})/ln 2)` and
`C = (e^{2β(1−β)} + 9·2^{D2(δ‖β)})/(1 − y)`. Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks Erdos10.E2.Weight

variable {K : ℕ}

/-- Coefficients of the digit generating function. -/
noncomputable def coefW (χ : DirichletCharacter ℂ (2 ^ K)) (n w : ℕ) : ℂ :=
  ∑ t ∈ (range (2 ^ K)).filter (fun t => wt t = w), χ (((n : ℤ) - t : ℤ) : ZMod (2 ^ K))

theorem wt_le_K (t : ℕ) (ht : t < 2 ^ K) : wt t ≤ K := by
  rw [wt_card_testBit K t ht]; exact (Finset.card_filter_le _ _).trans (by simp)

theorem Pz_eq_coef (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (z : ℂ) :
    Pz χ n z = ∑ w ∈ range (K + 1), coefW χ n w * z ^ w := by
  unfold Pz coefW
  rw [← Finset.sum_fiberwise_of_maps_to (s := range (2 ^ K)) (t := range (K + 1)) (g := wt)
    (fun t ht => Finset.mem_range.mpr (Nat.lt_succ_of_le (wt_le_K t (Finset.mem_range.mp ht))))]
  apply Finset.sum_congr rfl; intro w _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro t ht
  rw [(Finset.mem_filter.mp ht).2]; ring

theorem ee_nat_mul (x : ℝ) (n : ℕ) : ee (n * x) = ee x ^ n := by
  have := ee_int_mul x n; rw [zpow_natCast] at this; exact_mod_cast this

theorem geom_ee (N : ℕ) (hN : 0 < N) (d : ℤ) :
    ∑ j ∈ range N, ee ((j : ℝ) * d / N) = if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hj : ∀ j : ℕ, ee ((j : ℝ) * d / N) = ee ((d : ℝ) / N) ^ j := by
    intro j
    rw [← ee_nat_mul]; congr 1; ring
  simp_rw [hj]
  split_ifs with hd
  · obtain ⟨q, hq⟩ := hd
    have : ee ((d : ℝ) / N) = 1 := by
      rw [hq]; push_cast
      have : (N : ℝ) * q / N = ((q : ℤ) : ℝ) := by field_simp
      rw [this]; have := ee_add_int 0 q; simp only [zero_add] at this; rw [this]; simp [ee]
    simp [this]
  · have hne : ee ((d : ℝ) / N) ≠ 1 := by
      intro h1
      apply hd
      unfold ee at h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have : (d : ℂ) = (N : ℂ) * m := by
        have hpi : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
          simp [Real.pi_ne_zero, I_ne_zero]
        have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
        have := hm
        push_cast at this
        field_simp at this
        linear_combination this
      exact ⟨m, by exact_mod_cast this⟩
    have hpow : ee ((d : ℝ) / N) ^ N = 1 := by
      rw [← ee_nat_mul]
      have : (N : ℝ) * ((d : ℝ) / N) = ((d : ℤ) : ℝ) := by field_simp
      rw [this]; have := ee_add_int 0 d; simp only [zero_add] at this; rw [this]; simp [ee]
    rw [geom_sum_eq hne, hpow, sub_self, zero_div]

/-- The roots-of-unity filter. -/
theorem coef_filter (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (y : ℝ) (w : ℕ) (hw : w < K + 1) :
    ((K + 1 : ℕ) : ℂ) * (coefW χ n w * (y : ℂ) ^ w) =
      ∑ j ∈ range (K + 1), Pz χ n ((y : ℂ) * ee ((j : ℝ) / (K + 1 : ℕ))) *
        ee ((j : ℝ) * ((-(w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ)) := by
  simp_rw [Pz_eq_coef, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ w' ∈ range (K + 1), ∑ j ∈ range (K + 1), coefW χ n w' * ((y : ℂ) * ee ((j : ℝ) / (K + 1 : ℕ))) ^ w' *
      ee ((j : ℝ) * ((-(w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ)) =
      coefW χ n w' * (y : ℂ) ^ w' * ∑ j ∈ range (K + 1), ee ((j : ℝ) * (((w' : ℤ) - (w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ)) := by
    intro w' _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
    rw [mul_pow, ← ee_nat_mul]
    have : ee ((w' : ℝ) * ((j : ℝ) / (K + 1 : ℕ))) * ee ((j : ℝ) * ((-(w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ)) =
        ee ((j : ℝ) * (((w' : ℤ) - (w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ)) := by
      rw [← ee_add]; congr 1; push_cast; ring
    rw [← this]; ring
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single w]
  · rw [geom_ee (K + 1) (by omega), if_pos (by simp)]; ring
  · intro w' hw' hne
    rw [geom_ee (K + 1) (by omega), if_neg, mul_zero]
    rintro ⟨q, hq⟩
    apply hne
    have h1 := Finset.mem_range.mp hw'
    have hq0 : q = 0 := by
      by_contra hq0
      have h2 : (K + 1 : ℤ) ≤ |(w' : ℤ) - w| := by
        rw [hq, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ ((K + 1 : ℕ) : ℤ))]
        have : 1 ≤ |q| := Int.one_le_abs hq0
        push_cast
        nlinarith [abs_nonneg q]
      have h3 : |(w' : ℤ) - w| ≤ K := by rw [abs_le]; constructor <;> omega
      omega
    rw [hq0, mul_zero] at hq; omega
  · intro h; exact absurd (Finset.mem_range.mpr hw) h

theorem coef_le (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (y M : ℝ) (hy : 0 < y)
    (hM : ∀ φ : ℝ, ‖Pz χ n ((y : ℂ) * ee φ)‖ ≤ M) (w : ℕ) (hw : w < K + 1) :
    ‖coefW χ n w‖ * y ^ w ≤ M := by
  have h := congrArg norm (coef_filter χ n y w hw)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy,
    Complex.norm_natCast] at h
  have hsum : ‖∑ j ∈ range (K + 1), Pz χ n ((y : ℂ) * ee ((j : ℝ) / (K + 1 : ℕ))) *
      ee ((j : ℝ) * ((-(w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ))‖ ≤ (K + 1 : ℕ) * M := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range (K + 1), ‖Pz χ n ((y : ℂ) * ee ((j : ℝ) / (K + 1 : ℕ))) *
          ee ((j : ℝ) * ((-(w : ℤ) : ℤ) : ℝ) / (K + 1 : ℕ))‖ ≤ ∑ _j ∈ range (K + 1), M := by
          apply Finset.sum_le_sum; intro j _
          rw [norm_mul, norm_ee, mul_one]; exact hM _
      _ = (K + 1 : ℕ) * M := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← h] at hsum
  have hK : (0 : ℝ) < (K + 1 : ℕ) := by positivity
  exact le_of_mul_le_mul_left hsum hK

/-- The character sum over the ball. -/
noncomputable def ball_sum (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (β : ℝ) : ℂ :=
  ∑ t ∈ (range (2 ^ K)).filter (fun t => (wt t : ℝ) ≤ β * K), χ (((n : ℤ) - t : ℤ) : ZMod (2 ^ K))

theorem ball_sum_eq (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (β : ℝ) :
    ball_sum χ n β = ∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K), coefW χ n w := by
  unfold ball_sum coefW
  rw [← Finset.sum_fiberwise_of_maps_to (s := (range (2 ^ K)).filter (fun t => (wt t : ℝ) ≤ β * K))
    (t := (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K)) (g := wt)]
  · apply Finset.sum_congr rfl; intro w hw
    rw [Finset.filter_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext t; simp only [mem_filter, mem_range]
    refine ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, ?_, h.2⟩⟩
    rw [h.2]; exact (mem_filter.mp hw).2
  · intro t ht
    simp only [mem_filter, mem_range] at ht ⊢
    exact ⟨Nat.lt_succ_of_le (wt_le_K t ht.1), ht.2⟩

theorem geom_inv (y : ℝ) (hy0 : 0 < y) (hy1 : y < 1) (K : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    ∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ a), (1 / y) ^ w ≤ y ^ (-a) / (1 - y) := by
  set W := ⌊a⌋₊
  have hsub : (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ a) ⊆ range (W + 1) := by
    intro w hw
    simp only [mem_filter, mem_range] at hw ⊢
    exact Nat.lt_succ_of_le (Nat.le_floor hw.2)
  have hq : 1 < 1 / y := by rw [lt_div_iff₀ hy0]; linarith
  calc ∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ a), (1 / y) ^ w
      ≤ ∑ w ∈ range (W + 1), (1 / y) ^ w :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = ((1 / y) ^ (W + 1) - 1) / (1 / y - 1) := geom_sum_eq hq.ne' _
    _ ≤ (1 / y) ^ (W + 1) / (1 / y - 1) := by
        apply div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ = (1 / y) ^ W / (1 - y) := by
        rw [pow_succ]; field_simp
    _ ≤ y ^ (-a) / (1 - y) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        rw [Real.rpow_neg hy0.le, ← Real.inv_rpow hy0.le, ← one_div, ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hq.le (Nat.floor_le ha)

/-- **The Fourier bound for the ball** (high conductor). -/
theorem ball_sum_bound (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (n r s k : ℕ) (hs : 1 ≤ s)
    (hsr : s ≤ r) (hrs : r ≤ s + 1) (hJK : r + s ≤ K) (hJ : Per χ (r + s))
    (hk : ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s)) (hkodd : ¬ 2 ∣ k)
    (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) :
    ‖ball_sum χ n β‖ ≤ (Real.exp (2 * (β * (1 - β))) + 9 * (2 : ℝ) ^ (D2 δ β)) / (1 - β / (1 - β)) *
      (2 : ℝ) ^ (K * H2 β) *
        (2 : ℝ) ^ (-(s * min (D2 δ β) (β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) / Real.log 2))) := by
  set y := β / (1 - β) with hydef
  have hβ0 : 0 < β := lt_trans hδ hδβ
  have h1β : 0 < 1 - β := by linarith
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hydef, div_lt_one h1β]; linarith
  set D := D2 δ β
  set b2 := β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) / Real.log 2
  set b := min D b2
  set M := (1 + y) ^ K * (Real.exp (2 * (β * (1 - β))) * Real.exp (-(β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) * s)) +
        9 * (2 : ℝ) ^ D * (2 : ℝ) ^ (-(s * D)))
  have hM := fun φ => Pz_bound χ hK n r s k hs hsr hrs hJK hJ hk hkodd δ β hδ hδβ hβ φ
  -- `M ≤ (1+y)^K (e^{2c} + 9·2^D) 2^{−s b}`
  have hl2 := log2_pos
  have hexp : Real.exp (-(β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) * s)) = (2 : ℝ) ^ (-(s * b2)) := by
    rw [two_rpow]; congr 1; simp only [b2]; field_simp
  have hb2 : (2 : ℝ) ^ (-(s * b2)) ≤ (2 : ℝ) ^ (-(s * b)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : b ≤ b2 := min_le_right _ _
      have : (0 : ℝ) ≤ s := by positivity
      nlinarith)
  have hbD : (2 : ℝ) ^ (-(s * D)) ≤ (2 : ℝ) ^ (-(s * b)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
      have : b ≤ D := min_le_left _ _
      have : (0 : ℝ) ≤ s := by positivity
      nlinarith)
  have hM' : M ≤ (1 + y) ^ K * ((Real.exp (2 * (β * (1 - β))) + 9 * (2 : ℝ) ^ D) * (2 : ℝ) ^ (-(s * b))) := by
    simp only [M]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [hexp, add_mul]
    gcongr
  -- coefficients
  have hcoef : ∀ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K), ‖coefW χ n w‖ ≤ M * (1 / y) ^ w := by
    intro w hw
    have := coef_le χ n y M hy0 hM w (Finset.mem_range.mp (Finset.mem_filter.mp hw).1)
    rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity)]; exact this
  rw [ball_sum_eq]
  calc ‖∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K), coefW χ n w‖
      ≤ ∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K), M * (1 / y) ^ w :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hcoef)
    _ = M * ∑ w ∈ (range (K + 1)).filter (fun w : ℕ => (w : ℝ) ≤ β * K), (1 / y) ^ w := by rw [Finset.mul_sum]
    _ ≤ M * (y ^ (-(β * K)) / (1 - y)) :=
        mul_le_mul_of_nonneg_left (geom_inv y hy0 hy1 K (β * K) (by positivity)) (by positivity)
    _ ≤ (1 + y) ^ K * ((Real.exp (2 * (β * (1 - β))) + 9 * (2 : ℝ) ^ D) * (2 : ℝ) ^ (-(s * b))) *
          (y ^ (-(β * K)) / (1 - y)) := mul_le_mul_of_nonneg_right hM' (by
            apply div_nonneg (by positivity) (by linarith))
    _ = (Real.exp (2 * (β * (1 - β))) + 9 * (2 : ℝ) ^ D) / (1 - y) *
          ((1 + y) ^ K * y ^ (-(β * K))) * (2 : ℝ) ^ (-(s * b)) := by ring
    _ = _ := by rw [ball_eq K β hβ0 (by linarith)]

end Erdos10.E2.WG
