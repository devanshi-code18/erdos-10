import E5.Tail

/-!
# Step 1, tools: circle distance, geometric sums, counting near-points, shell sums

* `cd t = |t − round t|` (distance to the nearest integer).
* `norm_VN_le`: `|Σ_{n<N} e(nt)| ≤ 1/(2 cd(t))` (and `≤ N`).
* `count_near`: a `δ`-separated (in `cd`) finite set has at most `2ρ/δ + 1` points `x` with `cd(θ + x) < ρ`.
* `shell_sum`: `Σ_{x : cd(θ+x) ≥ δ} 1/cd(θ+x) ≤ (4(I+1) + 2)/δ` when `1/2 < 2^{I+1} δ`.
-/

namespace E5

open Real Finset

/-- distance to the nearest integer -/
noncomputable def cd (t : ℝ) : ℝ := |t - round t|

lemma cd_nonneg (t : ℝ) : 0 ≤ cd t := abs_nonneg _

lemma cd_le (t : ℝ) (z : ℤ) : cd t ≤ |t - z| := round_le t z

lemma cd_le_half (t : ℝ) : cd t ≤ 1 / 2 := abs_sub_round t

lemma cd_add_int (t : ℝ) (z : ℤ) : cd (t + z) = cd t := by
  unfold cd; rw [round_add_intCast]; push_cast; ring_nf

lemma cd_triangle (s t : ℝ) : cd (s + t) ≤ cd s + cd t := by
  calc cd (s + t) ≤ |(s + t) - ((round s + round t : ℤ) : ℝ)| := cd_le _ _
    _ = |(s - round s) + (t - round t)| := by push_cast; ring_nf
    _ ≤ _ := abs_add_le _ _

lemma cd_neg (t : ℝ) : cd (-t) = cd t := by
  apply le_antisymm
  · calc cd (-t) ≤ |-t - ((-round t : ℤ) : ℝ)| := cd_le _ _
      _ = cd t := by unfold cd; push_cast; rw [← abs_neg]; ring_nf
  · calc cd t ≤ |t - ((-round (-t) : ℤ) : ℝ)| := cd_le _ _
      _ = cd (-t) := by unfold cd; push_cast; rw [← abs_neg]; ring_nf

lemma cd_le_abs (t : ℝ) : cd t ≤ |t| := by simpa using cd_le t 0

lemma cd_sub_le (x y : ℝ) : cd x ≤ cd (x + y) + |y| := by
  have := cd_triangle (x + y) (-y)
  rw [add_neg_cancel_right] at this
  linarith [cd_le_abs (-y), abs_neg y]

/-- rational points: `cd(m/n) ≥ 1/n` unless `n ∣ m` -/
lemma cd_rat (m : ℤ) (n : ℕ) (hn : 0 < n) (hnd : ¬ (n : ℤ) ∣ m) : 1 / (n : ℝ) ≤ cd (m / n) := by
  unfold cd
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e : (m : ℝ) / n - round ((m : ℝ) / n) = ((m - round ((m : ℝ) / n) * n : ℤ) : ℝ) / n := by
    push_cast; field_simp
  rw [e, abs_div, abs_of_pos hn', div_le_div_iff_of_pos_right hn']
  have hne : m - round ((m : ℝ) / n) * n ≠ 0 := by
    intro h; apply hnd; exact ⟨round ((m : ℝ) / n), by linarith⟩
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne

/-! ## The geometric sum -/

/-- `V_N(t) = Σ_{n<N} e(nt)` -/
noncomputable def VN (N : ℕ) (t : ℝ) : ℂ := ∑ n ∈ range N, ee (n * t)

lemma norm_VN_le_N (N : ℕ) (t : ℝ) : ‖VN N t‖ ≤ N := by
  unfold VN
  calc ‖∑ n ∈ range N, ee (n * t)‖ ≤ ∑ n ∈ range N, ‖ee (n * t)‖ := norm_sum_le _ _
    _ = N := by simp [norm_ee]

lemma VN_add_int (N : ℕ) (t : ℝ) (z : ℤ) : VN N (t + z) = VN N t := by
  unfold VN
  apply sum_congr rfl; intro n _
  rw [show (n : ℝ) * (t + z) = n * t + ((n * z : ℤ) : ℝ) by push_cast; ring, ee_add, ee_int, mul_one]

lemma abs_sin_ge (t : ℝ) : 2 * cd t ≤ |Real.sin (π * t)| := by
  set d := t - round t
  have hd : |d| ≤ 1 / 2 := abs_sub_round t
  have e : Real.sin (π * t) = (-1) ^ round t * Real.sin (π * d) := by
    rw [← Real.sin_add_int_mul_pi]; congr 1; simp only [d]; ring
  rw [e, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  unfold cd
  have hpi := Real.pi_pos
  rcases le_total 0 d with h | h
  · rw [abs_of_nonneg h] at hd ⊢
    have := Real.mul_le_sin (x := π * d) (by positivity) (by nlinarith)
    rw [abs_of_nonneg (by linarith [this, mul_nonneg (show 0 ≤ 2 / π by positivity) (by positivity : 0 ≤ π * d)])]
    have : 2 / π * (π * d) = 2 * d := by field_simp
    linarith
  · rw [abs_of_nonpos h] at hd ⊢
    have := Real.mul_le_sin (x := π * -d) (by nlinarith) (by nlinarith)
    rw [show π * d = -(π * -d) by ring, Real.sin_neg, abs_neg]
    rw [abs_of_nonneg (by linarith [this, mul_nonneg (show 0 ≤ 2 / π by positivity) (by nlinarith : 0 ≤ π * -d)])]
    have : 2 / π * (π * -d) = 2 * -d := by field_simp
    linarith

lemma norm_ee_sub_one (t : ℝ) : ‖ee t - 1‖ = 2 * |Real.sin (π * t)| := by
  unfold ee
  rw [show (2 * π * Complex.I * (t : ℂ)) = Complex.I * ((2 * π * t : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal_sub_one]
  rw [norm_mul, Real.norm_eq_abs, show (2 * π * t) / 2 = π * t by ring]
  simp

/-- `|V_N(t)| ≤ 1/(2 cd t)` -/
lemma norm_VN_le (N : ℕ) (t : ℝ) (ht : 0 < cd t) : ‖VN N t‖ ≤ 1 / (2 * cd t) := by
  unfold VN
  set r := ee t
  have hr : r ≠ 1 := by
    intro h1
    have := norm_ee_sub_one t
    have h1' : ee t = 1 := h1
    rw [h1', sub_self, norm_zero] at this
    have := abs_sin_ge t; linarith
  have e : ∀ n ∈ range N, ee (n * t) = r ^ n := fun n _ => ee_mul_nat t n
  rw [sum_congr rfl e, geom_sum_eq hr, norm_div]
  have hnum : ‖r ^ N - 1‖ ≤ 2 := by
    calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, norm_ee]; norm_num
  have hden : 4 * cd t ≤ ‖r - 1‖ := by rw [norm_ee_sub_one]; linarith [abs_sin_ge t]
  have hpos : 0 < ‖r - 1‖ := by linarith
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith

/-! ## Counting near points and shell sums -/

/-- `X` is `δ`-separated on the circle -/
def Sep (X : Finset ℝ) (δ : ℝ) : Prop := ∀ x ∈ X, ∀ y ∈ X, x ≠ y → δ ≤ cd (x - y)

lemma fract_le_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Int.fract y ≤ y := by
  have := Int.floor_nonneg.2 hy
  rw [Int.fract]; have : (0 : ℝ) ≤ ⌊y⌋ := by exact_mod_cast this
  linarith

/-- **Counting near points.** -/
theorem count_near (X : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) (hX : Sep X δ) (θ ρ : ℝ) (hρ : 0 < ρ) :
    ((X.filter (fun x => cd (θ + x) < ρ)).card : ℝ) ≤ 2 * ρ / δ + 1 := by
  classical
  set f : ℝ → ℕ := fun x => ⌊Int.fract (θ + x + ρ) / δ⌋₊
  have hbound : ∀ x ∈ X.filter (fun x => cd (θ + x) < ρ), Int.fract (θ + x + ρ) < 2 * ρ := by
    intro x hx
    simp only [mem_filter] at hx
    have hc := hx.2
    unfold cd at hc
    set m := round (θ + x)
    rw [abs_lt] at hc
    have e : θ + x + ρ = (θ + x - m + ρ) + ((m : ℤ) : ℝ) := by ring
    rw [e, Int.fract_add_intCast]
    calc Int.fract (θ + x - m + ρ) ≤ θ + x - m + ρ := fract_le_of_nonneg (by linarith)
      _ < 2 * ρ := by linarith
  have hinj : Set.InjOn f (X.filter (fun x => cd (θ + x) < ρ)) := by
    intro x hx y hy hxy
    by_contra hne
    have hxX := (mem_filter.1 hx).1
    have hyX := (mem_filter.1 hy).1
    have hs := hX x hxX y hyX hne
    simp only [f] at hxy
    have a0 := Int.fract_nonneg (θ + x + ρ)
    have b0 := Int.fract_nonneg (θ + y + ρ)
    have a1 := Nat.floor_le (show 0 ≤ Int.fract (θ + x + ρ) / δ by positivity)
    have a2 := Nat.lt_floor_add_one (Int.fract (θ + x + ρ) / δ)
    have b1 := Nat.floor_le (show 0 ≤ Int.fract (θ + y + ρ) / δ by positivity)
    have b2 := Nat.lt_floor_add_one (Int.fract (θ + y + ρ) / δ)
    rw [hxy] at a1 a2
    have hlt : |Int.fract (θ + x + ρ) / δ - Int.fract (θ + y + ρ) / δ| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    rw [← sub_div, abs_div, abs_of_pos hδ, div_lt_one hδ] at hlt
    have e : x - y = (Int.fract (θ + x + ρ) - Int.fract (θ + y + ρ)) +
        ((⌊θ + x + ρ⌋ - ⌊θ + y + ρ⌋ : ℤ) : ℝ) := by
      push_cast; unfold Int.fract; ring
    rw [e, cd_add_int] at hs
    have := cd_le_abs (Int.fract (θ + x + ρ) - Int.fract (θ + y + ρ))
    linarith
  have hsub : (X.filter (fun x => cd (θ + x) < ρ)).image f ⊆ range (⌊2 * ρ / δ⌋₊ + 1) := by
    intro k hk
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
    rw [mem_range, Nat.lt_succ_iff]
    apply Nat.floor_le_floor
    exact div_le_div_of_nonneg_right (hbound x hx).le hδ.le
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  have h2 : ((⌊2 * ρ / δ⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * ρ / δ + 1 := by
    push_cast; linarith [Nat.floor_le (show 0 ≤ 2 * ρ / δ by positivity)]
  calc ((X.filter (fun x => cd (θ + x) < ρ)).card : ℝ) ≤ ((⌊2 * ρ / δ⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ _ := h2

/-- **Shell sum.** -/
theorem shell_sum (X : Finset ℝ) (δ : ℝ) (hδ : 0 < δ) (hX : Sep X δ) (θ : ℝ) (I : ℕ)
    (hI : 1 / 2 < 2 ^ (I + 1) * δ) :
    ∑ x ∈ X.filter (fun x => δ ≤ cd (θ + x)), 1 / cd (θ + x) ≤ (4 * (I + 1) + 2) / δ := by
  classical
  set Y := X.filter (fun x => δ ≤ cd (θ + x))
  -- layer cake: 1/c ≤ Σ_{i ≤ I} [c < 2^{i+1} δ] / (2^i δ)
  have hlayer : ∀ x ∈ Y, 1 / cd (θ + x) ≤
      ∑ i ∈ range (I + 1), (if cd (θ + x) < 2 ^ (i + 1) * δ then 1 / (2 ^ i * δ) else 0) := by
    intro x hx
    simp only [Y, mem_filter] at hx
    set c := cd (θ + x)
    have hc : c ≤ 1 / 2 := cd_le_half _
    have hex : ∃ i, c < 2 ^ (i + 1) * δ := ⟨I, by linarith⟩
    set j := Nat.find hex
    have hj : c < 2 ^ (j + 1) * δ := Nat.find_spec hex
    have hjI : j ≤ I := Nat.find_min' hex (by linarith)
    have hjlow : 2 ^ j * δ ≤ c := by
      rcases Nat.eq_zero_or_pos j with h0 | hpos
      · rw [h0]; simpa using hx.2
      · have := Nat.find_min hex (show j - 1 < j by omega)
        push Not at this
        rwa [show j - 1 + 1 = j by omega] at this
    have hcpos : 0 < c := lt_of_lt_of_le (by positivity) hjlow
    calc 1 / c ≤ 1 / (2 ^ j * δ) := one_div_le_one_div_of_le (by positivity) hjlow
      _ = if c < 2 ^ (j + 1) * δ then 1 / (2 ^ j * δ) else 0 := by rw [if_pos hj]
      _ ≤ _ := by
          apply single_le_sum (f := fun i => if c < 2 ^ (i + 1) * δ then 1 / (2 ^ i * δ) else 0)
            (fun i _ => by split_ifs <;> positivity) (mem_range.2 (by omega))
  calc ∑ x ∈ Y, 1 / cd (θ + x) ≤ ∑ x ∈ Y, ∑ i ∈ range (I + 1),
        (if cd (θ + x) < 2 ^ (i + 1) * δ then 1 / (2 ^ i * δ) else 0) := sum_le_sum hlayer
    _ = ∑ i ∈ range (I + 1), ∑ x ∈ Y, (if cd (θ + x) < 2 ^ (i + 1) * δ then 1 / (2 ^ i * δ) else 0) :=
        sum_comm
    _ ≤ ∑ i ∈ range (I + 1), (1 / (2 ^ i * δ)) * (2 * (2 ^ (i + 1) * δ) / δ + 1) := by
        apply sum_le_sum; intro i _
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have hsub : Y.filter (fun x => cd (θ + x) < 2 ^ (i + 1) * δ) ⊆
            X.filter (fun x => cd (θ + x) < 2 ^ (i + 1) * δ) := by
          intro x hx; simp only [Y, mem_filter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩
        calc ((Y.filter (fun x => cd (θ + x) < 2 ^ (i + 1) * δ)).card : ℝ)
            ≤ ((X.filter (fun x => cd (θ + x) < 2 ^ (i + 1) * δ)).card : ℝ) := by
              exact_mod_cast card_le_card hsub
          _ ≤ _ := count_near X δ hδ hX θ _ (by positivity)
    _ = ∑ i ∈ range (I + 1), (4 / δ + 1 / (2 ^ i * δ)) := by
        apply sum_congr rfl; intro i _
        field_simp; ring
    _ ≤ (4 * (I + 1) + 2) / δ := by
        rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
        have hg : ∑ i ∈ range (I + 1), 1 / (2 ^ i * δ) ≤ 2 / δ := by
          have : ∑ i ∈ range (I + 1), 1 / (2 ^ i * δ) = (∑ i ∈ range (I + 1), (1 / 2 : ℝ) ^ i) / δ := by
            rw [sum_div]; apply sum_congr rfl; intro i _; field_simp; rw [← mul_pow]; norm_num
          rw [this]
          apply div_le_div_of_nonneg_right _ hδ.le
          have := geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num) (I + 1)
          rw [this]
          have : 0 ≤ (1 / 2 : ℝ) ^ (I + 1) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]; linarith
        have : (I + 1 : ℕ) * (4 / δ) = 4 * (I + 1) / δ := by push_cast; ring
        push_cast at this ⊢
        rw [this] at *
        have e : (4 * (I + 1) + 2) / δ = 4 * (I + 1) / δ + 2 / δ := by ring
        linarith

end E5
