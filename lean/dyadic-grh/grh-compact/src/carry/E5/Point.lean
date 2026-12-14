import E5.Sep

/-!
# Step 3, pointwise decay: `|ŵ(b/r)| ≤ ρ₄^{⌊(L−1)/K⌋}` for squarefree `r ≥ 3`, `r ≤ 2^K`

`ρ₄ = √(1 − 2q(1−q)) = (q² + (1−q)²)^{1/2}` bounds `|g(t)|` whenever `{t} ∈ [1/4, 3/4]`. Along the doubling
orbit of `b/r` (odd denominator `r_o ≥ 3`), the distance to the integers doubles at every step that is
not in `[1/4, 3/4]` and is always `≥ 1/r_o`, so every window of `K` consecutive steps has a good one.
-/

namespace E5

open Real Finset

/-- `ρ₄ = √(1 − 2q(1−q))` -/
noncomputable def rho4 (q : ℝ) : ℝ := √(1 - 2 * q * (1 - q))

/-- distance of the fractional part to `{0, 1}` -/
noncomputable def dd (t : ℝ) : ℝ := min (Int.fract t) (1 - Int.fract t)

/-- `t` is good: `{t} ∈ [1/4, 3/4]` -/
def Good (t : ℝ) : Prop := 1 / 4 ≤ Int.fract t ∧ Int.fract t ≤ 3 / 4

noncomputable instance (t : ℝ) : Decidable (Good t) := by unfold Good; infer_instance

lemma sin_sq_fract (t : ℝ) : Real.sin (π * t) ^ 2 = Real.sin (π * Int.fract t) ^ 2 := by
  have e : π * t = π * Int.fract t + (⌊t⌋ : ℤ) * π := by
    nth_rewrite 1 [← Int.fract_add_floor t]; ring
  have h1 : ((-1 : ℝ) ^ ⌊t⌋) ^ 2 = 1 := by rw [sq, ← mul_zpow]; norm_num
  rw [e, Real.sin_add_int_mul_pi, mul_pow, h1, one_mul]

lemma norm_g_good {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (t : ℝ) (ht : Good t) : ‖g q t‖ ≤ rho4 q := by
  have hs : 1 / 2 ≤ Real.sin (π * t) ^ 2 := by
    rw [sin_sq_fract]
    obtain ⟨a, b⟩ := ht
    set f := Int.fract t
    have hpi := Real.pi_pos
    have key : Real.sin (π / 4) ≤ Real.sin (π * f) := by
      rcases le_total f (1 / 2) with h | h
      · apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
      · rw [show π * f = π - π * (1 - f) by ring, Real.sin_pi_sub]
        apply Real.sin_le_sin_of_le_of_le_pi_div_two <;> nlinarith
    rw [Real.sin_pi_div_four] at key
    have h2 : (√2 / 2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    have h3 : 0 ≤ √2 / 2 := by positivity
    nlinarith [pow_le_pow_left₀ h3 key 2]
  have hn := normSq_g q t
  have hc : 0 ≤ 4 * q * (1 - q) := by nlinarith
  have : ‖g q t‖ ^ 2 ≤ 1 - 2 * q * (1 - q) := by rw [hn]; nlinarith
  unfold rho4
  exact Real.le_sqrt_of_sq_le this

lemma rho4_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : rho4 q ≤ 1 := by
  unfold rho4; rw [Real.sqrt_le_one]; nlinarith

lemma fract_two_mul (t : ℝ) :
    Int.fract (2 * t) = if Int.fract t < 1 / 2 then 2 * Int.fract t else 2 * Int.fract t - 1 := by
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  rw [Int.fract_eq_iff]
  split_ifs with h
  · refine ⟨by linarith, by linarith, 2 * ⌊t⌋, ?_⟩
    push_cast
    nth_rewrite 1 [← Int.fract_add_floor t]; ring
  · push Not at h
    refine ⟨by linarith, by linarith, 2 * ⌊t⌋ + 1, ?_⟩
    push_cast
    nth_rewrite 1 [← Int.fract_add_floor t]; ring

/-- away from `[1/4, 3/4]` the distance to the integers doubles -/
lemma dd_double (t : ℝ) (ht : ¬ Good t) : dd (2 * t) = 2 * dd t := by
  unfold Good at ht
  unfold dd
  rw [fract_two_mul]
  have h0 := Int.fract_nonneg t
  have h1 := Int.fract_lt_one t
  by_cases h : Int.fract t < 1 / 4
  · rw [if_pos (by linarith)]
    rw [min_eq_left (by linarith), min_eq_left (by linarith)]
  · have h' : 3 / 4 < Int.fract t := by
      by_contra hc; push Not at hc; exact ht ⟨by push Not at h; linarith, hc⟩
    rw [if_neg (by linarith)]
    rw [min_eq_right (by linarith), min_eq_right (by linarith)]; ring

lemma dd_le_half (t : ℝ) : dd t ≤ 1 / 2 := by
  unfold dd; rcases le_total (Int.fract t) (1 / 2) with h | h
  · exact (min_le_left _ _).trans h
  · exact (min_le_right _ _).trans (by linarith)

/-- `dd(b/r) ≥ 1/r` for `b` coprime to `r ≥ 2` -/
lemma dd_ge (b r : ℕ) (hr : 2 ≤ r) (hb : Nat.Coprime b r) : 1 / (r : ℝ) ≤ dd (b / r) := by
  have hr' : (0 : ℝ) < r := by positivity
  unfold dd
  rw [Int.fract_div_natCast_eq_div_natCast_mod]
  have hm : b % r ≠ 0 := by
    intro h
    have : r ∣ b := Nat.dvd_of_mod_eq_zero h
    have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.symm hb) this
    omega
  have hm1 : 1 ≤ b % r := Nat.one_le_iff_ne_zero.2 hm
  have hm2 : b % r ≤ r - 1 := by have := Nat.mod_lt b (by omega : r > 0); omega
  apply le_min
  · rw [div_le_div_iff_of_pos_right hr']; exact_mod_cast hm1
  · rw [le_sub_iff_add_le, ← add_div, div_le_one hr']
    have : ((b % r : ℕ) : ℝ) ≤ (r : ℝ) - 1 := by
      have : ((b % r : ℕ) : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hm2
      rw [Nat.cast_sub (by omega)] at this; simpa using this
    linarith

/-- the doubling orbit of `b/r` (odd `r ≥ 3`, coprime) has a good point in every window of `K` steps
when `r ≤ 2^K` -/
lemma window_good (b r : ℕ) (hr : 3 ≤ r) (hodd : ¬ 2 ∣ r) (hb : Nat.Coprime b r) (K : ℕ)
    (hK : r ≤ 2 ^ K) (j0 : ℕ) : ∃ j, j0 ≤ j ∧ j < j0 + K ∧ Good (2 ^ j * (b / r : ℝ)) := by
  by_contra hcon
  push Not at hcon
  have hcop : ∀ j, Nat.Coprime (2 ^ j * b) r := by
    intro j
    apply Nat.Coprime.mul_left _ hb
    apply Nat.Coprime.pow_left
    exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 hodd
  have horb : ∀ j, (2 : ℝ) ^ j * (b / r) = ((2 ^ j * b : ℕ) : ℝ) / r := by
    intro j; push_cast; ring
  have hgrow : ∀ i, i ≤ K → dd (2 ^ (j0 + i) * (b / r : ℝ)) = 2 ^ i * dd (2 ^ j0 * (b / r : ℝ)) := by
    intro i
    induction i with
    | zero => intro _; simp
    | succ i ih =>
      intro hi
      have hng := hcon (j0 + i) (by omega) (by omega)
      rw [show (2 : ℝ) ^ (j0 + (i + 1)) * (b / r) = 2 * (2 ^ (j0 + i) * (b / r)) by ring,
        dd_double _ hng, ih (by omega)]
      ring
  have h1 := hgrow K le_rfl
  have hlo := dd_ge (2 ^ j0 * b) r (by omega) (hcop j0)
  rw [← horb] at hlo
  have hhi := dd_le_half (2 ^ (j0 + K) * (b / r : ℝ))
  rw [h1] at hhi
  have hr' : (0 : ℝ) < r := by positivity
  have hK' : (r : ℝ) ≤ 2 ^ K := by exact_mod_cast hK
  have : (2 : ℝ) ^ K * (1 / r) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ K * (1 / r) ≤ 2 ^ K * dd (2 ^ j0 * (b / r : ℝ)) :=
          mul_le_mul_of_nonneg_left hlo (by positivity)
      _ ≤ 1 / 2 := hhi
  rw [mul_one_div, div_le_iff₀ hr'] at this
  linarith

lemma what_succ (q : ℝ) (L : ℕ) (θ : ℝ) : what q (L + 1) θ = g q θ * what q L (2 * θ) := by
  unfold what
  rw [prod_range_succ', mul_comm]
  simp only [pow_zero, one_mul]
  have : ∏ j ∈ range L, g q (2 ^ (j + 1) * θ) = ∏ j ∈ range L, g q (2 ^ j * (2 * θ)) :=
    prod_congr rfl (fun j _ => by rw [pow_succ, mul_assoc, mul_comm 2 θ])
  rw [this]

/-- product bound from good positions -/
lemma what_le_good {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (L : ℕ) (θ : ℝ) :
    ‖what q L θ‖ ≤ rho4 q ^ ((range L).filter (fun j => Good (2 ^ j * θ))).card := by
  classical
  unfold what
  rw [norm_prod]
  have hr0 : 0 ≤ rho4 q := Real.sqrt_nonneg _
  calc ∏ j ∈ range L, ‖g q (2 ^ j * θ)‖ ≤ ∏ j ∈ range L, (if Good (2 ^ j * θ) then rho4 q else 1) := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j _
        split_ifs with h
        · exact norm_g_good h0 h1 _ h
        · exact norm_g_le_one h0 h1 _
    _ = rho4 q ^ ((range L).filter (fun j => Good (2 ^ j * θ))).card := by
        rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- at least `⌊L/K⌋` good positions below `L` (odd `r`) -/
lemma card_good (b r : ℕ) (hr : 3 ≤ r) (hodd : ¬ 2 ∣ r) (hb : Nat.Coprime b r) (K : ℕ) (hK1 : 1 ≤ K)
    (hK : r ≤ 2 ^ K) (L : ℕ) :
    L / K ≤ ((range L).filter (fun j => Good (2 ^ j * (b / r : ℝ)))).card := by
  classical
  have hw := fun i => window_good b r hr hodd hb K hK (i * K)
  choose f hf1 hf2 hf3 using hw
  have hinj : Set.InjOn f (range (L / K)) := by
    intro i _ i' _ he
    have a1 := hf1 i; have a2 := hf2 i; have b1 := hf1 i'; have b2 := hf2 i'
    rw [he] at a1 a2
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i + 1) * K ≤ i' * K := Nat.mul_le_mul_right K h
      nlinarith
    · have : (i' + 1) * K ≤ i * K := Nat.mul_le_mul_right K h
      nlinarith
  have hsub : (range (L / K)).image f ⊆ (range L).filter (fun j => Good (2 ^ j * (b / r : ℝ))) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    simp only [mem_filter, mem_range]
    refine ⟨?_, hf3 i⟩
    have := hf2 i
    have hi' := mem_range.1 hi
    have : (i + 1) * K ≤ L := by
      have := Nat.lt_div_iff_mul_lt hK1 |>.mp hi' |> fun _ => (Nat.le_div_iff_mul_le hK1).1 hi'
      linarith
    nlinarith
  calc L / K = ((range (L / K)).image f).card := by rw [card_image_of_injOn hinj, card_range]
    _ ≤ _ := card_le_card hsub

/-- **Pointwise decay.** For squarefree `r ≥ 3`, `b` coprime to `r`, `r ≤ 2^K` (`K ≥ 1`), and every `L`:
`|ŵ(b/r)| ≤ ρ₄^{⌊(L−1)/K⌋}`. -/
theorem what_pointwise {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (b r : ℕ) (hr : 3 ≤ r) (hsf : Squarefree r)
    (hb : Nat.Coprime b r) (K : ℕ) (hK1 : 1 ≤ K) (hK : r ≤ 2 ^ K) (L : ℕ) :
    ‖what q L (b / r)‖ ≤ rho4 q ^ ((L - 1) / K) := by
  have hr0 : 0 ≤ rho4 q := Real.sqrt_nonneg _
  have hr1 := rho4_le_one h0 h1
  by_cases hodd : 2 ∣ r
  · -- r = 2 r_o
    obtain ⟨ro, rfl⟩ := hodd
    have hro : ¬ 2 ∣ ro := by
      intro h2; obtain ⟨c, rfl⟩ := h2
      have := hsf 2 ⟨c, by ring⟩
      exact absurd this (by decide)
    have hro3 : 3 ≤ ro := by
      by_contra h; push Not at h
      interval_cases ro <;> simp_all
    have hbo : Nat.Coprime b ro := Nat.Coprime.coprime_mul_left_right hb
    rcases Nat.eq_zero_or_pos L with hL | hL
    · subst hL; simp [what]
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have e : what q (L' + 1) (b / (2 * ro : ℕ)) = g q (b / (2 * ro : ℕ)) * what q L' (b / ro) := by
      rw [what_succ]
      have : (2 : ℝ) * (b / (2 * ro : ℕ)) = b / ro := by
        have : (ro : ℝ) ≠ 0 := by positivity
        push_cast; field_simp
      rw [this]
    rw [e, norm_mul]
    have hg := norm_g_le_one h0 h1 (b / (2 * ro : ℕ))
    have hw := what_le_good h0 h1 L' (b / ro)
    have hc := card_good b ro hro3 hro hbo K hK1 (le_trans (by omega) hK) L'
    simp only [Nat.add_sub_cancel]
    calc ‖g q (b / (2 * ro : ℕ))‖ * ‖what q L' (b / ro)‖ ≤ 1 * ‖what q L' (b / ro)‖ :=
          mul_le_mul_of_nonneg_right hg (norm_nonneg _)
      _ ≤ rho4 q ^ ((range L').filter (fun j => Good (2 ^ j * (b / ro : ℝ)))).card := by
          rw [one_mul]; exact hw
      _ ≤ rho4 q ^ (L' / K) := pow_le_pow_of_le_one hr0 hr1 hc
  · have hw := what_le_good h0 h1 L (b / r)
    have hc := card_good b r hr hodd hb K hK1 hK L
    calc ‖what q L (b / r)‖ ≤ rho4 q ^ ((range L).filter (fun j => Good (2 ^ j * (b / r : ℝ)))).card := hw
      _ ≤ rho4 q ^ (L / K) := pow_le_pow_of_le_one hr0 hr1 hc
      _ ≤ rho4 q ^ ((L - 1) / K) := pow_le_pow_of_le_one hr0 hr1 (Nat.div_le_div_right (by omega))

end E5
