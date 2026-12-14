import E5.CertVar

/-!
# Separated points, `|g| ≤ 1`, and `φ(n) ≥ √(n/2)`
-/

namespace E5

open Real Finset

lemma norm_g_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (t : ℝ) : ‖g q t‖ ≤ 1 := by
  have := normSq_g q t
  have : ‖g q t‖ ^ 2 ≤ 1 := by
    rw [this]; have : 0 ≤ 4 * q * (1 - q) := by nlinarith
    nlinarith [sq_nonneg (Real.sin (π * t))]
  nlinarith [norm_nonneg (g q t)]

/-- `|ŵ(θ)| ≤ Π_{j<b} |g(2^j θ)|` for `b ≤ L` -/
lemma norm_what_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (L b : ℕ) (hb : b ≤ L) (θ : ℝ) :
    ‖what q L θ‖ ≤ ∏ j ∈ range b, ‖g q (2 ^ j * θ)‖ := by
  unfold what
  rw [norm_prod, ← prod_range_mul_prod_Ico _ hb]
  have : ∏ j ∈ Ico b L, ‖g q (2 ^ j * θ)‖ ≤ 1 :=
    prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_g_le_one h0 h1 _)
  have h2 : 0 ≤ ∏ j ∈ range b, ‖g q (2 ^ j * θ)‖ := prod_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- `Π_{j<b} |g(2^j x)| = Π_{i=1}^{b} |g((k+u)/2^i)|` with `2^b x = k + u` -/
lemma prod_reflect (q x : ℝ) (b : ℕ) :
    ∏ j ∈ range b, ‖g q (2 ^ j * x)‖ = ∏ i ∈ range b, ‖g q ((2 ^ b * x) / 2 ^ (i + 1))‖ := by
  rw [← prod_range_reflect]
  apply prod_congr rfl; intro j hj
  have hj' : j < b := mem_range.1 hj
  congr 2
  have hb : (2 : ℝ) ^ b = 2 ^ (b - 1 - j) * 2 ^ (j + 1) := by rw [← pow_add]; congr 1; omega
  rw [hb]; field_simp

/-- **Sums over separated points.** -/
theorem sum_separated (P : Params) (E h : ℕ → ℕ) (hLo hHi : ℕ) (hc : certOK P E h hLo hHi = true)
    (hp : P.pa = 1 ∧ P.pb = 1)
    (q : ℝ) (hqlo : 1 - (P.qn : ℝ) / P.qd ≤ q) (hqhi : q ≤ (P.qn : ℝ) / P.qd) (b : ℕ)
    (X : Finset ℝ) (hX : ∀ x ∈ X, 0 ≤ x ∧ x < 1)
    (hsep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → (2 : ℝ)⁻¹ ^ b ≤ |x - y|) :
    ∑ x ∈ X, ∏ j ∈ range b, ‖g q (2 ^ j * x)‖ ≤
      (2 ^ P.m : ℕ) * ((hHi : ℝ) / hLo) * ((P.lamN : ℝ) / P.lamD) ^ b := by
  have h2b : (0 : ℝ) < 2 ^ b := by positivity
  set kx : ℝ → ℕ := fun x => ⌊2 ^ b * x⌋₊
  set ux : ℝ → ℝ := fun x => 2 ^ b * x - kx x
  have hinj : Set.InjOn kx X := by
    intro x hx y hy hxy
    by_contra hne
    have hs := hsep x hx y hy hne
    have hx0 := (hX x hx).1
    have hy0 := (hX y hy).1
    have a1 := Nat.floor_le (show 0 ≤ 2 ^ b * x by positivity)
    have a2 := Nat.lt_floor_add_one (2 ^ b * x)
    have b1 := Nat.floor_le (show 0 ≤ 2 ^ b * y by positivity)
    have b2 := Nat.lt_floor_add_one (2 ^ b * y)
    simp only [kx] at hxy
    rw [hxy] at a1 a2
    have : |2 ^ b * x - 2 ^ b * y| < 1 := by rw [abs_lt]; constructor <;> linarith
    rw [← mul_sub, abs_mul, abs_of_pos h2b] at this
    have : (2 : ℝ) ^ b * |x - y| ≥ 1 := by
      calc (2 : ℝ) ^ b * |x - y| ≥ 2 ^ b * 2⁻¹ ^ b := mul_le_mul_of_nonneg_left hs h2b.le
        _ = 1 := by rw [← mul_pow]; norm_num
    linarith
  -- base points
  classical
  set u : ℕ → ℝ := fun k => if hk : ∃ x ∈ X, kx x = k then ux (Classical.choose hk) else 0
  have hu : ∀ x ∈ X, u (kx x) = ux x := by
    intro x hx
    have hk : ∃ y ∈ X, kx y = kx x := ⟨x, hx, rfl⟩
    simp only [u, dif_pos hk]
    have := Classical.choose_spec hk
    rw [hinj this.1 hx this.2]
  have hu0 : ∀ k, 0 ≤ u k := by
    intro k; simp only [u]; split_ifs with hk
    · simp only [ux, kx]; have := (hX _ (Classical.choose_spec hk).1).1
      linarith [Nat.floor_le (show 0 ≤ 2 ^ b * Classical.choose hk by positivity)]
    · exact le_rfl
  have hu1 : ∀ k, u k < 1 := by
    intro k; simp only [u]; split_ifs with hk
    · simp only [ux, kx]; linarith [Nat.lt_floor_add_one (2 ^ b * Classical.choose hk)]
    · norm_num
  have key := cert_sound_var P E h hLo hHi hc q hqlo hqhi b u hu0 hu1
  rw [hp.1, hp.2, Nat.cast_one, div_one] at key
  refine le_trans ?_ key
  -- the sum over X is a sub-sum of Bvar
  have hk_lt : ∀ x ∈ X, kx x < 2 ^ b := by
    intro x hx
    have hx1 := (hX x hx).2
    simp only [kx]
    rw [Nat.floor_lt (by have := (hX x hx).1; positivity)]
    push_cast; nlinarith
  have e : ∑ x ∈ X, ∏ j ∈ range b, ‖g q (2 ^ j * x)‖ =
      ∑ k ∈ X.image kx, ∏ i ∈ range b, ‖g q ((k + u k) / 2 ^ (i + 1))‖ ^ (1 : ℝ) := by
    rw [sum_image hinj]
    apply sum_congr rfl; intro x hx
    rw [prod_reflect, hu x hx]
    apply prod_congr rfl; intro i _
    rw [Real.rpow_one]; congr 3; simp only [ux]; ring
  rw [e]
  unfold Bvar
  apply sum_le_sum_of_subset_of_nonneg
  · intro k hk; obtain ⟨x, hx, rfl⟩ := mem_image.1 hk; exact mem_range.2 (hk_lt x hx)
  · intro k _ _; apply prod_nonneg; intro i _; exact Real.rpow_nonneg (norm_nonneg _) _

/-! ## `φ(n) ≥ √(n/2)` -/

lemma totient_sq (n : ℕ) : n ≤ (if 2 ∣ n then 2 else 1) * Nat.totient n ^ 2 := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [Nat.totient_prime_pow hp hk]
    by_cases h2 : p = 2
    · subst h2
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
      rw [if_pos this]
      simp only [Nat.add_one_sub_one, mul_one]
      calc 2 ^ k ≤ 2 * 2 ^ (2 * (k - 1)) := by
            rw [← pow_succ']; apply Nat.pow_le_pow_right (by norm_num); omega
        _ = 2 * (2 ^ (k - 1)) ^ 2 := by rw [← pow_mul, mul_comm (k - 1)]
    · have hp3 : 3 ≤ p := by have := hp.two_le; omega
      have hnd : ¬ 2 ∣ p ^ k := by
        intro hd
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 (Nat.prime_two.dvd_of_dvd_pow hd)
        exact h2 this.symm
      rw [if_neg hnd, one_mul]
      have h1 : p ≤ (p - 1) ^ 2 := by
        have : 2 ≤ p - 1 := by omega
        calc p = (p - 1) + 1 := by omega
          _ ≤ (p - 1) * (p - 1) := by nlinarith
          _ = (p - 1) ^ 2 := by ring
      calc p ^ k = p ^ (k - 1) * p := by rw [← pow_succ]; congr 1; omega
        _ ≤ p ^ (2 * (k - 1)) * (p - 1) ^ 2 := by
            apply Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) h1
        _ = (p ^ (k - 1) * (p - 1)) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm (k - 1)]
  | zero => simp
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.totient_mul hab]
    have hind : (if 2 ∣ a * b then 2 else 1) = (if 2 ∣ a then 2 else 1) * (if 2 ∣ b then 2 else 1) := by
      by_cases h1 : 2 ∣ a <;> by_cases h2 : 2 ∣ b
      · exfalso
        have := Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 hab)
        norm_num at this
      · rw [if_pos (dvd_mul_of_dvd_left h1 b), if_pos h1, if_neg h2]
      · rw [if_pos (dvd_mul_of_dvd_right h2 a), if_neg h1, if_pos h2]
      · have : ¬ 2 ∣ a * b := by
          intro hd; rcases (Nat.Prime.dvd_mul Nat.prime_two).1 hd with h | h
          · exact h1 h
          · exact h2 h
        rw [if_neg this, if_neg h1, if_neg h2]
    rw [hind]
    calc a * b ≤ ((if 2 ∣ a then 2 else 1) * Nat.totient a ^ 2) * ((if 2 ∣ b then 2 else 1) * Nat.totient b ^ 2) :=
          Nat.mul_le_mul iha ihb
      _ = _ := by ring

lemma totient_lower (n : ℕ) : (n : ℝ) ≤ 2 * (Nat.totient n : ℝ) ^ 2 := by
  have := totient_sq n
  have h : ((if 2 ∣ n then 2 else 1 : ℕ) : ℝ) ≤ 2 := by split_ifs <;> norm_num
  have : (n : ℝ) ≤ ((if 2 ∣ n then 2 else 1 : ℕ) : ℝ) * (Nat.totient n : ℝ) ^ 2 := by exact_mod_cast this
  nlinarith [sq_nonneg (Nat.totient n : ℝ)]

end E5
