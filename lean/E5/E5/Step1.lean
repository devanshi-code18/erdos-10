import E5.Arcs

/-!
# Step 1 assembled: `sup_θ |S(θ) − S_Q(θ)| ≤ K · N^{4/5} · L^4` with `Q = 2^{⌊2L/5⌋}`, `Q′ = 2^{L−⌊2L/5⌋}`

Modulo `LemmaG` (paper Lemma 6.13) on the major arcs `q ≤ Q` and `VaughanMinor` on the minor arcs
`Q < q ≤ Q′`; the arcs come from Dirichlet's theorem with parameter `Q′` (Mathlib).
-/

namespace E5

open Real Finset ArithmeticFunction

/-- Dirichlet's approximation theorem with a reduced fraction -/
lemma dirichlet_coprime (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ n ∧ ∃ a : ℤ, Int.gcd a q = 1 ∧ |θ - a / q| ≤ 1 / ((q : ℝ) * n) := by
  obtain ⟨j, k, hk0, hkn, hjk⟩ := Real.exists_int_int_abs_mul_sub_le θ hn
  set g := Int.gcd j k
  have hg0 : 0 < g := Int.gcd_pos_of_ne_zero_right j hk0.ne'
  have hgk : (g : ℤ) ∣ k := Int.gcd_dvd_right j k
  have hgj : (g : ℤ) ∣ j := Int.gcd_dvd_left j k
  obtain ⟨k', hk'⟩ := hgk
  obtain ⟨j', hj'⟩ := hgj
  have hk'0 : 0 < k' := by
    have : (0 : ℤ) < g := by exact_mod_cast hg0
    rw [hk'] at hk0; exact pos_of_mul_pos_right hk0 this.le
  refine ⟨k'.toNat, by omega, ?_, j', ?_, ?_⟩
  · have : k' ≤ k := by rw [hk']; exact le_mul_of_one_le_left hk'0.le (by exact_mod_cast hg0)
    omega
  · have h := Int.gcd_div_gcd_div_gcd (show 0 < Int.gcd j k from hg0)
    have e1 : j / (g : ℤ) = j' := by rw [hj']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
    have e2 : k / (g : ℤ) = k' := by rw [hk']; exact Int.mul_ediv_cancel_left _ (by exact_mod_cast hg0.ne')
    rw [e1, e2] at h
    rwa [Int.toNat_of_nonneg hk'0.le]
  · have hkq : ((k'.toNat : ℕ) : ℝ) = (k' : ℝ) := by rw [← Int.cast_natCast, Int.toNat_of_nonneg hk'0.le]
    rw [hkq]
    have hk'r : (0 : ℝ) < k' := by exact_mod_cast hk'0
    have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
    have hkr : (k : ℝ) = g * k' := by rw [hk']; push_cast; ring
    have hjr : (j : ℝ) = g * j' := by rw [hj']; push_cast; ring
    have e : θ - j' / k' = (k * θ - j) / k := by rw [hkr, hjr]; field_simp
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk0
    rw [e, abs_div, abs_of_pos hkpos, div_le_iff₀ hkpos]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    calc |↑k * θ - ↑j| ≤ 1 / (↑n + 1) := hjk
      _ ≤ 1 / n := one_div_le_one_div_of_le hn' (by linarith)
      _ ≤ 1 / (↑k' * ↑n) * ↑k := by
          rw [hkr]; field_simp
          have : (1 : ℝ) ≤ g := by exact_mod_cast hg0
          nlinarith

/-- `S` as a sum over `1 ≤ n ≤ N − 1` -/
lemma SL_eq (L : ℕ) (θ : ℝ) :
    SL L θ = ∑ n ∈ Icc 1 (2 ^ L - 1), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ) := by
  unfold SL
  have : range (2 ^ L) = insert 0 (Icc 1 (2 ^ L - 1)) := by
    ext n; simp only [mem_range, mem_insert, mem_Icc]
    have := Nat.one_le_two_pow (n := L); omega
  rw [this, sum_insert (by simp)]
  simp

lemma VN_eq (L : ℕ) (β : ℝ) : VN (2 ^ L) β = 1 + ∑ n ∈ (Icc 1 (2 ^ L - 1) : Finset ℕ), ee (n * β) := by
  unfold VN
  have : range (2 ^ L) = insert 0 (Icc 1 (2 ^ L - 1)) := by
    ext n; simp only [mem_range, mem_insert, mem_Icc]
    have := Nat.one_le_two_pow (n := L); omega
  rw [this, sum_insert (by simp)]
  simp [ee_zero]

/-- powers of two with real exponents -/
lemma two_rpow_le {e f : ℝ} (h : e ≤ f) : (2 : ℝ) ^ e ≤ (2 : ℝ) ^ f :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) h

lemma sqrt_two_pow (n : ℕ) : √((2 : ℝ) ^ n) = (2 : ℝ) ^ ((n : ℝ) / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf

lemma npow_rpow (n : ℕ) : (2 : ℝ) ^ n = (2 : ℝ) ^ (n : ℝ) := (Real.rpow_natCast 2 n).symm

/-- `N^{4/5}` -/
noncomputable def E45 (L : ℕ) : ℝ := (2 : ℝ) ^ ((4 : ℝ) / 5 * L)

lemma E45_pos (L : ℕ) : 0 < E45 L := by unfold E45; positivity

lemma E45_ge_one (L : ℕ) : 1 ≤ E45 L := Real.one_le_rpow (by norm_num) (by positivity)

lemma pw_le (L : ℕ) (e : ℝ) (he : e ≤ (4 : ℝ) / 5 * L + 1) : (2 : ℝ) ^ e ≤ 2 * E45 L := by
  calc (2 : ℝ) ^ e ≤ (2 : ℝ) ^ ((4 : ℝ) / 5 * L + 1) := two_rpow_le he
    _ = 2 * E45 L := by rw [Real.rpow_add (by norm_num), Real.rpow_one, E45]; ring

lemma pw_le' (L : ℕ) (e : ℝ) (he : e ≤ (4 : ℝ) / 5 * L) : (2 : ℝ) ^ e ≤ E45 L := two_rpow_le he

/-- the setup: `A = ⌊2L/5⌋`, `c = L − A` -/
structure Setup (L A c : ℕ) : Prop where
  hL : 10 ≤ L
  hA1 : 5 * A ≤ 2 * L
  hA2 : 2 * L ≤ 5 * A + 4
  hLc : A + c = L

lemma setup_of (L : ℕ) (hL : 10 ≤ L) : Setup L (2 * L / 5) (L - 2 * L / 5) :=
  ⟨hL, by omega, by omega, by omega⟩

lemma model_major_bound {L A c : ℕ} (S : Setup L A c) (q0 : ℕ) (hq : (q0 : ℝ) ≤ 2 ^ A) :
    3 * √(2 * 2 ^ A) * q0 + (8 * A + 6) * 4 ^ A ≤ (3 * √2 + 14) * E45 L * L ^ 4 := by
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast S.hL
  have hAr1 : 5 * (A : ℝ) ≤ 2 * L := by exact_mod_cast S.hA1
  have hE := E45_pos L
  have h1 : √(2 * 2 ^ A) * q0 ≤ √2 * E45 L := by
    rw [Real.sqrt_mul (by norm_num), mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    calc √((2 : ℝ) ^ A) * q0 ≤ √((2 : ℝ) ^ A) * 2 ^ A := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (2 : ℝ) ^ ((A : ℝ) / 2 + A) := by
          rw [sqrt_two_pow, npow_rpow A, ← Real.rpow_add (by norm_num)]
      _ ≤ E45 L := pw_le' L _ (by linarith)
  have h2 : (4 : ℝ) ^ A ≤ E45 L := by
    rw [show (4 : ℝ) ^ A = 2 ^ ((2 * A : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; norm_num]
    exact pw_le' L _ (by push_cast; linarith)
  have h3 : (8 * (A : ℝ) + 6) ≤ 14 * L := by linarith
  have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    calc (L : ℝ) = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have k1 : 3 * √(2 * 2 ^ A) * q0 ≤ 3 * √2 * E45 L * L ^ 4 := by
    have : 0 ≤ 3 * √2 * E45 L := by positivity
    calc 3 * √(2 * 2 ^ A) * q0 = 3 * (√(2 * 2 ^ A) * q0) := by ring
      _ ≤ 3 * (√2 * E45 L) := by linarith
      _ = 3 * √2 * E45 L * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 this
  have k2 : (8 * (A : ℝ) + 6) * 4 ^ A ≤ 14 * E45 L * L ^ 4 := by
    calc (8 * (A : ℝ) + 6) * 4 ^ A ≤ (14 * L) * E45 L := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 14 * E45 L * L := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL4 (by positivity)
  calc _ ≤ 3 * √2 * E45 L * L ^ 4 + 14 * E45 L * L ^ 4 := add_le_add k1 k2
    _ = _ := by ring

lemma model_minor_bound {L A c : ℕ} (S : Setup L A c) (q0 : ℕ) (hq : (q0 : ℝ) ≤ 2 ^ c) :
    3 * √(2 * 2 ^ A) * q0 + (8 * A + 6) * 4 ^ A ≤ 34 * E45 L * L ^ 4 := by
  have hLr : (10 : ℝ) ≤ L := by exact_mod_cast S.hL
  have hAr1 : 5 * (A : ℝ) ≤ 2 * L := by exact_mod_cast S.hA1
  have hAr2 : 2 * (L : ℝ) ≤ 5 * A + 4 := by exact_mod_cast S.hA2
  have hcr : (c : ℝ) = L - A := by have := S.hLc; have : (A : ℝ) + c = L := by exact_mod_cast this
                                   linarith
  have hE := E45_pos L
  have h1 : √(2 * 2 ^ A) * q0 ≤ 2 * E45 L := by
    calc √(2 * 2 ^ A) * q0 ≤ √(2 * 2 ^ A) * 2 ^ c := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = (2 : ℝ) ^ (((A + 1 : ℕ) : ℝ) / 2 + c) := by
          rw [show (2 : ℝ) * 2 ^ A = 2 ^ (A + 1) by ring, sqrt_two_pow, npow_rpow c,
            ← Real.rpow_add (by norm_num)]
      _ ≤ 2 * E45 L := pw_le L _ (by push_cast; rw [hcr]; linarith)
  have h2 : (4 : ℝ) ^ A ≤ E45 L := by
    rw [show (4 : ℝ) ^ A = 2 ^ ((2 * A : ℕ) : ℝ) by rw [Real.rpow_natCast, pow_mul]; norm_num]
    exact pw_le' L _ (by push_cast; linarith)
  have h3 : (8 * (A : ℝ) + 6) ≤ 14 * L := by linarith
  have hL4 : (L : ℝ) ≤ (L : ℝ) ^ 4 := by
    calc (L : ℝ) = L ^ 1 := (pow_one _).symm
      _ ≤ L ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 4 := one_le_pow₀ (by linarith)
  have k1 : 3 * √(2 * 2 ^ A) * q0 ≤ 6 * E45 L * L ^ 4 := by
    calc 3 * √(2 * 2 ^ A) * q0 = 3 * (√(2 * 2 ^ A) * q0) := by ring
      _ ≤ 3 * (2 * E45 L) := by linarith
      _ = 6 * E45 L * 1 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (by positivity)
  have k2 : (8 * (A : ℝ) + 6) * 4 ^ A ≤ 28 * E45 L * L ^ 4 := by
    calc (8 * (A : ℝ) + 6) * 4 ^ A ≤ (14 * L) * E45 L := mul_le_mul h3 h2 (by positivity) (by positivity)
      _ = 14 * E45 L * L := by ring
      _ ≤ 28 * E45 L * L := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hL4 (by positivity)
  calc _ ≤ 6 * E45 L * L ^ 4 + 28 * E45 L * L ^ 4 := add_le_add k1 k2
    _ = _ := by ring

lemma x_facts (L : ℕ) (hL : 10 ≤ L) :
    2 ≤ 2 ^ L - 1 ∧ ((2 ^ L - 1 : ℕ) : ℝ) ≤ 2 ^ L ∧ (1 : ℝ) ≤ ((2 ^ L - 1 : ℕ) : ℝ) := by
  have h1 : 2 ^ 10 ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h2 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
  refine ⟨by omega, ?_, ?_⟩
  · push_cast [h2]; linarith
  · exact_mod_cast (show 1 ≤ 2 ^ L - 1 by omega)

lemma log_le_L (L : ℕ) (y : ℝ) (hy : 0 < y) (hyL : y ≤ 2 ^ L) : Real.log y ≤ L := by
  calc Real.log y ≤ Real.log (2 ^ L) := Real.log_le_log hy hyL
    _ = L * Real.log 2 := by rw [Real.log_pow]
    _ ≤ L := by
        have := Real.log_two_lt_d9
        have h0 : (0 : ℝ) ≤ L := by positivity
        nlinarith

end E5
