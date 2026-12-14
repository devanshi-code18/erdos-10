import Mathlib

/-!
# Paper v22, Theorem 10.22 `thm:barriers-blocks`: block statistics decide large geometric sums

Setting (paper, §"Phase-4 barriers"): `e ∣ 2^T − 1`, `k ∈ ℤ`, `S = Σ_{a<T} e(2^a k/e)` with
`e(x) = exp(2πix)`, and `w ∈ {0,1}^T` the period of the binary expansion of `k/e`.

Formalization (all kernel proofs):
* `digit y n = ⌊2^n y⌋ mod 2` is the `n`-th binary digit (`n ≥ 1`) of the fractional part of `y`;
  for `y = k/e` it is `T`-periodic (`digit_periodic`), so `w = (digit y 1, …, digit y T)`.
* `block y T m a : Fin m → Bool` is the cyclic `m`-block of `w` starting after position `a`, i.e.
  `(w_{a+1}, …, w_{a+m})` with indices mod `T`; `val u = Σ_j u_j 2^{-(j+1)}` is `0.u`.
* `nu y T m u = #{a < T : block a = u} / T` is the empirical law `ν_m` of the `T` cyclic blocks.
* `blocks_inequality`: `|S/T − Σ_{u ∈ {0,1}^m} ν_m(u) e(0.u)| ≤ 2π·2^{-m}`.
* `forces_far_from_uniform`: `|S| ≥ T^{1−η}` and `m ≥ η log₂ T + 4` force `‖ν_m − U_m‖₁ ≥ T^{-η}/2`.
* `converse`: `|Σ_u ν_m(u) e(0.u)| ≥ 2T^{-η}` and `2π 2^{-m} ≤ T^{-η}` give `|S| ≥ T^{1−η}`.
The counting bound for `e = 2^T − 1` (Bretagnolle–Huber–Carol) and the Bernoulli sharpness
statement of the theorem are not formalized here.
-/
namespace Erdos10.E2.Blocks

open Complex Real Finset

/-- `e(x) = exp(2πix)`. -/
noncomputable def ee (x : ℝ) : ℂ := Complex.exp (2 * π * I * x)

/-- The `n`-th binary digit of the fractional part of `y` (`n ≥ 1`): `⌊2^n y⌋ mod 2`. -/
noncomputable def digit (y : ℝ) (n : ℕ) : Bool := decide (⌊(2 : ℝ) ^ n * y⌋ % 2 = 1)

/-- The cyclic `m`-block of the period word `w = (digit y 1, …, digit y T)` starting after `a`. -/
noncomputable def block (y : ℝ) (T m a : ℕ) : Fin m → Bool := fun j => digit y ((a + j) % T + 1)

/-- `0.u = Σ_{j<m} u_j 2^{-(j+1)}`. -/
noncomputable def val {m : ℕ} (u : Fin m → Bool) : ℝ :=
  ∑ j : Fin m, (if u j then (1 : ℝ) else 0) / 2 ^ ((j : ℕ) + 1)

/-- The empirical law of the `T` cyclic `m`-blocks. -/
noncomputable def nu (y : ℝ) (T m : ℕ) (u : Fin m → Bool) : ℝ :=
  ((range T).filter (fun a => block y T m a = u)).card / T

/-- `S = Σ_{a<T} e(2^a k/e)`. -/
noncomputable def S (k : ℤ) (e T : ℕ) : ℂ := ∑ a ∈ range T, ee ((2 : ℝ) ^ a * (k / e))

theorem ee_add_int (x : ℝ) (n : ℤ) : ee (x + n) = ee x := by
  unfold ee
  have : (2 * π * I * ((x + n : ℝ) : ℂ)) = 2 * π * I * (x : ℂ) + n * (2 * π * I) := by
    push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem norm_ee_sub (s t : ℝ) : ‖ee s - ee t‖ ≤ 2 * π * |s - t| := by
  have h : ee s - ee t = ee t * (Complex.exp (I * ((2 * π * (s - t) : ℝ) : ℂ)) - 1) := by
    unfold ee
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [h, norm_mul]
  have h1 : ‖ee t‖ = 1 := by
    unfold ee
    have : (2 * π * I * (t : ℂ)) = ((2 * π * t : ℝ) : ℂ) * I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [h1, one_mul]
  calc ‖Complex.exp (I * ((2 * π * (s - t) : ℝ) : ℂ)) - 1‖ ≤ ‖(2 * π * (s - t) : ℝ)‖ :=
        Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = 2 * π * |s - t| := by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]

/-- `⌊2^n y⌋ = 2 ⌊2^{n-1} y⌋ + d` with `d ∈ {0,1}`, and `d` is `digit y n`. -/
theorem floor_succ (y : ℝ) (n : ℕ) :
    ⌊(2 : ℝ) ^ (n + 1) * y⌋ = 2 * ⌊(2 : ℝ) ^ n * y⌋ + (if digit y (n + 1) then 1 else 0) := by
  set D := ⌊(2 : ℝ) ^ n * y⌋
  have h1 := Int.floor_le ((2 : ℝ) ^ n * y)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
  have hpow : (2 : ℝ) ^ (n + 1) * y = 2 * ((2 : ℝ) ^ n * y) := by ring
  have hlo : 2 * D ≤ ⌊(2 : ℝ) ^ (n + 1) * y⌋ := by
    rw [Int.le_floor, hpow]; push_cast; linarith
  have hhi : ⌊(2 : ℝ) ^ (n + 1) * y⌋ < 2 * D + 2 := by
    rw [Int.floor_lt, hpow]; push_cast; linarith
  unfold digit
  by_cases h : ⌊(2 : ℝ) ^ (n + 1) * y⌋ = 2 * D
  · rw [h]
    simp
  · have h' : ⌊(2 : ℝ) ^ (n + 1) * y⌋ = 2 * D + 1 := by omega
    rw [h']
    simp

/-- For `y = k/e` with `e ∣ 2^T − 1`, the digits are `T`-periodic (from position 1 on). -/
theorem digit_periodic (k : ℤ) (e T : ℕ) (he : 0 < e) (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (n : ℕ)
    (hn : 1 ≤ n) : digit ((k : ℝ) / e) (n + T) = digit ((k : ℝ) / e) n := by
  obtain ⟨c, hc⟩ := hdvd
  have he' : (e : ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hshift : (2 : ℝ) ^ (n + T) * ((k : ℝ) / e) =
      (2 : ℝ) ^ n * ((k : ℝ) / e) + ((2 ^ n * c * k : ℤ) : ℝ) := by
    have hc' : ((2 : ℝ) ^ T - 1) = e * c := by exact_mod_cast hc
    have h2T : (2 : ℝ) ^ T = 1 + e * c := by linarith
    rw [pow_add, h2T]
    push_cast
    field_simp
  unfold digit
  rw [hshift, Int.floor_add_intCast]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have : (2 : ℤ) ^ (m + 1) * c * k = 2 * (2 ^ m * c * k) := by ring
  rw [this, Int.add_mul_emod_self_left]

theorem digit_periodic_mul (k : ℤ) (e T : ℕ) (he : 0 < e) (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (n q : ℕ)
    (hn : 1 ≤ n) : digit ((k : ℝ) / e) (n + T * q) = digit ((k : ℝ) / e) n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show n + T * (q + 1) = (n + T * q) + T by ring]
    rw [digit_periodic k e T he hdvd _ (by omega), ih]

/-- Telescoping: `Σ_{j<m} d_{a+j+1} 2^{-(j+1)} = ⌊2^{a+m} y⌋/2^m − ⌊2^a y⌋`. -/
theorem digits_sum (y : ℝ) (a m : ℕ) :
    ∑ j ∈ range m, (if digit y (a + j + 1) then (1 : ℝ) else 0) / 2 ^ (j + 1) =
      (⌊(2 : ℝ) ^ (a + m) * y⌋ : ℝ) / 2 ^ m - ⌊(2 : ℝ) ^ a * y⌋ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h := floor_succ y (a + m)
    rw [show a + (m + 1) = a + m + 1 by ring]
    have h' : (⌊(2 : ℝ) ^ (a + m + 1) * y⌋ : ℝ) =
        2 * ⌊(2 : ℝ) ^ (a + m) * y⌋ + (if digit y (a + m + 1) then 1 else 0) := by
      rw [h]; push_cast; split_ifs <;> simp
    rw [h']
    field_simp
    ring

/-- The block value approximates the fractional part from below within `2^{-m}`. -/
theorem val_block_approx (k : ℤ) (e T : ℕ) (he : 0 < e) (_hT : 0 < T)
    (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (m a : ℕ) :
    0 ≤ ((2 : ℝ) ^ a * ((k : ℝ) / e) - ⌊(2 : ℝ) ^ a * ((k : ℝ) / e)⌋) -
        val (block ((k : ℝ) / e) T m a) ∧
      ((2 : ℝ) ^ a * ((k : ℝ) / e) - ⌊(2 : ℝ) ^ a * ((k : ℝ) / e)⌋) -
        val (block ((k : ℝ) / e) T m a) < 1 / 2 ^ m := by
  set y : ℝ := (k : ℝ) / e
  have hv : val (block y T m a) =
      ∑ j ∈ range m, (if digit y (a + j + 1) then (1 : ℝ) else 0) / 2 ^ (j + 1) := by
    unfold val block
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    have hmod : (a + j) % T + 1 + T * ((a + j) / T) = a + j + 1 := by
      have := Nat.mod_add_div (a + j) T
      omega
    rw [← digit_periodic_mul k e T he hdvd ((a + j) % T + 1) ((a + j) / T) (by omega), hmod]
  rw [hv, digits_sum]
  have hfl := Int.floor_le ((2 : ℝ) ^ (a + m) * y)
  have hfl2 := Int.lt_floor_add_one ((2 : ℝ) ^ (a + m) * y)
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hpow : (2 : ℝ) ^ (a + m) * y = 2 ^ m * (2 ^ a * y) := by ring
  constructor
  · have : (⌊(2 : ℝ) ^ (a + m) * y⌋ : ℝ) / 2 ^ m ≤ 2 ^ a * y := by
      rw [div_le_iff₀ h2m]; linarith
    linarith
  · have : 2 ^ a * y < ((⌊(2 : ℝ) ^ (a + m) * y⌋ : ℝ) + 1) / 2 ^ m := by
      rw [lt_div_iff₀ h2m]; linarith
    have e1 : ((⌊(2 : ℝ) ^ (a + m) * y⌋ : ℝ) + 1) / 2 ^ m =
        (⌊(2 : ℝ) ^ (a + m) * y⌋ : ℝ) / 2 ^ m + 1 / 2 ^ m := by ring
    linarith

/-- Regrouping the blocks by their value: `Σ_u ν_m(u) g(u) = T⁻¹ Σ_{a<T} g(u_a)`. -/
theorem sum_nu (y : ℝ) (T m : ℕ) (g : (Fin m → Bool) → ℂ) :
    ∑ u, (nu y T m u : ℂ) * g u = (T : ℂ)⁻¹ * ∑ a ∈ range T, g (block y T m a) := by
  rw [← Finset.sum_fiberwise' (range T) (block y T m) g, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_const, nsmul_eq_mul, nu]
  push_cast
  ring

/-- **Theorem 10.22 (displayed inequality).** For `e ∣ 2^T − 1`, `k ∈ ℤ` and every `m`:
`|S/T − Σ_{u ∈ {0,1}^m} ν_m(u) e(0.u)| ≤ 2π·2^{-m}`. -/
theorem blocks_inequality (k : ℤ) (e T : ℕ) (he : 0 < e) (hT : 0 < T)
    (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (m : ℕ) :
    ‖S k e T / T - ∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u)‖ ≤ 2 * π / 2 ^ m := by
  set y : ℝ := (k : ℝ) / e
  have hT' : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  rw [sum_nu, S, div_eq_inv_mul, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
    Complex.norm_natCast]
  have hterm : ∀ a ∈ range T, ‖ee ((2 : ℝ) ^ a * y) - ee (val (block y T m a))‖ ≤ 2 * π / 2 ^ m := by
    intro a _
    have hfrac : ee ((2 : ℝ) ^ a * y) =
        ee ((2 : ℝ) ^ a * y - ⌊(2 : ℝ) ^ a * y⌋) := by
      rw [← ee_add_int ((2 : ℝ) ^ a * y - ⌊(2 : ℝ) ^ a * y⌋) ⌊(2 : ℝ) ^ a * y⌋]
      congr 1
      ring
    rw [hfrac]
    obtain ⟨h0, h1⟩ := val_block_approx k e T he hT hdvd m a
    calc ‖ee ((2 : ℝ) ^ a * y - ⌊(2 : ℝ) ^ a * y⌋) - ee (val (block y T m a))‖
        ≤ 2 * π * |((2 : ℝ) ^ a * y - ⌊(2 : ℝ) ^ a * y⌋) - val (block y T m a)| := norm_ee_sub _ _
      _ ≤ 2 * π * (1 / 2 ^ m) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [abs_of_nonneg h0]; exact h1.le
      _ = 2 * π / 2 ^ m := by ring
  calc (T : ℝ)⁻¹ * ‖∑ a ∈ range T, (ee ((2 : ℝ) ^ a * y) - ee (val (block y T m a)))‖
      ≤ (T : ℝ)⁻¹ * ∑ a ∈ range T, ‖ee ((2 : ℝ) ^ a * y) - ee (val (block y T m a))‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (T : ℝ)⁻¹ * ∑ a ∈ range T, 2 * π / 2 ^ m :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
    _ = 2 * π / 2 ^ m := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp

theorem ee_add (x y : ℝ) : ee (x + y) = ee x * ee y := by
  unfold ee
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_ee (x : ℝ) : ‖ee x‖ = 1 := by
  unfold ee
  have : (2 * π * I * (x : ℂ)) = ((2 * π * x : ℝ) : ℂ) * I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem ee_sum {m : ℕ} (g : Fin m → ℝ) : ee (∑ j, g j) = ∏ j, ee (g j) := by
  induction m with
  | zero => simp [ee]
  | succ m ih =>
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, ee_add, ih]

/-- `Σ_{u ∈ {0,1}^m} e(0.u) = 0` for `m ≥ 1` (so the uniform law has zero coefficient). -/
theorem sum_ee_val (m : ℕ) (hm : 1 ≤ m) : ∑ u : Fin m → Bool, ee (val u) = 0 := by
  have h1 : ∀ u : Fin m → Bool, ee (val u) =
      ∏ j, ee ((if u j then (1 : ℝ) else 0) / 2 ^ ((j : ℕ) + 1)) := fun u => by
    unfold val; rw [ee_sum]
  simp_rw [h1]
  have hp := Finset.prod_univ_sum (fun _ : Fin m => (univ : Finset Bool))
    (fun (j : Fin m) (b : Bool) => ee ((if b then (1 : ℝ) else 0) / 2 ^ ((j : ℕ) + 1)))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  apply Finset.prod_eq_zero (Finset.mem_univ (0 : Fin (m' + 1)))
  have hhalf : ee (1 / 2) = -1 := by
    unfold ee
    have : (2 * π * I * ((1 / 2 : ℝ) : ℂ)) = π * I := by push_cast; ring
    rw [this, Complex.exp_pi_mul_I]
  rw [Fintype.sum_bool]
  simp only [ite_true, ite_false, Bool.false_eq_true, zero_div]
  have h0 : ee 0 = 1 := by simp [ee]
  have hh : ((1 : ℝ) / 2 ^ (((0 : Fin (m' + 1)) : ℕ) + 1)) = 1 / 2 := by norm_num
  rw [hh, hhalf, h0]
  norm_num

/-- `|Σ_u ν(u) e(0.u)| ≤ ‖ν − U_m‖₁` for `m ≥ 1`. -/
theorem norm_sum_nu_le (y : ℝ) (T m : ℕ) (hm : 1 ≤ m) :
    ‖∑ u, (nu y T m u : ℂ) * ee (val u)‖ ≤ ∑ u, |nu y T m u - 1 / 2 ^ m| := by
  have hz : ∑ u : Fin m → Bool, ((1 / 2 ^ m : ℝ) : ℂ) * ee (val u) = 0 := by
    rw [← Finset.mul_sum, sum_ee_val m hm, mul_zero]
  have : ∑ u, (nu y T m u : ℂ) * ee (val u) =
      ∑ u, (((nu y T m u - 1 / 2 ^ m : ℝ)) : ℂ) * ee (val u) := by
    rw [← sub_zero (∑ u, (nu y T m u : ℂ) * ee (val u)), ← hz, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro u _
    push_cast
    ring
  rw [this]
  calc ‖∑ u, (((nu y T m u - 1 / 2 ^ m : ℝ)) : ℂ) * ee (val u)‖
      ≤ ∑ u, ‖(((nu y T m u - 1 / 2 ^ m : ℝ)) : ℂ) * ee (val u)‖ := norm_sum_le _ _
    _ = ∑ u, |nu y T m u - 1 / 2 ^ m| := by
        apply Finset.sum_congr rfl
        intro u _
        rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- **Theorem 10.22, consequence.** If `|S| ≥ T^{1−η}` with `η ≥ 0` and `m ≥ η log₂ T + 4`, then
the `m`-block statistics are `T^{-η}/2`-far from uniform: `‖ν_m − U_m‖₁ ≥ T^{-η}/2`. -/
theorem forces_far_from_uniform (k : ℤ) (e T : ℕ) (he : 0 < e) (hT : 0 < T)
    (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (m : ℕ) (η : ℝ) (hη : 0 ≤ η)
    (hm : η * Real.logb 2 T + 4 ≤ m) (hS : (T : ℝ) ^ (1 - η) ≤ ‖S k e T‖) :
    (T : ℝ) ^ (-η) / 2 ≤ ∑ u, |nu ((k : ℝ) / e) T m u - 1 / 2 ^ m| := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hT1 : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hlog : 0 ≤ Real.logb 2 T := Real.logb_nonneg (by norm_num) hT1
  have hm1 : 1 ≤ m := by
    have : (4 : ℝ) ≤ m := by nlinarith
    exact_mod_cast (show (1 : ℝ) ≤ m by linarith)
  have hineq := blocks_inequality k e T he hT hdvd m
  have hL := norm_sum_nu_le ((k : ℝ) / e) T m hm1
  -- ‖S‖/T ≤ 2π/2^m + ‖ν − U‖₁
  have htri : ‖S k e T‖ / T ≤ 2 * π / 2 ^ m + ∑ u, |nu ((k : ℝ) / e) T m u - 1 / 2 ^ m| := by
    have h1 : ‖S k e T / T‖ ≤ ‖S k e T / T - ∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u)‖ +
        ‖∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u)‖ := norm_le_norm_sub_add _ _
    rw [norm_div, Complex.norm_natCast] at h1
    linarith
  -- ‖S‖/T ≥ T^{-η}
  have hST : (T : ℝ) ^ (-η) ≤ ‖S k e T‖ / T := by
    rw [le_div_iff₀ hTr]
    have : (T : ℝ) ^ (-η) * T = (T : ℝ) ^ (1 - η) := by
      rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hTr, Real.rpow_one]
    linarith
  -- 2π/2^m ≤ T^{-η}/2
  have h2m : (16 : ℝ) * (T : ℝ) ^ η ≤ 2 ^ m := by
    have h16 : (2 : ℝ) ^ (η * Real.logb 2 T + 4) = 16 * (T : ℝ) ^ η := by
      rw [show η * Real.logb 2 T + 4 = Real.logb 2 T * η + 4 by ring,
        Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num)
        (by norm_num) hTr]
      norm_num
      ring
    rw [← h16, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hm
  have hTη : (0 : ℝ) < (T : ℝ) ^ η := Real.rpow_pos_of_pos hTr η
  have hpi : 2 * π / 2 ^ m ≤ (T : ℝ) ^ (-η) / 2 := by
    rw [Real.rpow_neg hTr.le, div_le_div_iff₀ (by positivity) (by norm_num)]
    have := Real.pi_le_four
    rw [inv_mul_eq_div, le_div_iff₀ hTη]
    nlinarith
  linarith

/-- **Theorem 10.22, converse.** If `|Σ_u ν_m(u) e(0.u)| ≥ 2T^{-η}` and `2π·2^{-m} ≤ T^{-η}`,
then `|S| ≥ T^{1−η}`. -/
theorem converse (k : ℤ) (e T : ℕ) (he : 0 < e) (hT : 0 < T)
    (hdvd : (e : ℤ) ∣ 2 ^ T - 1) (m : ℕ) (η : ℝ)
    (hnu : 2 * (T : ℝ) ^ (-η) ≤ ‖∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u)‖)
    (hm : 2 * π / 2 ^ m ≤ (T : ℝ) ^ (-η)) :
    (T : ℝ) ^ (1 - η) ≤ ‖S k e T‖ := by
  have hTr : (0 : ℝ) < T := by exact_mod_cast hT
  have hineq := blocks_inequality k e T he hT hdvd m
  have h1 : ‖∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u)‖ ≤
      ‖∑ u, (nu ((k : ℝ) / e) T m u : ℂ) * ee (val u) - S k e T / T‖ + ‖S k e T / T‖ :=
    norm_le_norm_sub_add _ _
  rw [norm_sub_rev, norm_div, Complex.norm_natCast] at h1
  have h2 : (T : ℝ) ^ (-η) ≤ ‖S k e T‖ / T := by linarith
  rw [le_div_iff₀ hTr] at h2
  have : (T : ℝ) ^ (-η) * T = (T : ℝ) ^ (1 - η) := by
    rw [show (1 : ℝ) - η = -η + 1 by ring, Real.rpow_add hTr, Real.rpow_one]
  linarith

end Erdos10.E2.Blocks
