import E7.ShortAP

/-!
# E7 / Proposition 10.40 (ii), second half: an empty odd class

"For every large dyadic `q` and every window `(z−H, z]` with `z − H > ½ log q` there is an empty
odd class whenever `H ≤ c q log q log₂ q log₄ q / log₃ q`" (`log_k` the iterated natural
logarithm), "using Ford–Green–Konyagin–Maynard–Tao [(1.2)]".

The FGKMT covering is the named input `FGKMT`: for large `y` one class per prime `ℓ ≤ y`
covers `[0, U)` with `U ≥ c₀ y log y log₃ y / log₂ y`. The construction (passing to odd primes,
the Chinese remainder theorem, the parity fix) is kernel (`empty_class_core`); `empty_class` is the
asymptotic statement.
-/

open Finset Real Filter

namespace E7.ShortAPEmpty

/-- **named input** (Ford–Green–Konyagin–Maynard–Tao 2018, (1.2)): for large `y`, residue classes
`r_ℓ mod ℓ` for the primes `ℓ ≤ y` cover `[0, U)`, `U = c₀ y log y log₃ y / log₂ y`. -/
def FGKMT : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ y₀ : ℕ, ∀ y : ℕ, y₀ ≤ y → ∃ r : ℕ → ℕ, ∀ v : ℕ,
    (v : ℝ) < c₀ * y * Real.log y * Real.log (Real.log (Real.log y)) / Real.log (Real.log y) →
      ∃ ℓ, ℓ.Prime ∧ ℓ ≤ y ∧ v % ℓ = r ℓ % ℓ

/-- the combinatorial core: a covering of `[0, 2U)` by classes modulo primes `≤ y`, with
`2·4^y ≤ 2^m`, `H + 2^m ≤ 2^m U` and `y < z − H`, yields an odd class modulo `2^m` with no prime
in `(z − H, z]`. -/
theorem empty_class_core (m y U z H : ℕ) (r : ℕ → ℕ)
    (hcov : ∀ w, w < 2 * U → ∃ ℓ, ℓ.Prime ∧ ℓ ≤ y ∧ w % ℓ = r ℓ % ℓ)
    (hM : 2 * 4 ^ y ≤ 2 ^ m) (hHU : H + 2 ^ m ≤ 2 ^ m * U) (hHz : H ≤ z) (hzy : y < z - H) :
    ∃ a, a < 2 ^ m ∧ Odd a ∧ ∀ p, p.Prime → p % 2 ^ m = a → ¬ (z - H < p ∧ p ≤ z) := by
  set q := 2 ^ m
  have hq0 : 0 < q := by positivity
  set s := (r 2 + 1) % 2
  set Z := z / q
  set P := (range (y + 1)).filter (fun ℓ => ℓ.Prime ∧ ℓ ≠ 2)
  set t : ℕ → ℕ := fun ℓ => ((q : ZMod ℓ) * (((r ℓ : ZMod ℓ) - s) * ((2 : ℕ) : ZMod ℓ)⁻¹ - Z)).val
  have hPprime : ∀ ℓ ∈ P, ℓ.Prime ∧ ℓ ≠ 2 := fun ℓ hℓ => (mem_filter.mp hℓ).2
  have hs0 : ∀ ℓ ∈ P, (fun ℓ => ℓ) ℓ ≠ 0 := fun ℓ hℓ => (hPprime ℓ hℓ).1.ne_zero
  have hcop : Set.Pairwise (P : Set ℕ) (Function.onFun Nat.Coprime (fun ℓ => ℓ)) := by
    intro a ha b hb hab
    exact (Nat.coprime_primes (hPprime a ha).1 (hPprime b hb).1).mpr hab
  set k := Nat.chineseRemainderOfFinset t (fun ℓ => ℓ) P hs0 hcop
  have hk : ∀ ℓ ∈ P, (k : ℕ) ≡ t ℓ [MOD ℓ] := k.2
  set M := ∏ ℓ ∈ P, ℓ
  have hkM : (k : ℕ) < M := Nat.chineseRemainderOfFinset_lt_prod t (fun ℓ => ℓ) hs0 hcop
  have hModd : Odd M := by
    apply Finset.prod_induction (fun ℓ => ℓ) Odd (fun a b ha hb => ha.mul hb) odd_one
    intro ℓ hℓ
    exact ((hPprime ℓ hℓ).1.eq_two_or_odd').resolve_left (hPprime ℓ hℓ).2
  have hMle : M ≤ 4 ^ y := by
    refine le_trans ?_ (primorial_le_four_pow y)
    unfold primorial
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro ℓ hℓ; simp only [P, mem_filter] at hℓ; simp only [mem_filter]; exact ⟨hℓ.1, hℓ.2.1⟩
    · intro ℓ hℓ _; simp only [mem_filter] at hℓ; exact hℓ.2.one_lt.le
  set a := if Odd (k : ℕ) then (k : ℕ) else (k : ℕ) + M
  have ha_lt : a < q := by
    simp only [a]; split_ifs <;> omega
  have ha_odd : Odd a := by
    simp only [a]; split_ifs with h
    · exact h
    · exact (Nat.not_odd_iff_even.mp h).add_odd hModd
  have ha_mod : ∀ ℓ ∈ P, a ≡ t ℓ [MOD ℓ] := by
    intro ℓ hℓ
    simp only [a]; split_ifs
    · exact hk ℓ hℓ
    · have hMℓ : M ≡ 0 [MOD ℓ] := Nat.modEq_zero_iff_dvd.mpr (Finset.dvd_prod_of_mem _ hℓ)
      have := (hk ℓ hℓ).add hMℓ
      simpa using this
  refine ⟨a, ha_lt, ha_odd, ?_⟩
  rintro p hp hpa ⟨hp1, hp2⟩
  set kk := p / q
  have hpdec : p = q * kk + a := by rw [← hpa]; exact (Nat.div_add_mod p q).symm
  have hkkZ : kk ≤ Z := by
    apply (Nat.le_div_iff_mul_le hq0).mpr
    have : q * kk ≤ p := by omega
    calc kk * q = q * kk := by ring
      _ ≤ z := by omega
  set v := Z - kk
  have hqZ : q * Z ≤ z := Nat.mul_div_le z q
  have hv : v < U := by
    have h1 : q * v + q * kk = q * Z := by rw [← mul_add, Nat.sub_add_cancel hkkZ]
    have h2 : q * v < q * U := by omega
    exact Nat.lt_of_mul_lt_mul_left h2
  set w := 2 * v + s
  have hs1 : s < 2 := Nat.mod_lt _ (by norm_num)
  obtain ⟨ℓ, hℓ, hℓy, hwℓ⟩ := hcov w (by omega)
  have hℓ2 : ℓ ≠ 2 := by
    rintro rfl
    have h1 : w % 2 = s := by simp only [w]; omega
    rw [h1] at hwℓ
    simp only [s] at hwℓ; omega
  have hℓP : ℓ ∈ P := by simp only [P, mem_filter, mem_range]; exact ⟨by omega, hℓ, hℓ2⟩
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  -- in `ZMod ℓ`: `v = (r_ℓ − s)/2`
  have h2inv : ((2 : ℕ) : ZMod ℓ) * ((2 : ℕ) : ZMod ℓ)⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 ((Nat.coprime_primes Nat.prime_two hℓ).mpr (Ne.symm hℓ2))
  have hwZ : ((w : ℕ) : ZMod ℓ) = (r ℓ : ZMod ℓ) := by
    rw [ZMod.natCast_eq_natCast_iff']; exact hwℓ
  have h2' : (2 : ZMod ℓ) * (2 : ZMod ℓ)⁻¹ = 1 := by
    have := h2inv; push_cast at this; exact this
  have hvZ : ((v : ℕ) : ZMod ℓ) = ((r ℓ : ZMod ℓ) - s) * ((2 : ℕ) : ZMod ℓ)⁻¹ := by
    rw [← hwZ]; simp only [w]; push_cast
    rw [add_sub_cancel_right, mul_comm (2 : ZMod ℓ), mul_assoc, h2', mul_one]
  -- `ℓ ∣ p`
  have hpZ : ((p : ℕ) : ZMod ℓ) = 0 := by
    have hat : ((a : ℕ) : ZMod ℓ) = ((t ℓ : ℕ) : ZMod ℓ) := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (ha_mod ℓ hℓP)
    have htv : ((t ℓ : ℕ) : ZMod ℓ) = (q : ZMod ℓ) * (((r ℓ : ZMod ℓ) - s) * ((2 : ℕ) : ZMod ℓ)⁻¹ - Z) := by
      simp only [t]; rw [ZMod.natCast_zmod_val]
    have hkv : ((kk : ℕ) : ZMod ℓ) + ((v : ℕ) : ZMod ℓ) = (Z : ZMod ℓ) := by
      rw [← Nat.cast_add, Nat.add_sub_cancel' hkkZ]
    rw [hpdec]; push_cast
    rw [hat, htv, ← hvZ]
    have : (Z : ZMod ℓ) = (kk : ZMod ℓ) + (v : ZMod ℓ) := hkv.symm
    rw [this]; ring
  have hdvd : ℓ ∣ p := (ZMod.natCast_eq_zero_iff p ℓ).mp hpZ
  have hpℓ : p = ℓ := ((Nat.prime_dvd_prime_iff_eq hℓ hp).mp hdvd).symm
  omega

/-- **Proposition 10.40 (ii), second half** (modulo `FGKMT`). There are `c > 0` and `m₀` such that
for `q = 2^m`, `m ≥ m₀`, and every window `(z − H, z]` with `z − H > ½ log q` and
`H ≤ c q log q log₂ q log₄ q / log₃ q`, some odd class modulo `q` contains no prime of the window. -/
theorem empty_class (h : FGKMT) : ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ z H : ℕ, H ≤ z →
    Real.log ((2:ℝ) ^ m) / 2 < (z : ℝ) - H →
    (H : ℝ) ≤ c * (2:ℝ) ^ m * Real.log ((2:ℝ) ^ m) * Real.log (Real.log ((2:ℝ) ^ m)) *
        Real.log (Real.log (Real.log (Real.log ((2:ℝ) ^ m)))) / Real.log (Real.log (Real.log ((2:ℝ) ^ m))) →
    ∃ a, a < 2 ^ m ∧ Odd a ∧ ∀ p, p.Prime → p % 2 ^ m = a → ¬ (z - H < p ∧ p ≤ z) := by
  obtain ⟨c₀, hc₀, y₀, hcov⟩ := h
  set c := c₀ / 64
  have hc : 0 < c := by positivity
  refine ⟨c, hc, ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set ℓ1 : ℕ → ℝ := fun m => Real.log ((2:ℝ) ^ m)
  have hℓ1 : ∀ m : ℕ, ℓ1 m = m * Real.log 2 := fun m => by simp [ℓ1, Real.log_pow]
  have t1 : Tendsto ℓ1 atTop atTop := by
    have : ℓ1 = fun m : ℕ => (m : ℝ) * Real.log 2 := funext hℓ1
    rw [this]; exact tendsto_natCast_atTop_atTop.atTop_mul_const hlog2
  have t2 := Real.tendsto_log_atTop.comp t1
  have t3 := Real.tendsto_log_atTop.comp t2
  have t4 := Real.tendsto_log_atTop.comp t3
  have hev : ∀ᶠ m : ℕ in atTop, 4 + 2 * (y₀ : ℝ) + 2 ≤ ℓ1 m ∧ 2 * Real.log 4 ≤ Real.log (ℓ1 m) ∧
      2 * Real.log 2 ≤ Real.log (Real.log (ℓ1 m)) ∧
      2 * Real.log 2 + 1 ≤ Real.log (Real.log (Real.log (ℓ1 m))) ∧ 2 ≤ c * ℓ1 m ∧ 4 ≤ m := by
    filter_upwards [t1.eventually_ge_atTop (4 + 2 * (y₀ : ℝ) + 2), t2.eventually_ge_atTop (2 * Real.log 4),
      t3.eventually_ge_atTop (2 * Real.log 2), t4.eventually_ge_atTop (2 * Real.log 2 + 1),
      t1.eventually_ge_atTop (2 / c), eventually_ge_atTop 4] with m h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h4, ?_, h6⟩
    rw [div_le_iff₀ hc] at h5; linarith
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hev
  refine ⟨m₀, fun m hm z H hHz hzH hH => ?_⟩
  obtain ⟨E1, E2, E3, E4, E5, E6⟩ := hm₀ m hm
  set Lq := ℓ1 m
  set L2 := Real.log Lq
  set L3 := Real.log L2
  set L4 := Real.log L3
  have hLq0 : 0 < Lq := by linarith [show (0:ℝ) ≤ y₀ from Nat.cast_nonneg _]
  have hL2pos : 0 < L2 := by have := Real.log_pos (show (1:ℝ) < 4 by norm_num); linarith
  have hL3pos : 0 < L3 := by linarith
  have hL4pos : 1 ≤ L4 := by linarith
  -- y
  set y := ⌊Lq / 2⌋₊
  have hy_le : (y : ℝ) ≤ Lq / 2 := Nat.floor_le (by positivity)
  have hy_ge : Lq / 2 - 1 < y := by have := Nat.lt_floor_add_one (Lq / 2); linarith
  have hy4 : Lq / 4 ≤ y := by linarith
  have hyy₀ : y₀ ≤ y := by
    have : (y₀ : ℝ) < y := by linarith
    exact_mod_cast this.le
  have hy0 : (0:ℝ) < y := by linarith
  -- logs of y
  have hly1 : L2 / 2 ≤ Real.log y := by
    have h1 : Real.log (Lq / 4) ≤ Real.log y := Real.log_le_log (by positivity) hy4
    rw [Real.log_div hLq0.ne' (by norm_num)] at h1
    linarith
  have hly2 : Real.log y ≤ L2 := Real.log_le_log hy0 (by linarith)
  have hly0 : 0 < Real.log y := by linarith
  have hlly1 : L3 / 2 ≤ Real.log (Real.log y) := by
    have h1 : Real.log (L2 / 2) ≤ Real.log (Real.log y) := Real.log_le_log (by positivity) hly1
    rw [Real.log_div hL2pos.ne' (by norm_num)] at h1
    linarith
  have hlly2 : Real.log (Real.log y) ≤ L3 := Real.log_le_log hly0 hly2
  have hlly0 : 0 < Real.log (Real.log y) := by linarith
  have hllly : L4 / 2 ≤ Real.log (Real.log (Real.log y)) := by
    have h1 : Real.log (L3 / 2) ≤ Real.log (Real.log (Real.log y)) := Real.log_le_log (by positivity) hlly1
    rw [Real.log_div hL3pos.ne' (by norm_num)] at h1
    linarith
  -- X and U
  set X := c₀ * y * Real.log y * Real.log (Real.log (Real.log y)) / Real.log (Real.log y)
  have hX : c₀ * Lq * L2 * L4 / (16 * L3) ≤ X := by
    simp only [X]
    rw [div_le_div_iff₀ (by positivity) hlly0]
    have h1 : c₀ * Lq * L2 * L4 * Real.log (Real.log y) ≤ c₀ * Lq * L2 * L4 * L3 :=
      mul_le_mul_of_nonneg_left hlly2 (by positivity)
    have h2 : c₀ * (Lq / 4) * (L2 / 2) * (L4 / 2) ≤ c₀ * y * Real.log y * Real.log (Real.log (Real.log y)) := by
      apply mul_le_mul _ hllly (by positivity) (by positivity)
      apply mul_le_mul _ hly1 (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hy4 hc₀.le
    have h3 := mul_le_mul_of_nonneg_right h2 (show (0:ℝ) ≤ 16 * L3 by positivity)
    have e : c₀ * (Lq / 4) * (L2 / 2) * (L4 / 2) * (16 * L3) = c₀ * Lq * L2 * L4 * L3 := by ring
    rw [e] at h3
    linarith
  have hX0 : 0 ≤ X := le_trans (by positivity) hX
  set U := ⌊X / 2⌋₊
  have hU2 : (2 * U : ℝ) ≤ X := by have := Nat.floor_le (show 0 ≤ X / 2 by positivity); linarith
  have hU1 : X / 2 - 1 < U := by have := Nat.lt_floor_add_one (X / 2); linarith
  obtain ⟨r, hr⟩ := hcov y hyy₀
  have hcov' : ∀ w, w < 2 * U → ∃ ℓ, ℓ.Prime ∧ ℓ ≤ y ∧ w % ℓ = r ℓ % ℓ := by
    intro w hw
    apply hr w
    have : (w : ℝ) + 1 ≤ 2 * U := by exact_mod_cast hw
    linarith
  -- 2·4^y ≤ 2^m
  have hM : 2 * 4 ^ y ≤ 2 ^ m := by
    have h1 : 2 * y + 1 ≤ m := by
      have hl2 : Real.log 2 < 0.7 := by have := Real.log_two_lt_d9; linarith
      have : (2 * y + 1 : ℝ) ≤ m := by
        have e := hℓ1 m
        have hm4 : (4:ℝ) ≤ m := by exact_mod_cast E6
        have : Lq ≤ 0.7 * m := by rw [show Lq = ℓ1 m from rfl, e]; nlinarith
        linarith
      exact_mod_cast this
    calc 2 * 4 ^ y = 2 ^ (2 * y + 1) := by rw [pow_succ, pow_mul]; norm_num; ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h1
  -- H + 2^m ≤ 2^m U
  have hHU : H + 2 ^ m ≤ 2 ^ m * U := by
    set Q := Lq * L2 * L4 / L3
    have hQ : Lq ≤ Q := by
      simp only [Q]
      rw [le_div_iff₀ hL3pos]
      have hL32 : L3 ≤ L2 := by
        have := Real.log_le_sub_one_of_pos hL2pos; simp only [L3]; linarith
      have h1 : Lq * L3 ≤ Lq * L2 := mul_le_mul_of_nonneg_left hL32 hLq0.le
      have h2 : Lq * L2 ≤ Lq * L2 * L4 := le_mul_of_one_le_right (by positivity) hL4pos
      linarith
    have hcQ : 2 ≤ c * Q := le_trans E5 (mul_le_mul_of_nonneg_left hQ hc.le)
    have hUQ : 2 * c * Q - 1 ≤ U := by
      have : c₀ * Lq * L2 * L4 / (16 * L3) = 4 * c * Q := by simp only [c, Q]; field_simp; ring
      linarith
    have hH' : (H : ℝ) ≤ c * Q * (2:ℝ) ^ m := by
      refine hH.trans (le_of_eq ?_); simp only [Q, Lq, ℓ1]; ring
    have h2m : (0:ℝ) < (2:ℝ) ^ m := by positivity
    have : (H : ℝ) + (2:ℝ) ^ m ≤ (2:ℝ) ^ m * U := by
      have h1 : (2:ℝ) ^ m * (2 * c * Q - 1) ≤ (2:ℝ) ^ m * U := mul_le_mul_of_nonneg_left hUQ h2m.le
      nlinarith
    exact_mod_cast this
  -- y < z − H
  have hzy : y < z - H := by
    have h1 : (y : ℝ) < (z : ℝ) - H := lt_of_le_of_lt hy_le (by simp only [Lq, ℓ1]; linarith)
    have h2 : ((z - H : ℕ) : ℝ) = (z : ℝ) - H := by rw [Nat.cast_sub hHz]
    rw [← h2] at h1; exact_mod_cast h1
  exact empty_class_core m y U z H r hcov' hM hHU hHz hzy

end E7.ShortAPEmpty
