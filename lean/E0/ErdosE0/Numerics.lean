import ErdosE0.Step1

/-!
# Theorem 9.4: numerical estimates

* `group_by_order`: sums over primes grouped by `d(p)` (Lemma 9.2 and `≤ d` primes of order `d`).
* `tail_D`: the Step 1 cutoff `D` (tail of the atom bounds over primes of `Q`-smooth order).
-/

namespace Erdos10.E0

open Finset

theorem group_by_order (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ 2 ≤ ordTwo p) (a b : ℕ → ℝ)
    (ha : ∀ d, 0 ≤ a d) (hb : ∀ d, 0 ≤ b d) :
    ∑ p ∈ T, (a (ordTwo p) / p + b (ordTwo p)) ≤
      ∑ d ∈ T.image ordTwo, (a d * ((1 + Real.log d) / d) + b d * d) := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := ordTwo) (t := T.image ordTwo)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hd
  set d := ordTwo p0
  have hd2 : 2 ≤ d := (hT p0 hp0).2
  have hc : ∑ p ∈ T.filter (fun p => ordTwo p = d), (a (ordTwo p) / p + b (ordTwo p)) =
      ∑ p ∈ T.filter (fun p => ordTwo p = d), (a d * (1 / p) + b d) :=
    Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]; ring)
  rw [hc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
  have h1 := sum_inv_le_of_ordTwo_eq d hd2 (T.filter (fun p => ordTwo p = d))
    (fun p hp => ⟨(hT p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩)
  have h2 := card_ordTwo_le d (by omega) (T.filter (fun p => ordTwo p = d))
    (fun p hp => ⟨(hT p (Finset.mem_filter.1 hp).1).1, (Finset.mem_filter.1 hp).2⟩)
  have h2' : ((T.filter (fun p => ordTwo p = d)).card : ℝ) ≤ d := by exact_mod_cast h2
  exact add_le_add (mul_le_mul_of_nonneg_left h1 (ha d))
    (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left h2' (hb d))

theorem one_add_log_le {d : ℝ} (hd : 1 ≤ d) : (1 + Real.log d) / d ≤ 5 * d ^ (-(3 / 4 : ℝ)) := by
  have hd0 : 0 < d := by linarith
  have h1 := log_le_rpow_div hd0 (show (0 : ℝ) < 1 / 4 by norm_num)
  have h2 : 1 ≤ d ^ (1 / 4 : ℝ) := Real.one_le_rpow hd (by norm_num)
  have h3 : 1 + Real.log d ≤ 5 * d ^ (1 / 4 : ℝ) := by
    have : d ^ (1 / 4 : ℝ) / (1 / 4) = 4 * d ^ (1 / 4 : ℝ) := by ring
    linarith
  rw [div_le_iff₀ hd0]
  calc 1 + Real.log d ≤ 5 * d ^ (1 / 4 : ℝ) := h3
    _ = 5 * d ^ (-(3 / 4 : ℝ)) * d := by
        rw [mul_assoc, ← Real.rpow_add_one hd0.ne']; norm_num

/-- The Step 1 cutoff. -/
theorem tail_D (Q : ℕ) {C4 : ℝ} (hC4 : 0 ≤ C4) {ε : ℝ} (hε : 0 < ε) : ∃ D : ℕ,
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ 2 ≤ ordTwo p ∧ Avoid.Smooth Q (ordTwo p) ∧ D < ordTwo p) →
      ∑ p ∈ T, (1 / (p : ℝ) + C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) ≤ ε := by
  set L := Nat.primesLE Q
  set E := ∏ ℓ ∈ L, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹
  have hE0 : 0 ≤ E := Finset.prod_nonneg fun ℓ hℓ => inv_nonneg.2 (by
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (Nat.prime_of_mem_primesLE hℓ).one_lt.le
    have : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
    linarith)
  set M := (5 + C4) * E / ε
  refine ⟨⌈M ^ 4⌉₊ + 1, ?_⟩
  intro T hT
  set D0 : ℕ := ⌈M ^ 4⌉₊ + 1
  have hD0 : (1 : ℝ) ≤ D0 := by simp only [D0]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈M ^ 4⌉₊]
  have hg := group_by_order T (fun p hp => ⟨(hT p hp).1, (hT p hp).2.1⟩) (fun _ => 1)
    (fun d => C4 * (d : ℝ) ^ (-(4 : ℝ))) (fun _ => zero_le_one) (fun d => by positivity)
  simp only [one_mul, one_div] at hg ⊢
  refine hg.trans ?_
  set DT := T.image ordTwo
  have hterm : ∀ d ∈ DT, ((1 + Real.log d) / d + C4 * (d : ℝ) ^ (-(4 : ℝ)) * d) ≤
      ((5 + C4) * (D0 : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨_, hd2, _, hDd⟩ := hT p hp
    have hd1 : (1 : ℝ) ≤ ordTwo p := by exact_mod_cast (show 1 ≤ ordTwo p by omega)
    have hd0 : (0 : ℝ) < ordTwo p := by linarith
    have hDle : (D0 : ℝ) ≤ ordTwo p := by exact_mod_cast hDd.le
    have e1 := one_add_log_le hd1
    have e2 : C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ)) * (ordTwo p) ≤ C4 * (ordTwo p : ℝ) ^ (-(3 / 4 : ℝ)) := by
      rw [mul_assoc, ← Real.rpow_add_one hd0.ne']
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)) hC4
    have e3 : (ordTwo p : ℝ) ^ (-(3 / 4 : ℝ)) ≤ (D0 : ℝ) ^ (-(1 / 4 : ℝ)) * (ordTwo p : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [show (-(3 / 4 : ℝ)) = -(1 / 4) + -(1 / 2) by norm_num, Real.rpow_add hd0]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos (by linarith) hDle (by norm_num))
        (by positivity)
    nlinarith [e1, e2, e3, Real.rpow_nonneg hd0.le (-(3 / 4 : ℝ))]
  have hsm : ∑ d ∈ DT, (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ E := by
    apply smooth_rpow_sum L (fun ℓ hℓ => Nat.prime_of_mem_primesLE hℓ) DT _ (by norm_num)
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨_, hd2, hsmooth, _⟩ := hT p hp
    refine ⟨by omega, fun ℓ hℓ => ?_⟩
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    exact Nat.mem_primesLE.2 ⟨hsmooth ℓ hℓp (Nat.dvd_of_mem_primeFactors hℓ), hℓp⟩
  calc ∑ d ∈ DT, ((1 + Real.log d) / d + C4 * (d : ℝ) ^ (-(4 : ℝ)) * d)
      ≤ ∑ d ∈ DT, ((5 + C4) * (D0 : ℝ) ^ (-(1 / 4 : ℝ))) * (d : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = ((5 + C4) * (D0 : ℝ) ^ (-(1 / 4 : ℝ))) * ∑ d ∈ DT, (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [Finset.mul_sum]
    _ ≤ ((5 + C4) * (D0 : ℝ) ^ (-(1 / 4 : ℝ))) * E := by
        apply mul_le_mul_of_nonneg_left hsm; positivity
    _ ≤ ε := by
        have hM : M ≤ (D0 : ℝ) ^ (1 / 4 : ℝ) := by
          rcases le_or_gt M 0 with h | h
          · exact h.trans (by positivity)
          · have : M ^ 4 ≤ D0 := by
              simp only [D0]; push_cast; linarith [Nat.le_ceil (M ^ 4)]
            calc M = (M ^ 4) ^ (1 / 4 : ℝ) := by
                    rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]; norm_num
              _ ≤ (D0 : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
        have hpos : 0 < (D0 : ℝ) ^ (1 / 4 : ℝ) := by positivity
        rw [Real.rpow_neg (by positivity), show (5 + C4) * ((D0 : ℝ) ^ (1 / 4 : ℝ))⁻¹ * E =
          ((5 + C4) * E) / (D0 : ℝ) ^ (1 / 4 : ℝ) by field_simp, div_le_iff₀ hpos]
        have : (5 + C4) * E = M * ε := by simp only [M]; field_simp
        rw [this]
        nlinarith

end Erdos10.E0

namespace Erdos10.E0

open Finset

theorem exp_neg_two_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) : Real.exp (-2 * u) ≤ 1 - u := by
  have h1 : 1 + 2 * u ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  have h2 : Real.exp (-2 * u) = (Real.exp (2 * u))⁻¹ := by rw [← Real.exp_neg]; ring_nf
  rw [h2]
  have h3 : (Real.exp (2 * u))⁻¹ ≤ (1 + 2 * u)⁻¹ := inv_anti₀ (by linarith) h1
  have h4 : (1 + 2 * u)⁻¹ ≤ 1 - u := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith

theorem prod_ge_exp (T : Finset ℕ) (hT : ∀ p ∈ T, 2 ≤ p) :
    Real.exp (-2 * ∑ p ∈ T, (1 : ℝ) / p) ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro p _; exact (Real.exp_pos _).le
  · intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hT p hp
    exact exp_neg_two_le (by positivity) (by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith)

theorem one_sub_inv_le_exp {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 3 / 4) : (1 - z)⁻¹ ≤ Real.exp (4 * z) := by
  have h1 : (1 - z)⁻¹ ≤ 1 + 4 * z := by
    rw [inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  linarith [Real.add_one_le_exp (4 * z)]

/-- The Euler product at exponent `1 − 2σ`, `σ = 1/(4 log Q)`. -/
theorem euler_rankin (Q : ℕ) (hQ : 3 ≤ Q) :
    ∏ ℓ ∈ Nat.primesLE Q, (1 - (ℓ : ℝ) ^ (2 * (1 / (4 * Real.log Q)) - 1))⁻¹ ≤
      Real.exp (8 * ∑ ℓ ∈ Nat.primesLE Q, (1 : ℝ) / ℓ) := by
  have hQ1 : (1 : ℝ) < Q := by exact_mod_cast (show 1 < Q by omega)
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ1
  set σ := 1 / (4 * Real.log Q)
  rw [Finset.mul_sum, Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro ℓ hℓ
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast (Nat.prime_of_mem_primesLE hℓ).one_lt
    have : (ℓ : ℝ) ^ (2 * σ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hℓ1 (by
      have : σ ≤ 1 / 4 := by
        simp only [σ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : 1 ≤ Real.log Q := by
          rw [Real.le_log_iff_exp_le (by linarith)]
          have := Real.exp_one_lt_d9
          have : (2.7182818286 : ℝ) < 3 := by norm_num
          have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
          linarith
        linarith
      linarith)
    exact inv_nonneg.2 (by linarith)
  · intro ℓ hℓ
    obtain ⟨hℓQ, hℓp⟩ := Nat.mem_primesLE.1 hℓ
    have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓp.two_le
    have hℓ0 : (0 : ℝ) < ℓ := by linarith
    have hlogle : Real.log ℓ ≤ Real.log Q := Real.log_le_log hℓ0 (by exact_mod_cast hℓQ)
    have hσ0 : 0 < σ := by positivity
    have hσ14 : σ ≤ 1 / 4 := by
      simp only [σ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ Real.log Q := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9
        have : (3 : ℝ) ≤ Q := by exact_mod_cast hQ
        linarith
      linarith
    set z := (ℓ : ℝ) ^ (2 * σ - 1)
    have hz0 : 0 ≤ z := by positivity
    -- z ≤ 2/ℓ
    have hz1 : z ≤ 2 / ℓ := by
      have e1 : z = (ℓ : ℝ) ^ (2 * σ) / ℓ := by
        simp only [z]; rw [Real.rpow_sub hℓ0, Real.rpow_one]
      have e2 : (ℓ : ℝ) ^ (2 * σ) ≤ 2 := by
        rw [Real.rpow_def_of_pos hℓ0]
        have : Real.log ℓ * (2 * σ) ≤ 1 / 2 := by
          simp only [σ]
          rw [show Real.log ℓ * (2 * (1 / (4 * Real.log Q))) = Real.log ℓ / (2 * Real.log Q) by
            field_simp; ring]
          rw [div_le_iff₀ (by positivity)]; linarith
        calc Real.exp (Real.log ℓ * (2 * σ)) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 this
          _ ≤ 2 := by
              have h := Real.exp_one_lt_d9
              have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
              nlinarith [Real.exp_pos (1 / 2)]
      rw [e1]; exact div_le_div_of_nonneg_right e2 hℓ0.le
    -- z ≤ 3/4
    have hz2 : z ≤ 3 / 4 := by
      have : z ≤ (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      have h2 : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num) hℓ2 (by norm_num)
      have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
        rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow]
        rw [inv_le_iff_one_le_mul₀ (by positivity)]
        have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
          rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      linarith
    calc (1 - z)⁻¹ ≤ Real.exp (4 * z) := one_sub_inv_le_exp hz0 hz2
      _ ≤ Real.exp (8 * (1 / ℓ)) := Real.exp_le_exp.2 (by
          have : 4 * z ≤ 4 * (2 / ℓ) := by linarith
          calc 4 * z ≤ 4 * (2 / ℓ) := this
            _ = 8 * (1 / ℓ) := by ring)

end Erdos10.E0

namespace Erdos10.E0

open Finset

open Classical in
/-- **(9.1)**: `∏_{p ∈ T} (1 − 1/p) ≥ c (log Q)^{-4}` for every finite set `T` of odd primes of
`Q`-smooth order (modulo Mertens). -/
theorem rho_bound (hMert : Erdos10.E1.MertensReciprocal) : ∃ c : ℝ, 0 < c ∧ ∀ Q : ℕ, 16 ≤ Q →
    ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ Avoid.Smooth Q (ordTwo p)) →
      c / (Real.log Q) ^ 4 ≤ ∏ p ∈ T, (1 - 1 / (p : ℝ)) := by
  obtain ⟨C, hC0, hM⟩ := mertens_upper hMert
  set CR : ℝ := 5 * Real.exp (8 * C) * 360 ^ 9
  refine ⟨Real.exp (-2 * (C + 1 + CR)), Real.exp_pos _, ?_⟩
  intro Q hQ T hT
  have hQ1 : (16 : ℝ) ≤ Q := by exact_mod_cast hQ
  set lQ := Real.log Q
  have hlQ1 : 1 ≤ lQ := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hlQ0 : 0 < lQ := by linarith
  set x := Real.exp (lQ ^ 2)
  set y := Real.exp (lQ ^ 2 / 10)
  have hx2 : 2 ≤ x := by
    have : 1 + lQ ^ 2 ≤ x := by linarith [Real.add_one_le_exp (lQ ^ 2)]
    nlinarith
  have hy1 : 1 ≤ y := Real.one_le_exp (by positivity)
  set T1 := T.filter (fun p : ℕ => (p : ℝ) ≤ x)
  set T23 := T.filter (fun p : ℕ => ¬ (p : ℝ) ≤ x)
  set T2 := T23.filter (fun p : ℕ => (ordTwo p : ℝ) ≤ y)
  set T3 := T23.filter (fun p : ℕ => ¬ (ordTwo p : ℝ) ≤ y)
  have hsplit : ∑ p ∈ T, (1 : ℝ) / p = ∑ p ∈ T1, (1 : ℝ) / p + (∑ p ∈ T2, (1 : ℝ) / p + ∑ p ∈ T3, (1 : ℝ) / p) := by
    rw [Finset.sum_filter_add_sum_filter_not T23, Finset.sum_filter_add_sum_filter_not T]
  have hTp : ∀ p ∈ T, p.Prime ∧ 2 ≤ ordTwo p := by
    intro p hp
    have hpP : p ∈ T := hp
    refine ⟨(hT p hp).1, ?_⟩
    exact Avoid.two_le_ordTwo (P := T) (fun q hq => ⟨(hT q hq).1, (hT q hq).2.1⟩) hpP
  -- (i) small primes: Mertens
  have h1 : ∑ p ∈ T1, (1 : ℝ) / p ≤ 2 * Real.log lQ + C := by
    have hsub : T1 ⊆ Nat.primesLE ⌊x⌋₊ := by
      intro p hp
      obtain ⟨hpT, hpx⟩ := Finset.mem_filter.1 hp
      exact Nat.mem_primesLE.2 ⟨Nat.le_floor hpx, (hT p hpT).1⟩
    calc ∑ p ∈ T1, (1 : ℝ) / p ≤ ∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.log (Real.log x) + C := hM x hx2
      _ = 2 * Real.log lQ + C := by
          rw [Real.log_exp, Real.log_pow]; push_cast; ring
  -- (ii) large primes of small order
  have h2 : ∑ p ∈ T2, (1 : ℝ) / p ≤ 1 := by
    have hcard : (T2.card : ℝ) ≤ y * y := by
      have hc := Finset.card_eq_sum_card_fiberwise (f := ordTwo) (s := T2) (t := T2.image ordTwo)
        (fun p hp => Finset.mem_image_of_mem _ hp)
      have hfib : ∀ d ∈ T2.image ordTwo, ((T2.filter (fun p => ordTwo p = d)).card : ℝ) ≤ y := by
        intro d hd
        obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hd
        have hle := card_ordTwo_le (ordTwo p0) (by have := (hTp p0 (Finset.mem_filter.1 (Finset.mem_filter.1 hp0).1).1).2; omega)
          (T2.filter (fun p => ordTwo p = ordTwo p0))
          (fun p hp => ⟨(hT p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1).1,
            (Finset.mem_filter.1 hp).2⟩)
        calc ((T2.filter (fun p => ordTwo p = ordTwo p0)).card : ℝ) ≤ ordTwo p0 := by exact_mod_cast hle
          _ ≤ y := (Finset.mem_filter.1 hp0).2
      have himg : ((T2.image ordTwo).card : ℝ) ≤ y := by
        have hsub : T2.image ordTwo ⊆ Finset.Icc 1 ⌊y⌋₊ := by
          intro d hd
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have h2d := (hTp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).2
          exact Finset.mem_Icc.2 ⟨by omega, Nat.le_floor (Finset.mem_filter.1 hp).2⟩
        have := Finset.card_le_card hsub
        rw [Nat.card_Icc, Nat.add_sub_cancel] at this
        calc ((T2.image ordTwo).card : ℝ) ≤ ⌊y⌋₊ := by exact_mod_cast this
          _ ≤ y := Nat.floor_le (by linarith)
      rw [hc, Nat.cast_sum]
      calc ∑ d ∈ T2.image ordTwo, ((T2.filter (fun p => ordTwo p = d)).card : ℝ)
          ≤ ∑ d ∈ T2.image ordTwo, y := Finset.sum_le_sum hfib
        _ = (T2.image ordTwo).card * y := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ y * y := by gcongr
    have hx0 : 0 < x := by linarith
    calc ∑ p ∈ T2, (1 : ℝ) / p ≤ ∑ p ∈ T2, (1 : ℝ) / x := by
          apply Finset.sum_le_sum
          intro p hp
          have hpx : x < p := lt_of_not_ge (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          exact one_div_le_one_div_of_le hx0 hpx.le
      _ = T2.card / x := by rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ y * y / x := by gcongr
      _ ≤ 1 := by
          rw [div_le_one hx0, ← Real.exp_add]
          apply Real.exp_le_exp.2
          nlinarith
  -- (iii) large primes of large order: Rankin
  have h3 : ∑ p ∈ T3, (1 : ℝ) / p ≤ CR := by
    set σ := 1 / (4 * lQ)
    have hσ0 : 0 < σ := by positivity
    have hT3 : ∀ p ∈ T3, p.Prime ∧ 2 ≤ ordTwo p := fun p hp =>
      hTp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
    have hg := group_by_order T3 hT3 (fun _ => 1) (fun _ => 0) (fun _ => zero_le_one) (fun _ => le_rfl)
    simp only [one_mul, zero_mul, add_zero, one_div] at hg
    set D3 := T3.image ordTwo
    have hD3 : ∀ d ∈ D3, y < d ∧ 2 ≤ d ∧ d.primeFactors ⊆ Nat.primesLE Q := by
      intro d hd
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
      refine ⟨lt_of_not_ge (Finset.mem_filter.1 hp).2, (hT3 p hp).2, fun ℓ hℓ => ?_⟩
      have hpT := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
      have hℓp := Nat.prime_of_mem_primeFactors hℓ
      exact Nat.mem_primesLE.2 ⟨(hT p hpT).2.2 ℓ hℓp (Nat.dvd_of_mem_primeFactors hℓ), hℓp⟩
    have hterm : ∀ d ∈ D3, (1 + Real.log d) / d ≤ (1 + 4 * lQ) * Real.exp (-(lQ / 40)) *
        (d : ℝ) ^ (-(1 - 2 * σ)) := by
      intro d hd
      obtain ⟨hyd, hd2, _⟩ := hD3 d hd
      have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
      have e1 : 1 + Real.log d ≤ (1 + 4 * lQ) * (d : ℝ) ^ σ := by
        have h1 := log_le_rpow_div hd0 hσ0
        have h2 : 1 ≤ (d : ℝ) ^ σ := Real.one_le_rpow hd1 hσ0.le
        have : (d : ℝ) ^ σ / σ = 4 * lQ * (d : ℝ) ^ σ := by simp only [σ]; field_simp
        nlinarith
      have e2 : (d : ℝ) ^ (-σ) ≤ Real.exp (-(lQ / 40)) := by
        rw [Real.rpow_def_of_pos hd0]
        apply Real.exp_le_exp.2
        have : lQ ^ 2 / 10 < Real.log d := by
          rw [Real.lt_log_iff_exp_lt hd0]; exact hyd
        simp only [σ]
        rw [show Real.log d * -(1 / (4 * lQ)) = -(Real.log d / (4 * lQ)) by ring, neg_le_neg_iff,
          le_div_iff₀ (by positivity)]
        nlinarith
      have e3 : (1 + Real.log d) / d = (1 + Real.log d) * (d : ℝ) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, div_eq_mul_inv]
      rw [e3]
      have e4 : (d : ℝ) ^ (-(1 : ℝ)) = (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - 2 * σ)) := by
        rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]; ring_nf
      rw [e4]
      have hpos1 : 0 ≤ (d : ℝ) ^ (-σ) := by positivity
      have hpos2 : 0 ≤ (d : ℝ) ^ (-(1 - 2 * σ)) := by positivity
      have e5 : (d : ℝ) ^ σ * (d : ℝ) ^ (-σ) = 1 := by
        rw [← Real.rpow_add hd0]; simp
      calc (1 + Real.log d) * ((d : ℝ) ^ (-σ) * (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - 2 * σ)))
          ≤ ((1 + 4 * lQ) * (d : ℝ) ^ σ) * ((d : ℝ) ^ (-σ) * (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - 2 * σ))) := by
            apply mul_le_mul_of_nonneg_right e1; positivity
        _ = (1 + 4 * lQ) * ((d : ℝ) ^ σ * (d : ℝ) ^ (-σ)) * (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - 2 * σ)) := by ring
        _ = (1 + 4 * lQ) * (d : ℝ) ^ (-σ) * (d : ℝ) ^ (-(1 - 2 * σ)) := by rw [e5]; ring
        _ ≤ (1 + 4 * lQ) * Real.exp (-(lQ / 40)) * (d : ℝ) ^ (-(1 - 2 * σ)) := by
            gcongr
    have hσ14 : σ ≤ 1 / 4 := by
      simp only [σ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hsm := smooth_rpow_sum (Nat.primesLE Q) (fun ℓ hℓ => Nat.prime_of_mem_primesLE hℓ) D3
      (fun d hd => ⟨by have := (hD3 d hd).2.1; omega, (hD3 d hd).2.2⟩) (s := 1 - 2 * σ) (by linarith)
    have heul := euler_rankin Q (by omega)
    have hmert := hM Q (by linarith)
    rw [Nat.floor_natCast] at hmert
    have heq : ∀ ℓ : ℕ, (ℓ : ℝ) ^ (-(1 - 2 * σ)) = (ℓ : ℝ) ^ (2 * (1 / (4 * Real.log Q)) - 1) := by
      intro ℓ; congr 1; simp only [σ, lQ]; ring
    simp only [heq] at hsm
    have hprod : ∏ ℓ ∈ Nat.primesLE Q, (1 - (ℓ : ℝ) ^ (2 * (1 / (4 * Real.log Q)) - 1))⁻¹ ≤
        Real.exp (8 * C) * lQ ^ 8 := by
      refine heul.trans ?_
      calc Real.exp (8 * ∑ ℓ ∈ Nat.primesLE Q, (1 : ℝ) / ℓ) ≤ Real.exp (8 * (Real.log lQ + C)) :=
            Real.exp_le_exp.2 (by linarith)
        _ = Real.exp (8 * C) * lQ ^ 8 := by
            rw [show 8 * (Real.log lQ + C) = 8 * C + ((8 : ℕ) : ℝ) * Real.log lQ by push_cast; ring,
              Real.exp_add, Real.exp_nat_mul, Real.exp_log hlQ0]
    have hQpow : Real.exp (-(lQ / 40)) = (Q : ℝ) ^ (-(1 / 40 : ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith)]; congr 1; simp only [lQ]; ring
    have hlogpow : lQ ^ 9 ≤ 360 ^ 9 * (Q : ℝ) ^ (1 / 40 : ℝ) := by
      have h1 := log_le_rpow_div (show (0 : ℝ) < Q by linarith) (show (0 : ℝ) < 1 / 360 by norm_num)
      have h2 : lQ ≤ 360 * (Q : ℝ) ^ (1 / 360 : ℝ) := by
        have : (Q : ℝ) ^ (1 / 360 : ℝ) / (1 / 360) = 360 * (Q : ℝ) ^ (1 / 360 : ℝ) := by ring
        linarith
      calc lQ ^ 9 ≤ (360 * (Q : ℝ) ^ (1 / 360 : ℝ)) ^ 9 := pow_le_pow_left₀ hlQ0.le h2 9
        _ = 360 ^ 9 * (Q : ℝ) ^ (1 / 40 : ℝ) := by
            rw [mul_pow]
            congr 1
            rw [← Real.rpow_natCast ((Q : ℝ) ^ (1 / 360 : ℝ)) 9, ← Real.rpow_mul (by linarith)]
            norm_num
    calc ∑ p ∈ T3, (1 : ℝ) / p = ∑ p ∈ T3, ((↑p)⁻¹ + 0) := by simp
      _ ≤ ∑ d ∈ D3, (1 + Real.log d) / d := by simpa using hg
      _ ≤ ∑ d ∈ D3, (1 + 4 * lQ) * Real.exp (-(lQ / 40)) * (d : ℝ) ^ (-(1 - 2 * σ)) :=
          Finset.sum_le_sum hterm
      _ = (1 + 4 * lQ) * Real.exp (-(lQ / 40)) * ∑ d ∈ D3, (d : ℝ) ^ (-(1 - 2 * σ)) := by
          rw [Finset.mul_sum]
      _ ≤ (1 + 4 * lQ) * Real.exp (-(lQ / 40)) * (Real.exp (8 * C) * lQ ^ 8) := by
          gcongr
          rw [show ∑ d ∈ D3, (d : ℝ) ^ (-(1 - 2 * σ)) =
              ∑ d ∈ D3, (d : ℝ) ^ (2 * (1 / (4 * Real.log Q)) - 1) by simp only [heq]]
          exact hsm.trans hprod
      _ ≤ (5 * lQ) * (Q : ℝ) ^ (-(1 / 40 : ℝ)) * (Real.exp (8 * C) * lQ ^ 8) := by
          rw [hQpow]; gcongr; linarith
      _ = 5 * Real.exp (8 * C) * (lQ ^ 9 * (Q : ℝ) ^ (-(1 / 40 : ℝ))) := by ring
      _ ≤ 5 * Real.exp (8 * C) * (360 ^ 9 * (Q : ℝ) ^ (1 / 40 : ℝ) * (Q : ℝ) ^ (-(1 / 40 : ℝ))) := by
          gcongr
      _ = CR := by
          rw [mul_assoc (360 ^ 9 : ℝ), ← Real.rpow_add (by linarith)]; simp [CR]
  -- conclude
  have hsum : ∑ p ∈ T, (1 : ℝ) / p ≤ 2 * Real.log lQ + C + 1 + CR := by
    rw [hsplit]; linarith
  have hprod := prod_ge_exp T (fun p hp => (hT p hp).1.two_le)
  refine le_trans ?_ hprod
  calc Real.exp (-2 * (C + 1 + CR)) / lQ ^ 4 = Real.exp (-2 * (2 * Real.log lQ + C + 1 + CR)) := by
        rw [show -2 * (2 * Real.log lQ + C + 1 + CR) = -2 * (C + 1 + CR) + -(((4 : ℕ) : ℝ) * Real.log lQ) by
          push_cast; ring, Real.exp_add, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hlQ0, div_eq_mul_inv]
    _ ≤ Real.exp (-2 * ∑ p ∈ T, (1 : ℝ) / p) := Real.exp_le_exp.2 (by linarith)

end Erdos10.E0

namespace Erdos10.E0

open Finset

/-- `θ` at a prime. -/
noncomputable def thetaP (Q ℓ : ℕ) : ℝ := if Q < ℓ then (1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)))⁻¹ else 1

theorem thetaP_le_two {Q ℓ : ℕ} (hQ : 16 ≤ Q) : thetaP Q ℓ ≤ 2 := by
  unfold thetaP
  split_ifs with h
  · have hℓ : (16 : ℝ) ≤ ℓ := by exact_mod_cast (show 16 ≤ ℓ by omega)
    have h1 : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [Real.rpow_neg (by linarith), show (1 / 2 : ℝ) = (16 ^ (1 / 4 : ℝ))⁻¹ by
        rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
      exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hℓ (by norm_num))
    have h0 : 0 < 1 - (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) := by linarith
    rw [inv_le_iff_one_le_mul₀ h0]; linarith
  · norm_num

theorem thetaP_nonneg (Q ℓ : ℕ) : 0 ≤ thetaP Q ℓ := by
  unfold thetaP
  split_ifs with h
  · apply inv_nonneg.2
    rcases Nat.eq_zero_or_pos ℓ with h0 | h0
    · subst h0; simp
    · have : (ℓ : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast h0) (by norm_num)
      linarith
  · norm_num

theorem theta_eq_prod (Q d : ℕ) : Avoid.theta Q d = ∏ ℓ ∈ d.primeFactors, thetaP Q ℓ := by
  unfold Avoid.theta thetaP
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one]

/-- Geometric tail from `k = 1`. -/
theorem geom_tail_le (c0 θ z : ℝ) (hθ : 0 ≤ θ) (hz0 : 0 ≤ z) (hz1 : z < 1) (E : ℕ) (hc0 : 0 ≤ c0) :
    ∑ k ∈ Finset.range E, (if k = 0 then c0 else θ * z ^ k) ≤ c0 + θ * z / (1 - z) := by
  rcases E with _ | E
  · simp; positivity
  · rw [Finset.sum_range_succ']
    simp only [Nat.succ_ne_zero, if_false, if_true]
    have h1 : ∑ k ∈ Finset.range E, θ * z ^ (k + 1) ≤ θ * z / (1 - z) := by
      have e : ∑ k ∈ Finset.range E, θ * z ^ (k + 1) = θ * z * ∑ k ∈ Finset.range E, z ^ k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [e, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (geom_partial_le hz0 hz1 E) (mul_nonneg hθ hz0)
    linarith

end Erdos10.E0

namespace Erdos10.E0

open Finset

theorem z_bounds {ℓ : ℕ} (hℓ : 2 ≤ ℓ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2)
    (htl : t * Real.log ℓ ≤ 1 / 2) : (ℓ : ℝ) ^ (t - 1) ≤ 2 / ℓ ∧ (ℓ : ℝ) ^ (t - 1) ≤ 3 / 4 := by
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have hℓ0 : (0 : ℝ) < ℓ := by linarith
  constructor
  · rw [Real.rpow_sub hℓ0, Real.rpow_one]
    apply div_le_div_of_nonneg_right _ hℓ0.le
    rw [Real.rpow_def_of_pos hℓ0]
    calc Real.exp (Real.log ℓ * t) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 2 := by
          have h := Real.exp_one_lt_d9
          have : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2)]
  · have : (ℓ : ℝ) ^ (t - 1) ≤ (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h2 : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hℓ2 (by norm_num)
    have h3 : (2 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 3 / 4 := by
      rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, inv_le_iff_one_le_mul₀ (by positivity)]
      have : (4 / 3 : ℝ) ≤ Real.sqrt 2 := by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    linarith

/-- **The layer sum** `W_q = ∑_{p : P⁺(d(p)) = q} θ(d(p))/p ≤ C (log q)^{17} / q` (modulo Mertens). -/
theorem W_bound (hMert : Erdos10.E1.MertensReciprocal) : ∃ CW : ℝ, 0 ≤ CW ∧ ∀ Q : ℕ, 16 ≤ Q →
    ∀ q : ℕ, q.Prime → Q < q → ∀ L : Finset ℕ,
      (∀ p ∈ L, p.Prime ∧ p ≠ 2 ∧ Avoid.topP (ordTwo p) = q) →
      ∑ p ∈ L, Avoid.theta Q (ordTwo p) / p ≤ CW * (Real.log q) ^ 17 / q := by
  obtain ⟨C, hC0, hM⟩ := mertens_upper hMert
  refine ⟨80 * Real.exp (16 * C), by positivity, ?_⟩
  intro Q hQ q hq hQq L hL
  have hq16 : (16 : ℝ) < q := by exact_mod_cast (show 16 < q by omega)
  have hq0 : (0 : ℝ) < q := by linarith
  set lq := Real.log q
  have hlq1 : 1 ≤ lq := by
    rw [Real.le_log_iff_exp_le hq0]; have := Real.exp_one_lt_d9; linarith
  have hlq0 : 0 < lq := by linarith
  set σ := 1 / (4 * lq)
  have hσ0 : 0 < σ := by positivity
  have hσ14 : σ ≤ 1 / 4 := by simp only [σ]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hLp : ∀ p ∈ L, p.Prime ∧ 2 ≤ ordTwo p := by
    intro p hp
    refine ⟨(hL p hp).1, ?_⟩
    exact Avoid.two_le_ordTwo (P := L) (fun r hr => ⟨(hL r hr).1, (hL r hr).2.1⟩) hp
  have hg := group_by_order L hLp (fun d => Avoid.theta Q d) (fun _ => 0)
    (fun d => Avoid.theta_nonneg Q d) (fun _ => le_rfl)
  simp only [zero_mul, add_zero] at hg
  set D := L.image ordTwo
  set Lq := Nat.primesLE q
  have hD : ∀ d ∈ D, 2 ≤ d ∧ q ∈ d.primeFactors ∧ d.primeFactors ⊆ Lq := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
    have hd2 := (hLp p hp).2
    have htop := (hL p hp).2.2
    have hmem := Avoid.topP_mem hd2
    rw [htop] at hmem
    refine ⟨hd2, hmem, fun ℓ hℓ => ?_⟩
    have hℓp := Nat.prime_of_mem_primeFactors hℓ
    refine Nat.mem_primesLE.2 ⟨?_, hℓp⟩
    rw [← htop]; exact Avoid.le_topP (by omega) hℓp (Nat.dvd_of_mem_primeFactors hℓ)
  set f : ℕ → ℕ → ℝ := fun ℓ k => if k = 0 then (if ℓ = q then 0 else 1)
    else thetaP Q ℓ * ((ℓ : ℝ) ^ (σ - 1)) ^ k
  have hf0 : ∀ ℓ k, 0 ≤ f ℓ k := by
    intro ℓ k
    simp only [f]
    by_cases hk : k = 0
    · rw [if_pos hk]; split_ifs <;> norm_num
    · rw [if_neg hk]; exact mul_nonneg (thetaP_nonneg Q ℓ) (pow_nonneg (by positivity) k)
  -- per-d identity
  have hid : ∀ d ∈ D, Avoid.theta Q d * (d : ℝ) ^ (σ - 1) = ∏ ℓ ∈ Lq, f ℓ (d.factorization ℓ) := by
    intro d hd
    obtain ⟨hd2, hqd, hsub⟩ := hD d hd
    have hd0 : d ≠ 0 := by omega
    rw [← Finset.prod_subset hsub (fun ℓ _ hℓ => by
      have hv : d.factorization ℓ = 0 := Finsupp.notMem_support_iff.mp (by rwa [Nat.support_factorization])
      have hne : ℓ ≠ q := fun h => hℓ (h ▸ hqd)
      simp only [f, hv, if_true, hne, if_false])]
    have hpf : ∀ ℓ ∈ d.primeFactors, f ℓ (d.factorization ℓ) =
        thetaP Q ℓ * ((ℓ : ℝ) ^ (d.factorization ℓ : ℕ)) ^ (σ - 1) := by
      intro ℓ hℓ
      have hv : d.factorization ℓ ≠ 0 :=
        Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
      simp only [f, hv, if_false]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [Finset.prod_congr rfl hpf, Finset.prod_mul_distrib, ← theta_eq_prod,
      ← prod_rpow_of_nonneg' _ _ (fun ℓ _ => by positivity)]
    congr 2
    have := prod_pow_factorization_of_subset hd0 (subset_refl d.primeFactors)
    exact_mod_cast this.symm
  -- bounds for the Euler factors
  have hzb : ∀ ℓ ∈ Lq, (ℓ : ℝ) ^ (σ - 1) ≤ 2 / ℓ ∧ (ℓ : ℝ) ^ (σ - 1) ≤ 3 / 4 := by
    intro ℓ hℓ
    obtain ⟨hℓq, hℓp⟩ := Nat.mem_primesLE.1 hℓ
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    apply z_bounds hℓp.two_le hσ0.le (by linarith)
    have : Real.log ℓ ≤ lq := Real.log_le_log hℓ0 (by exact_mod_cast hℓq)
    simp only [σ]
    rw [show 1 / (4 * lq) * Real.log ℓ = Real.log ℓ / (4 * lq) by ring, div_le_iff₀ (by positivity)]
    linarith
  set B : ℕ → ℝ := fun ℓ => if ℓ = q then 16 / q else Real.exp (16 / ℓ)
  have hB : ∀ ℓ ∈ Lq, ∀ E : ℕ, ∑ k ∈ Finset.range E, f ℓ k ≤ B ℓ := by
    intro ℓ hℓ E
    obtain ⟨hz1, hz2⟩ := hzb ℓ hℓ
    obtain ⟨_, hℓp⟩ := Nat.mem_primesLE.1 hℓ
    have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.pos
    set z := (ℓ : ℝ) ^ (σ - 1)
    have hz0 : 0 ≤ z := by positivity
    have hθ2 := thetaP_le_two (ℓ := ℓ) hQ
    have hθ0 := thetaP_nonneg Q ℓ
    have hgeo := geom_tail_le (if ℓ = q then 0 else 1) (thetaP Q ℓ) z hθ0 hz0 (by linarith) E
      (by split_ifs <;> norm_num)
    have hfe : ∑ k ∈ Finset.range E, f ℓ k =
        ∑ k ∈ Finset.range E, (if k = 0 then (if ℓ = q then (0 : ℝ) else 1) else thetaP Q ℓ * z ^ k) := rfl
    rw [hfe]
    refine hgeo.trans ?_
    have hfrac : thetaP Q ℓ * z / (1 - z) ≤ 16 / ℓ := by
      rw [div_le_div_iff₀ (by linarith) hℓ0]
      have : thetaP Q ℓ * z * ℓ ≤ 2 * 2 := by
        have h1 : z * ℓ ≤ 2 := by rw [le_div_iff₀ hℓ0] at hz1; linarith
        nlinarith
      nlinarith
    simp only [B]
    by_cases hℓq : ℓ = q
    · subst hℓq; rw [if_pos rfl, if_pos rfl, zero_add]; exact hfrac
    · have := Real.add_one_le_exp (16 / (ℓ : ℝ))
      rw [if_neg hℓq, if_neg hℓq]
      linarith
  have heul := euler_bound Lq D (fun d hd => ⟨by have := (hD d hd).1; omega, (hD d hd).2.2⟩) f hf0 B hB
  have hBprod : ∏ ℓ ∈ Lq, B ℓ ≤ 16 / q * Real.exp (16 * (Real.log lq + C)) := by
    have hqL : q ∈ Lq := Nat.mem_primesLE.2 ⟨le_rfl, hq⟩
    rw [← Finset.mul_prod_erase Lq B hqL]
    simp only [B, if_true]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.prod_congr rfl (fun ℓ hℓ => if_neg (Finset.ne_of_mem_erase hℓ) :
      ∀ ℓ ∈ Lq.erase q, (if ℓ = q then (16 : ℝ) / q else Real.exp (16 / ℓ)) = Real.exp (16 / ℓ)),
      ← Real.exp_sum]
    apply Real.exp_le_exp.2
    have hmert := hM q (by linarith)
    rw [Nat.floor_natCast] at hmert
    calc ∑ ℓ ∈ Lq.erase q, (16 : ℝ) / ℓ ≤ ∑ ℓ ∈ Lq, (16 : ℝ) / ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => by positivity)
      _ = 16 * ∑ ℓ ∈ Lq, (1 : ℝ) / ℓ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 16 * (Real.log lq + C) := by linarith
  have hterm : ∀ d ∈ D, Avoid.theta Q d * ((1 + Real.log d) / d) ≤
      (1 + 4 * lq) * (Avoid.theta Q d * (d : ℝ) ^ (σ - 1)) := by
    intro d hd
    have hd2 := (hD d hd).1
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
    have hθ := Avoid.theta_nonneg Q d
    have e1 : 1 + Real.log d ≤ (1 + 4 * lq) * (d : ℝ) ^ σ := by
      have h1 := log_le_rpow_div hd0 hσ0
      have h2 : 1 ≤ (d : ℝ) ^ σ := Real.one_le_rpow hd1 hσ0.le
      have : (d : ℝ) ^ σ / σ = 4 * lq * (d : ℝ) ^ σ := by simp only [σ]; field_simp
      nlinarith
    have e2 : (1 + Real.log d) / d ≤ (1 + 4 * lq) * (d : ℝ) ^ (σ - 1) := by
      rw [Real.rpow_sub hd0, Real.rpow_one, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right e1 hd0.le
    calc Avoid.theta Q d * ((1 + Real.log d) / d) ≤ Avoid.theta Q d * ((1 + 4 * lq) * (d : ℝ) ^ (σ - 1)) :=
          mul_le_mul_of_nonneg_left e2 hθ
      _ = _ := by ring
  calc ∑ p ∈ L, Avoid.theta Q (ordTwo p) / p ≤ ∑ d ∈ D, Avoid.theta Q d * ((1 + Real.log d) / d) := by
        simpa using hg
    _ ≤ ∑ d ∈ D, (1 + 4 * lq) * (Avoid.theta Q d * (d : ℝ) ^ (σ - 1)) := Finset.sum_le_sum hterm
    _ = (1 + 4 * lq) * ∑ d ∈ D, ∏ ℓ ∈ Lq, f ℓ (d.factorization ℓ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun d hd => by rw [hid d hd]
    _ ≤ (1 + 4 * lq) * (16 / q * Real.exp (16 * (Real.log lq + C))) := by
        gcongr
        exact heul.trans hBprod
    _ ≤ (5 * lq) * (16 / q * (Real.exp (16 * C) * lq ^ 16)) := by
        rw [show 16 * (Real.log lq + C) = 16 * C + ((16 : ℕ) : ℝ) * Real.log lq by push_cast; ring,
          Real.exp_add, Real.exp_nat_mul, Real.exp_log hlq0]
        gcongr; linarith
    _ = 80 * Real.exp (16 * C) * lq ^ 17 / q := by ring

end Erdos10.E0
