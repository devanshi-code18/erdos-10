import Mathlib
import ErdosE0.Analytic

/-!
# Theorem R, (NS): generic estimates

Elementary pieces of the Rankin bound for `E3.R.TRNSR` (see `E3/TRNSR.lean`):
* `tail_rpow`: `Σ_{d ∈ D} d^{-1-κ} ≤ Y^{-κ}/κ` for distinct integers `d > Y ≥ 1`;
* `sum_rpow_ge_one`: `Σ_{d ∈ D} d^{-1-κ} ≤ 1 + 1/κ` for distinct integers `d ≥ 1`;
* `sum_rpow_dvd_sub_one`: `Σ d^{-1-κ} ≤ g^{-1-κ}(1 + 1/κ)` over distinct `d ≥ 2` with `g ∣ d - 1`;
* `perPrime`: `Σ_{q ∈ P} q^{-1-κ} gcd(t_q, L)^{1/2} ≤ Y^{-κ}(1 + 2/κ)` when every `t_q ∣ q - 1` and all prime
  factors of `L` exceed `Y`, given `∏_{ℓ ∣ L} (1 - ℓ^{-1/2})^{-1} ≤ 2`.
-/

namespace E3.R.NS

open Finset Real

/-- `(n - 1)^{-κ} - n^{-κ} ≥ κ n^{-1-κ}` for `n ≥ 2`, `0 < κ ≤ 1`. -/
theorem rpow_step (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (n : ℝ) (hn : 2 ≤ n) :
    κ * n ^ (-1 - κ) ≤ (n - 1) ^ (-κ) - n ^ (-κ) := by
  have hn0 : 0 < n := by linarith
  set u := 1 / n with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 / 2 := by rw [hu]; exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  have hb : (1 - u) ^ κ ≤ 1 - κ * u := by
    have := rpow_one_add_le_one_add_mul_self (s := -u) (p := κ) (by linarith) hκ.le hκ1
    simpa [sub_eq_add_neg, mul_neg] using this
  have hpos : 0 < 1 - u := by linarith
  have hpos' : 0 < 1 - κ * u := by nlinarith
  have hinv : 1 + κ * u ≤ (1 - u) ^ (-κ) := by
    rw [Real.rpow_neg hpos.le]
    rw [le_inv_comm₀ (by positivity) (by positivity)]
    calc (1 - u) ^ κ ≤ 1 - κ * u := hb
      _ ≤ (1 + κ * u)⁻¹ := by
        rw [le_inv_comm₀ hpos' (by positivity)]
        rw [inv_eq_one_div, le_div_iff₀ hpos']
        nlinarith [sq_nonneg (κ * u)]
  have e1 : n - 1 = n * (1 - u) := by rw [hu]; field_simp
  rw [e1, Real.mul_rpow hn0.le hpos.le]
  have e2 : n ^ (-1 - κ) = n ^ (-κ) * u := by
    rw [hu, show -1 - κ = -κ + (-1) by ring, Real.rpow_add hn0, Real.rpow_neg_one, one_div]
  rw [e2]
  have hnk : 0 < n ^ (-κ) := Real.rpow_pos_of_pos hn0 _
  nlinarith [mul_le_mul_of_nonneg_left hinv hnk.le]

/-- Telescoping over `(Y, Y + m]`. -/
theorem sum_Ioc_rpow (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Y : ℕ) (hY : 1 ≤ Y) (m : ℕ) :
    ∑ n ∈ Ioc Y (Y + m), (n : ℝ) ^ (-1 - κ) ≤ ((Y : ℝ) ^ (-κ) - ((Y + m : ℕ) : ℝ) ^ (-κ)) / κ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show Y + (m + 1) = (Y + m) + 1 by ring, Finset.sum_Ioc_succ_top (by omega)]
    have hstep := rpow_step κ hκ hκ1 (((Y + m + 1 : ℕ) : ℝ)) (by
      have : (2 : ℝ) ≤ ((Y + m + 1 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ Y + m + 1 by omega)
      exact this)
    have e : (((Y + m + 1 : ℕ) : ℝ) - 1) = ((Y + m : ℕ) : ℝ) := by push_cast; ring
    rw [e] at hstep
    rw [div_eq_mul_inv] at ih ⊢
    have hκi : 0 < κ⁻¹ := inv_pos.mpr hκ
    have : (((Y + m + 1 : ℕ) : ℝ)) ^ (-1 - κ) ≤
        (((Y + m : ℕ) : ℝ) ^ (-κ) - ((Y + m + 1 : ℕ) : ℝ) ^ (-κ)) * κ⁻¹ := by
      rw [le_mul_inv_iff₀ hκ]; linarith
    linarith

/-- **Tail bound.** -/
theorem tail_rpow (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Y : ℕ) (hY : 1 ≤ Y) (D : Finset ℕ)
    (hD : ∀ d ∈ D, Y < d) : ∑ d ∈ D, (d : ℝ) ^ (-1 - κ) ≤ (Y : ℝ) ^ (-κ) / κ := by
  set N := D.sup id with hN
  have hsub : D ⊆ Ioc Y (Y + N) := by
    intro d hd
    rw [mem_Ioc]
    exact ⟨hD d hd, by have := Finset.le_sup (f := id) hd; simp only [id] at this; omega⟩
  calc ∑ d ∈ D, (d : ℝ) ^ (-1 - κ) ≤ ∑ n ∈ Ioc Y (Y + N), (n : ℝ) ^ (-1 - κ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ((Y : ℝ) ^ (-κ) - ((Y + N : ℕ) : ℝ) ^ (-κ)) / κ := sum_Ioc_rpow κ hκ hκ1 Y hY N
    _ ≤ (Y : ℝ) ^ (-κ) / κ := by
        apply div_le_div_of_nonneg_right _ hκ.le
        have : 0 ≤ ((Y + N : ℕ) : ℝ) ^ (-κ) := by positivity
        linarith

theorem sum_rpow_ge_one (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (D : Finset ℕ) (hD : ∀ d ∈ D, 1 ≤ d) :
    ∑ d ∈ D, (d : ℝ) ^ (-1 - κ) ≤ 1 + 1 / κ := by
  rw [← Finset.sum_filter_add_sum_filter_not D (fun d => d = 1)]
  have h1 : ∑ d ∈ D.filter (fun d => d = 1), (d : ℝ) ^ (-1 - κ) ≤ 1 := by
    calc ∑ d ∈ D.filter (fun d => d = 1), (d : ℝ) ^ (-1 - κ)
        ≤ ∑ d ∈ ({1} : Finset ℕ), (d : ℝ) ^ (-1 - κ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro d hd; rw [mem_filter] at hd; rw [hd.2]; simp
          · intro _ _ _; positivity
      _ = 1 := by simp
  have h2 := tail_rpow κ hκ hκ1 1 le_rfl (D.filter (fun d => ¬ d = 1)) (fun d hd => by
    rw [mem_filter] at hd; have := hD d hd.1; omega)
  simp only [Nat.cast_one, Real.one_rpow] at h2
  linarith

/-- Multiples: distinct `d ≥ 2` with `g ∣ d - 1`. -/
theorem sum_rpow_dvd_sub_one (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (g : ℕ) (hg : 1 ≤ g)
    (D : Finset ℕ) (hD : ∀ d ∈ D, 2 ≤ d ∧ g ∣ d - 1) :
    ∑ d ∈ D, (d : ℝ) ^ (-1 - κ) ≤ (g : ℝ) ^ (-1 - κ) * (1 + 1 / κ) := by
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hinj : Set.InjOn (fun d => (d - 1) / g) (D : Set ℕ) := by
    intro d hd d' hd' h
    simp only at h
    have h1 := Nat.div_mul_cancel (hD d hd).2
    have h2 := Nat.div_mul_cancel (hD d' hd').2
    have := (hD d hd).1; have := (hD d' hd').1
    have : d - 1 = d' - 1 := by rw [← h1, ← h2, h]
    omega
  have hm1 : ∀ d ∈ D, 1 ≤ (d - 1) / g := by
    intro d hd
    have h1 := Nat.div_mul_cancel (hD d hd).2
    have := (hD d hd).1
    rcases Nat.eq_zero_or_pos ((d - 1) / g) with h0 | h0
    · rw [h0, zero_mul] at h1; omega
    · exact h0
  have hle : ∀ d ∈ D, (d : ℝ) ^ (-1 - κ) ≤ (g : ℝ) ^ (-1 - κ) * (((d - 1) / g : ℕ) : ℝ) ^ (-1 - κ) := by
    intro d hd
    have h1 := Nat.div_mul_cancel (hD d hd).2
    have hm : (1 : ℝ) ≤ (((d - 1) / g : ℕ) : ℝ) := by exact_mod_cast hm1 d hd
    rw [← Real.mul_rpow hg0.le (by linarith)]
    apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
    have : ((d - 1 : ℕ) : ℝ) = ((d - 1) / g : ℕ) * g := by exact_mod_cast h1.symm
    have h2 : ((d - 1 : ℕ) : ℝ) ≤ d := by
      have := (hD d hd).1; push_cast [show 1 ≤ d by omega]; linarith
    nlinarith
  calc ∑ d ∈ D, (d : ℝ) ^ (-1 - κ)
      ≤ ∑ d ∈ D, (g : ℝ) ^ (-1 - κ) * (((d - 1) / g : ℕ) : ℝ) ^ (-1 - κ) := sum_le_sum hle
    _ = (g : ℝ) ^ (-1 - κ) * ∑ m ∈ D.image (fun d => (d - 1) / g), (m : ℝ) ^ (-1 - κ) := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
    _ ≤ (g : ℝ) ^ (-1 - κ) * (1 + 1 / κ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply sum_rpow_ge_one κ hκ hκ1
        intro m hm; obtain ⟨d, hd, rfl⟩ := mem_image.mp hm; exact hm1 d hd

/-- **Per-prime bound.** -/
theorem perPrime (κ : ℝ) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (Y : ℕ) (hY : 1 ≤ Y) (P : Finset ℕ)
    (t : ℕ → ℕ) (hP : ∀ q ∈ P, 2 ≤ q ∧ Y < q ∧ t q ∣ q - 1) (L : ℕ) (hL : L ≠ 0)
    (hLY : ∀ ℓ ∈ L.primeFactors, Y < ℓ)
    (hprod : ∏ ℓ ∈ L.primeFactors, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 2) :
    ∑ q ∈ P, (q : ℝ) ^ (-1 - κ) * ((Nat.gcd (t q) L : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      (Y : ℝ) ^ (-κ) * (1 + 2 / κ) := by
  classical
  -- (a) gcd^{1/2} ≤ sum over divisors of L dividing q - 1
  have ha : ∀ q ∈ P, ((Nat.gcd (t q) L : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ g ∈ L.divisors, if g ∣ q - 1 then (g : ℝ) ^ (1 / 2 : ℝ) else 0 := by
    intro q hq
    have hmem : Nat.gcd (t q) L ∈ L.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hL⟩
    have hdvd : Nat.gcd (t q) L ∣ q - 1 := (Nat.gcd_dvd_left _ _).trans (hP q hq).2.2
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun g =>
      if g ∣ q - 1 then (g : ℝ) ^ (1 / 2 : ℝ) else 0) (fun g _ => by positivity) hmem)
    simp [hdvd]
  -- (b) swap
  have hb : ∑ q ∈ P, (q : ℝ) ^ (-1 - κ) * ((Nat.gcd (t q) L : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ g ∈ L.divisors, (g : ℝ) ^ (1 / 2 : ℝ) *
        ∑ q ∈ P.filter (fun q => g ∣ q - 1), (q : ℝ) ^ (-1 - κ) := by
    calc ∑ q ∈ P, (q : ℝ) ^ (-1 - κ) * ((Nat.gcd (t q) L : ℕ) : ℝ) ^ (1 / 2 : ℝ)
        ≤ ∑ q ∈ P, (q : ℝ) ^ (-1 - κ) *
            ∑ g ∈ L.divisors, if g ∣ q - 1 then (g : ℝ) ^ (1 / 2 : ℝ) else 0 :=
          sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (ha q hq) (by positivity)
      _ = ∑ g ∈ L.divisors, (g : ℝ) ^ (1 / 2 : ℝ) *
            ∑ q ∈ P.filter (fun q => g ∣ q - 1), (q : ℝ) ^ (-1 - κ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine sum_congr rfl fun g _ => ?_
          rw [Finset.sum_filter]
          refine sum_congr rfl fun q _ => ?_
          split_ifs <;> ring
  refine hb.trans ?_
  have h1mem : 1 ∈ L.divisors := Nat.mem_divisors.mpr ⟨one_dvd _, hL⟩
  rw [← Finset.add_sum_erase _ _ h1mem]
  -- g = 1
  have hone : ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
      ∑ q ∈ P.filter (fun q => 1 ∣ q - 1), (q : ℝ) ^ (-1 - κ) ≤ (Y : ℝ) ^ (-κ) / κ := by
    simp only [Nat.cast_one, Real.one_rpow, one_mul]
    exact tail_rpow κ hκ hκ1 Y hY _ (fun q hq => (hP q (mem_filter.mp hq).1).2.1)
  -- g ≠ 1
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hrest : ∀ g ∈ L.divisors.erase 1, (g : ℝ) ^ (1 / 2 : ℝ) *
      ∑ q ∈ P.filter (fun q => g ∣ q - 1), (q : ℝ) ^ (-1 - κ) ≤
        (Y : ℝ) ^ (-κ) * (1 + 1 / κ) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro g hg
    obtain ⟨hg1, hgL⟩ := mem_erase.mp hg
    have hgL' := Nat.mem_divisors.mp hgL
    have hg0 : g ≠ 0 := fun h => by rw [h] at hgL'; exact hL (Nat.eq_zero_of_zero_dvd hgL'.1)
    obtain ⟨ℓ, hℓ, hℓg⟩ := Nat.exists_prime_and_dvd hg1
    have hℓL : ℓ ∈ L.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ, hℓg.trans hgL'.1, hL⟩
    have hgY : Y < g := lt_of_lt_of_le (hLY ℓ hℓL) (Nat.le_of_dvd (Nat.pos_of_ne_zero hg0) hℓg)
    have hgpos : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
    have hs := sum_rpow_dvd_sub_one κ hκ hκ1 g (by omega) (P.filter (fun q => g ∣ q - 1))
      (fun q hq => ⟨(hP q (mem_filter.mp hq).1).1, (mem_filter.mp hq).2⟩)
    calc (g : ℝ) ^ (1 / 2 : ℝ) * ∑ q ∈ P.filter (fun q => g ∣ q - 1), (q : ℝ) ^ (-1 - κ)
        ≤ (g : ℝ) ^ (1 / 2 : ℝ) * ((g : ℝ) ^ (-1 - κ) * (1 + 1 / κ)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = (g : ℝ) ^ (-κ) * (1 + 1 / κ) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [← mul_assoc, ← Real.rpow_add hgpos]
          rw [show (1 / 2 : ℝ) + (-1 - κ) = -κ + (-(1 / 2 : ℝ)) by ring, Real.rpow_add hgpos]
          ring
      _ ≤ (Y : ℝ) ^ (-κ) * (1 + 1 / κ) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_rpow_of_nonpos hY0 (by exact_mod_cast hgY.le) (by linarith)
  have hsmooth := Erdos10.E0.smooth_rpow_sum L.primeFactors
    (fun ℓ hℓ => Nat.prime_of_mem_primeFactors hℓ) L.divisors
    (fun d hd => ⟨fun h => by rw [h] at hd; exact hL (Nat.eq_zero_of_zero_dvd (Nat.mem_divisors.mp hd).1),
      Nat.primeFactors_mono (Nat.mem_divisors.mp hd).1 hL⟩) (s := 1 / 2) (by norm_num)
  rw [← Finset.add_sum_erase _ _ h1mem] at hsmooth
  simp only [Nat.cast_one, Real.one_rpow] at hsmooth
  have hsum_rest : ∑ g ∈ L.divisors.erase 1, (g : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by linarith
  calc ((1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ∑ q ∈ P.filter (fun q => 1 ∣ q - 1), (q : ℝ) ^ (-1 - κ) +
        ∑ g ∈ L.divisors.erase 1, (g : ℝ) ^ (1 / 2 : ℝ) *
          ∑ q ∈ P.filter (fun q => g ∣ q - 1), (q : ℝ) ^ (-1 - κ)
      ≤ (Y : ℝ) ^ (-κ) / κ + ∑ g ∈ L.divisors.erase 1,
          (Y : ℝ) ^ (-κ) * (1 + 1 / κ) * (g : ℝ) ^ (-(1 / 2 : ℝ)) := add_le_add hone (sum_le_sum hrest)
    _ = (Y : ℝ) ^ (-κ) / κ + (Y : ℝ) ^ (-κ) * (1 + 1 / κ) *
          ∑ g ∈ L.divisors.erase 1, (g : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ (Y : ℝ) ^ (-κ) / κ + (Y : ℝ) ^ (-κ) * (1 + 1 / κ) * 1 := by
        gcongr
    _ = (Y : ℝ) ^ (-κ) * (1 + 2 / κ) := by ring

/-! ### The Rankin weight and its recursion -/

/-- `Φ(A) = (∏ A)^e · lcm_{p ∈ A}(t_p)^{-1/2}`. -/
noncomputable def Phi (t : ℕ → ℕ) (e : ℝ) (A : Finset ℕ) : ℝ :=
  ((∏ p ∈ A, p : ℕ) : ℝ) ^ e * ((A.lcm t : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))

theorem Phi_nonneg (t : ℕ → ℕ) (e : ℝ) (A : Finset ℕ) : 0 ≤ Phi t e A := by
  unfold Phi; positivity

theorem Phi_empty (t : ℕ → ℕ) (e : ℝ) : Phi t e ∅ = 1 := by simp [Phi]

theorem lcm_ne_zero (t : ℕ → ℕ) (A : Finset ℕ) (h : ∀ p ∈ A, t p ≠ 0) : A.lcm t ≠ 0 := by
  rw [Ne, Finset.lcm_eq_zero_iff]; push Not; exact fun p hp => h p hp

theorem Phi_insert (t : ℕ → ℕ) (e ε₁ : ℝ) (A : Finset ℕ) (q : ℕ) (hq : q ∉ A) (hq1 : 1 ≤ q)
    (htq : (q : ℝ) ^ ε₁ ≤ (t q : ℝ)) (hA : ∀ p ∈ A, t p ≠ 0) (hA1 : ∀ p ∈ A, 1 ≤ p) :
    Phi t e (insert q A) ≤
      Phi t e A * ((q : ℝ) ^ (e - ε₁ / 2) * ((Nat.gcd (t q) (A.lcm t) : ℕ) : ℝ) ^ (1 / 2 : ℝ)) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have htq0 : (0 : ℝ) < t q := lt_of_lt_of_le (Real.rpow_pos_of_pos hq0 _) htq
  have htq0' : t q ≠ 0 := by exact_mod_cast htq0.ne'
  set b := A.lcm t with hb
  have hb0 : b ≠ 0 := lcm_ne_zero t A hA
  set g := Nat.gcd (t q) b with hg
  have hg0 : g ≠ 0 := Nat.gcd_ne_zero_left htq0'
  have hgl : (g : ℝ) * (Nat.lcm (t q) b : ℝ) = (t q : ℝ) * b := by exact_mod_cast Nat.gcd_mul_lcm (t q) b
  have hgpos : (0 : ℝ) < g := by exact_mod_cast Nat.pos_of_ne_zero hg0
  have hbpos : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero hb0
  have hprodA : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by
    have : 0 < ∏ p ∈ A, p := Finset.prod_pos (fun p hp => hA1 p hp)
    exact_mod_cast this
  unfold Phi
  rw [Finset.prod_insert hq, Finset.lcm_insert, lcm_eq_nat_lcm, ← hb]
  have hl : ((Nat.lcm (t q) b : ℕ) : ℝ) = (t q : ℝ) * b / g := by
    field_simp; linarith [hgl]
  rw [hl, Nat.cast_mul]
  rw [Real.mul_rpow hq0.le hprodA.le]
  rw [Real.div_rpow (by positivity) hgpos.le, Real.mul_rpow htq0.le hbpos.le]
  have ht : (t q : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (q : ℝ) ^ (-(ε₁ / 2)) := by
    rw [show -(ε₁ / 2) = ε₁ * (-(1 / 2 : ℝ)) by ring, Real.rpow_mul hq0.le]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hq0 _) htq (by norm_num)
  rw [Real.rpow_neg hgpos.le (1 / 2 : ℝ), div_inv_eq_mul]
  rw [show e - ε₁ / 2 = e + (-(ε₁ / 2)) by ring, Real.rpow_add hq0]
  have h1 : 0 ≤ (q : ℝ) ^ e * ((∏ p ∈ A, p : ℕ) : ℝ) ^ e * (b : ℝ) ^ (-(1 / 2 : ℝ)) *
      (g : ℝ) ^ (1 / 2 : ℝ) := by positivity
  calc (q : ℝ) ^ e * ((∏ p ∈ A, p : ℕ) : ℝ) ^ e *
        ((t q : ℝ) ^ (-(1 / 2 : ℝ)) * (b : ℝ) ^ (-(1 / 2 : ℝ)) * (g : ℝ) ^ (1 / 2 : ℝ))
      = ((q : ℝ) ^ e * ((∏ p ∈ A, p : ℕ) : ℝ) ^ e * (b : ℝ) ^ (-(1 / 2 : ℝ)) *
          (g : ℝ) ^ (1 / 2 : ℝ)) * (t q : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
    _ ≤ ((q : ℝ) ^ e * ((∏ p ∈ A, p : ℕ) : ℝ) ^ e * (b : ℝ) ^ (-(1 / 2 : ℝ)) *
          (g : ℝ) ^ (1 / 2 : ℝ)) * (q : ℝ) ^ (-(ε₁ / 2)) := mul_le_mul_of_nonneg_left ht h1
    _ = ((∏ p ∈ A, p : ℕ) : ℝ) ^ e * (b : ℝ) ^ (-(1 / 2 : ℝ)) *
          ((q : ℝ) ^ e * (q : ℝ) ^ (-(ε₁ / 2)) * (g : ℝ) ^ (1 / 2 : ℝ)) := by ring

/-- Every `(k+1)`-set is `insert q B` with `|B| = k`, `q ∉ B`. -/
theorem sum_card_succ_le (P : Finset ℕ) (k : ℕ) (f : Finset ℕ → ℝ) (hf : ∀ A, 0 ≤ f A) :
    ∑ A ∈ P.powersetCard (k + 1), f A ≤
      ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B, f (insert q B) := by
  classical
  rw [Finset.sum_sigma']
  set T := (P.powersetCard k).sigma (fun B => P \ B)
  let φ : Finset ℕ → (Σ _ : Finset ℕ, ℕ) := fun A => ⟨A.erase (A.sup id), A.sup id⟩
  have hmem : ∀ A ∈ P.powersetCard (k + 1), A.sup id ∈ A := by
    intro A hA
    have hne : A.Nonempty := by
      rw [← Finset.card_pos, (mem_powersetCard.mp hA).2]; omega
    obtain ⟨i, hi, he⟩ := Finset.exists_mem_eq_sup A hne id
    rw [he]; exact hi
  have hinj : Set.InjOn φ (P.powersetCard (k + 1) : Set (Finset ℕ)) := by
    intro A hA A' hA' h
    simp only [φ, Sigma.mk.inj_iff, heq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    rw [← Finset.insert_erase (hmem A hA), ← Finset.insert_erase (hmem A' hA'), h1, h2]
  have hsub : (P.powersetCard (k + 1)).image φ ⊆ T := by
    intro x hx
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hx
    have hA' := mem_powersetCard.mp hA
    simp only [T, φ, mem_sigma, mem_powersetCard, mem_sdiff, mem_erase, ne_eq, not_true_eq_false,
      false_and, not_false_eq_true, and_true]
    refine ⟨⟨(Finset.erase_subset _ _).trans hA'.1, ?_⟩, hA'.1 (hmem A hA)⟩
    rw [Finset.card_erase_of_mem (hmem A hA), hA'.2]; rfl
  calc ∑ A ∈ P.powersetCard (k + 1), f A
      = ∑ A ∈ P.powersetCard (k + 1), f (insert (φ A).2 (φ A).1) := by
        refine sum_congr rfl fun A hA => ?_
        simp only [φ]; rw [Finset.insert_erase (hmem A hA)]
    _ = ∑ x ∈ (P.powersetCard (k + 1)).image φ, f (insert x.2 x.1) := (Finset.sum_image (f := fun x => f (insert x.2 x.1)) hinj).symm
    _ ≤ ∑ x ∈ T, f (insert x.2 x.1) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hf _)

theorem step_of_T (P : Finset ℕ) (Φ : Finset ℕ → ℝ) (hΦ : ∀ A, 0 ≤ Φ A)
    (w : ℕ → Finset ℕ → ℝ) (hw : ∀ q B, 0 ≤ w q B) (η : ℝ) (hη : 0 ≤ η) (k : ℕ)
    (hins : ∀ B ⊆ P, ∀ q ∈ P \ B, Φ (insert q B) ≤ Φ B * w q B)
    (hsum : ∀ B ⊆ P, B.card = k → ∑ q ∈ P, w q B ≤ η) :
    ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B, Φ (insert q B) ≤ η * ∑ B ∈ P.powersetCard k, Φ B := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun B hB => ?_
  have hB' := mem_powersetCard.mp hB
  calc ∑ q ∈ P \ B, Φ (insert q B) ≤ ∑ q ∈ P \ B, Φ B * w q B := sum_le_sum fun q hq => hins B hB'.1 q hq
    _ = Φ B * ∑ q ∈ P \ B, w q B := by rw [Finset.mul_sum]
    _ ≤ Φ B * ∑ q ∈ P, w q B := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => hw _ _)) (hΦ B)
    _ ≤ Φ B * η := mul_le_mul_of_nonneg_left (hsum B hB'.1 hB'.2) (hΦ B)
    _ = η * Φ B := mul_comm _ _

theorem T_le (P : Finset ℕ) (Φ : Finset ℕ → ℝ) (hΦ : ∀ A, 0 ≤ Φ A) (hΦ0 : Φ ∅ ≤ 1)
    (w : ℕ → Finset ℕ → ℝ) (hw : ∀ q B, 0 ≤ w q B) (η : ℝ) (hη : 0 ≤ η) (kmax : ℕ)
    (hins : ∀ B ⊆ P, ∀ q ∈ P \ B, Φ (insert q B) ≤ Φ B * w q B)
    (hsum : ∀ B ⊆ P, B.card < kmax → ∑ q ∈ P, w q B ≤ η) :
    ∀ k, k ≤ kmax → ∑ A ∈ P.powersetCard k, Φ A ≤ η ^ k := by
  intro k
  induction k with
  | zero => intro _; simpa using hΦ0
  | succ k ih =>
    intro hk
    calc ∑ A ∈ P.powersetCard (k + 1), Φ A
        ≤ ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B, Φ (insert q B) := sum_card_succ_le P k Φ hΦ
      _ ≤ η * ∑ B ∈ P.powersetCard k, Φ B :=
          step_of_T P Φ hΦ w hw η hη k hins (fun B hB hc => hsum B hB (by omega))
      _ ≤ η * η ^ k := mul_le_mul_of_nonneg_left (ih (by omega)) hη
      _ = η ^ (k + 1) := by ring

/-! ### Reduction of the (NS) sum to the Rankin weights -/

/-- Spread sets, for a general `t` (`E3.R.spreadR M ε = gspread (tR M) ε`). -/
def gspread (t : ℕ → ℕ) (ε : ℝ) (S : Finset ℕ) : Prop :=
  ∀ A ⊆ S, A.Nonempty → ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm t : ℕ) : ℝ)

theorem pointwise (P : Finset ℕ) (t : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (k0 : ℕ) (hk0 : 1 ≤ k0)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ t p ≠ 0)
    (hbig : ∀ A ⊆ P, A.Nonempty → ¬ (((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm t : ℕ) : ℝ)) →
      k0 + 1 ≤ A.card)
    (S : Finset ℕ) (hSP : S ⊆ P) (hS : gspread t ε S) (q : ℕ) (hqP : q ∈ P)
    (hqS : ∀ s ∈ S, q < s) (hns : ¬ gspread t ε (insert q S)) :
    (1 : ℝ) / ∏ s ∈ S, (s : ℝ) ≤
      ∑ B ∈ S.powerset.filter (fun B => k0 ≤ B.card),
        Phi t (ε / 2 - 1 + 1 / k0) (insert q B) * (1 / ∏ s ∈ S \ B, (s : ℝ)) := by
  classical
  unfold gspread at hns
  push Not at hns
  obtain ⟨A, hAsub, hAne, hviol⟩ := hns
  have hqA : q ∈ A := by
    by_contra hq
    exact absurd (hS A ((Finset.subset_insert_iff_of_notMem hq).mp hAsub) hAne) (not_le.mpr hviol)
  set B := A.erase q with hBdef
  have hBS : B ⊆ S := Finset.subset_insert_iff.mp hAsub
  have hAB : A = insert q B := (Finset.insert_erase hqA).symm
  have hqB : q ∉ B := Finset.notMem_erase q A
  have hAP : A ⊆ P := hAsub.trans (Finset.insert_subset hqP hSP)
  have hcardA := hbig A hAP hAne (not_le.mpr hviol)
  have hcardB : k0 ≤ B.card := by
    rw [hAB, Finset.card_insert_of_notMem hqB] at hcardA; omega
  have hBmem : B ∈ S.powerset.filter (fun B => k0 ≤ B.card) :=
    mem_filter.mpr ⟨mem_powerset.mpr hBS, hcardB⟩
  refine le_trans ?_ (Finset.single_le_sum (f := fun B =>
    Phi t (ε / 2 - 1 + 1 / k0) (insert q B) * (1 / ∏ s ∈ S \ B, (s : ℝ)))
    (fun B _ => mul_nonneg (Phi_nonneg _ _ _) (by positivity)) hBmem)
  rw [← hAB]
  -- real quantities
  have hq1 : 1 ≤ q := (hP q hqP).1
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hpos : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hP p hp).1
  set PA : ℝ := ((∏ p ∈ A, p : ℕ) : ℝ) with hPA
  set PB : ℝ := ∏ s ∈ B, (s : ℝ) with hPB
  set PR : ℝ := ∏ s ∈ S \ B, (s : ℝ) with hPR
  have hPBpos : 0 < PB := Finset.prod_pos fun s hs => hpos s (hSP (hBS hs))
  have hPRpos : 0 < PR := Finset.prod_pos fun s hs => hpos s (hSP (mem_sdiff.mp hs).1)
  have hPAeq : PA = q * PB := by
    rw [hPA, hAB, Finset.prod_insert hqB]; push_cast; rfl
  have hPApos : 0 < PA := by rw [hPAeq]; positivity
  have hPS : ∏ s ∈ S, (s : ℝ) = PR * PB := (Finset.prod_sdiff hBS).symm
  set ℓ : ℝ := ((A.lcm t : ℕ) : ℝ) with hℓ
  have hℓpos : 0 < ℓ := by
    have : A.lcm t ≠ 0 := lcm_ne_zero t A (fun p hp => (hP p (hAP hp)).2)
    rw [hℓ]; exact_mod_cast Nat.pos_of_ne_zero this
  -- Rankin: 1 ≤ PA^{ε/2} ℓ^{-1/2}
  have hrank : 1 ≤ PA ^ (ε / 2) * ℓ ^ (-(1 / 2 : ℝ)) := by
    have h1 : ℓ ^ (1 / 2 : ℝ) ≤ PA ^ (ε / 2) := by
      rw [show ε / 2 = ε * (1 / 2) by ring, Real.rpow_mul hPApos.le]
      exact Real.rpow_le_rpow hℓpos.le hviol.le (by norm_num)
    have h2 : ℓ ^ (1 / 2 : ℝ) * ℓ ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add hℓpos]; simp
    calc (1 : ℝ) = ℓ ^ (1 / 2 : ℝ) * ℓ ^ (-(1 / 2 : ℝ)) := h2.symm
      _ ≤ PA ^ (ε / 2) * ℓ ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
  -- q ≤ PA^{1/k0}
  have hk0r : (0 : ℝ) < k0 := by exact_mod_cast hk0
  have hqk : (q : ℝ) ^ k0 ≤ PA := by
    have h1 : (q : ℝ) ^ B.card ≤ PB := by
      have := Finset.pow_card_le_prod B (fun s => s) q (fun s hs => (hqS s (hBS hs)).le)
      have h' : ((q ^ B.card : ℕ) : ℝ) ≤ ((∏ s ∈ B, s : ℕ) : ℝ) := by exact_mod_cast this
      rw [hPB]; push_cast at h'; exact h'
    have h2 : (q : ℝ) ^ k0 ≤ (q : ℝ) ^ B.card :=
      pow_le_pow_right₀ (by exact_mod_cast hq1) hcardB
    have h3 : PB ≤ PA := by rw [hPAeq]; nlinarith [show (1 : ℝ) ≤ q by exact_mod_cast hq1]
    linarith
  have hqroot : (q : ℝ) ≤ PA ^ (1 / (k0 : ℝ)) := by
    calc (q : ℝ) = ((q : ℝ) ^ k0) ^ (1 / (k0 : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, mul_one_div_cancel hk0r.ne', Real.rpow_one]
      _ ≤ PA ^ (1 / (k0 : ℝ)) := Real.rpow_le_rpow (by positivity) hqk (by positivity)
  -- assemble
  unfold Phi
  rw [← hPA, ← hℓ, hPS]
  have e1 : PA ^ (ε / 2 - 1 + 1 / (k0 : ℝ)) = PA ^ (ε / 2) * PA ^ (1 / (k0 : ℝ)) / PA := by
    rw [show ε / 2 - 1 + 1 / (k0 : ℝ) = ε / 2 + 1 / (k0 : ℝ) + (-1) by ring,
      Real.rpow_add hPApos, Real.rpow_add hPApos, Real.rpow_neg_one]
    ring
  rw [e1]
  rw [div_le_iff₀ (by positivity)]
  have key : PA ^ (ε / 2) * PA ^ (1 / (k0 : ℝ)) / PA * ℓ ^ (-(1 / 2 : ℝ)) * (1 / PR) * (PR * PB) =
      (PA ^ (ε / 2) * ℓ ^ (-(1 / 2 : ℝ))) * (PA ^ (1 / (k0 : ℝ)) / q) := by
    rw [hPAeq]; field_simp
  rw [key]
  have hq' : 1 ≤ PA ^ (1 / (k0 : ℝ)) / q := by rw [le_div_iff₀ hq0]; linarith
  nlinarith

theorem sum_powerset_split (P : Finset ℕ) (F : Finset ℕ → Finset ℕ → ℝ) (hF : ∀ B R, 0 ≤ F B R) :
    ∑ S ∈ P.powerset, ∑ B ∈ S.powerset, F B (S \ B) ≤
      ∑ B ∈ P.powerset, ∑ R ∈ P.powerset, F B R := by
  classical
  rw [Finset.sum_sigma', ← Finset.sum_product']
  set T := P.powerset.sigma (fun S => S.powerset)
  let φ : (Σ _ : Finset ℕ, Finset ℕ) → Finset ℕ × Finset ℕ := fun x => (x.2, x.1 \ x.2)
  have hinj : Set.InjOn φ (T : Set (Σ _ : Finset ℕ, Finset ℕ)) := by
    rintro ⟨S, B⟩ hx ⟨S', B'⟩ hx' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    simp only [T, coe_sigma, Set.mem_sigma_iff, mem_coe, mem_powerset] at hx hx'
    have e1 : S = B ∪ (S \ B) := (Finset.union_sdiff_of_subset hx.2).symm
    have e2 : S' = B' ∪ (S' \ B') := (Finset.union_sdiff_of_subset hx'.2).symm
    have : S = S' := by rw [e1, e2, h2, h1]
    subst this; subst h1; rfl
  have hsub : T.image φ ⊆ P.powerset ×ˢ P.powerset := by
    intro y hy
    obtain ⟨⟨S, B⟩, hx, rfl⟩ := mem_image.mp hy
    simp only [T, mem_sigma, mem_powerset] at hx
    simp only [φ, mem_product, mem_powerset]
    exact ⟨hx.2.trans hx.1, sdiff_subset.trans hx.1⟩
  calc ∑ x ∈ T, F x.2 (x.1 \ x.2) = ∑ y ∈ T.image φ, F y.1 y.2 :=
        (Finset.sum_image (f := fun y => F y.1 y.2) hinj).symm
    _ ≤ ∑ y ∈ P.powerset ×ˢ P.powerset, F y.1 y.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hF _ _)

theorem sum_inv_powerset (P : Finset ℕ) :
    ∑ R ∈ P.powerset, (1 : ℝ) / ∏ s ∈ R, (s : ℝ) = ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  rw [Finset.prod_one_add]
  refine sum_congr rfl fun R _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

open Classical in
theorem reduction (P : Finset ℕ) (t : ℕ → ℕ) (ε : ℝ) (hε : 0 < ε) (k0 smax : ℕ) (hk0 : 1 ≤ k0)
    (hP : ∀ p ∈ P, 1 ≤ p ∧ t p ≠ 0)
    (hbig : ∀ A ⊆ P, A.Nonempty → ¬ (((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm t : ℕ) : ℝ)) →
      k0 + 1 ≤ A.card) :
    ∑ S ∈ P.powerset.filter (fun S => gspread t ε S ∧ S.card < smax),
      ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ gspread t ε (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ) ≤
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) *
      ∑ k ∈ Ico k0 smax, ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B,
        Phi t (ε / 2 - 1 + 1 / k0) (insert q B) := by
  set e := ε / 2 - 1 + 1 / (k0 : ℝ)
  have hpos : ∀ p ∈ P, (0 : ℝ) < p := fun p hp => by exact_mod_cast (hP p hp).1
  let h : Finset ℕ → ℝ := fun R => 1 / ∏ s ∈ R, (s : ℝ)
  let G : Finset ℕ → ℝ := fun B =>
    if k0 ≤ B.card ∧ B.card < smax then ∑ q ∈ P \ B, Phi t e (insert q B) else 0
  have hG : ∀ B, 0 ≤ G B := fun B => by
    simp only [G]; split_ifs
    · exact sum_nonneg fun q _ => Phi_nonneg _ _ _
    · exact le_rfl
  have hh : ∀ R ⊆ P, 0 ≤ h R := fun R hR => by
    simp only [h]; exact div_nonneg zero_le_one (Finset.prod_nonneg fun s hs => (hpos s (hR hs)).le)
  -- step 1: pointwise
  have step1 : ∀ S ∈ P.powerset.filter (fun S => gspread t ε S ∧ S.card < smax),
      ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ gspread t ε (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ) ≤ ∑ B ∈ S.powerset, G B * h (S \ B) := by
    intro S hS
    obtain ⟨hSP, hSsp, hScard⟩ := by simpa only [mem_filter, mem_powerset] using hS
    calc ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ gspread t ε (insert q S)),
          (1 : ℝ) / ∏ s ∈ S, (s : ℝ)
        ≤ ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ gspread t ε (insert q S)),
            ∑ B ∈ S.powerset.filter (fun B => k0 ≤ B.card), Phi t e (insert q B) * h (S \ B) := by
          refine sum_le_sum fun q hq => ?_
          obtain ⟨hqP, hqS, hns⟩ := by simpa only [mem_filter] using hq
          exact pointwise P t ε hε k0 hk0 hP hbig S hSP hSsp q hqP hqS hns
      _ ≤ ∑ q ∈ P \ S, ∑ B ∈ S.powerset.filter (fun B => k0 ≤ B.card),
            Phi t e (insert q B) * h (S \ B) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro q hq
            obtain ⟨hqP, hqS, _⟩ := by simpa only [mem_filter] using hq
            exact mem_sdiff.mpr ⟨hqP, fun hqS' => lt_irrefl q (hqS q hqS')⟩
          · intro q _ _
            exact sum_nonneg fun B hB => mul_nonneg (Phi_nonneg _ _ _)
              (hh _ (sdiff_subset.trans hSP))
      _ = ∑ B ∈ S.powerset.filter (fun B => k0 ≤ B.card), ∑ q ∈ P \ S,
            Phi t e (insert q B) * h (S \ B) := Finset.sum_comm
      _ ≤ ∑ B ∈ S.powerset.filter (fun B => k0 ≤ B.card), G B * h (S \ B) := by
          refine sum_le_sum fun B hB => ?_
          obtain ⟨hBS, hBk⟩ := by simpa only [mem_filter, mem_powerset] using hB
          have hBc : B.card < smax := lt_of_le_of_lt (Finset.card_le_card hBS) hScard
          simp only [G, if_pos (And.intro hBk hBc)]
          rw [← Finset.sum_mul]
          apply mul_le_mul_of_nonneg_right _ (hh _ (sdiff_subset.trans hSP))
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · exact Finset.sdiff_subset_sdiff (le_refl P) hBS
          · intro _ _ _; exact Phi_nonneg _ _ _
      _ ≤ ∑ B ∈ S.powerset, G B * h (S \ B) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro B hB _
          exact mul_nonneg (hG B) (hh _ (sdiff_subset.trans hSP))
  calc _ ≤ ∑ S ∈ P.powerset.filter (fun S => gspread t ε S ∧ S.card < smax),
          ∑ B ∈ S.powerset, G B * h (S \ B) := sum_le_sum step1
    _ ≤ ∑ S ∈ P.powerset, ∑ B ∈ S.powerset, G B * h (S \ B) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro S hS _
        exact sum_nonneg fun B hB => mul_nonneg (hG B)
          (hh _ (sdiff_subset.trans (mem_powerset.mp hS)))
    _ ≤ ∑ B ∈ P.powerset, ∑ R ∈ P.powerset, G B * (if R ⊆ P then h R else 0) := by
        refine le_trans (le_of_eq ?_) (sum_powerset_split P (fun B R => G B * (if R ⊆ P then h R else 0))
          (fun B R => mul_nonneg (hG B) (by split_ifs with hR; exact hh R hR; exact le_rfl)))
        refine sum_congr rfl fun S hS => sum_congr rfl fun B hB => ?_
        rw [if_pos (sdiff_subset.trans (mem_powerset.mp hS))]
    _ = (∑ B ∈ P.powerset, G B) * ∑ R ∈ P.powerset, h R := by
        rw [Finset.sum_mul_sum]
        refine sum_congr rfl fun B _ => sum_congr rfl fun R hR => ?_
        rw [if_pos (mem_powerset.mp hR)]
    _ = (∑ R ∈ P.powerset, h R) * ∑ B ∈ P.powerset, G B := mul_comm _ _
    _ = (∏ p ∈ P, (1 + 1 / (p : ℝ))) * ∑ k ∈ Ico k0 smax, ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B,
          Phi t e (insert q B) := by
        rw [sum_inv_powerset]
        congr 1
        rw [← Finset.sum_filter_add_sum_filter_not P.powerset (fun B => k0 ≤ B.card ∧ B.card < smax)]
        have h0 : ∑ B ∈ P.powerset.filter (fun B => ¬ (k0 ≤ B.card ∧ B.card < smax)), G B = 0 :=
          sum_eq_zero fun B hB => by simp only [G, if_neg (mem_filter.mp hB).2]
        rw [h0, add_zero]
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Ico k0 smax)
          (fun B hB => mem_Ico.mpr (mem_filter.mp hB).2)]
        refine sum_congr rfl fun k hk => ?_
        rw [Finset.powersetCard_eq_filter, Finset.filter_filter]
        apply sum_congr
        · ext B
          simp only [mem_filter, mem_powerset, mem_Ico] at hk ⊢
          constructor
          · rintro ⟨hB, -, rfl⟩; exact ⟨hB, rfl⟩
          · rintro ⟨hB, rfl⟩; exact ⟨hB, hk, rfl⟩
        · intro B hB
          simp only [mem_filter] at hB
          rw [mem_Ico] at hk
          have hc : k0 ≤ B.card ∧ B.card < smax := by rw [hB.2]; exact hk
          simp only [G]; rw [if_pos hc]

/-! ### Size of a violating set, the exponent `κ`, and `ω` of an lcm -/

theorem size_of_viol (t : ℕ → ℕ) (ε ε₁ : ℝ) (hε : 0 < ε) (A : Finset ℕ)
    (hA : ∀ p ∈ A, 2 ≤ p ∧ (p : ℝ) ^ ε₁ ≤ (t p : ℝ)) (hne : A.Nonempty)
    (hviol : ¬ (((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm t : ℕ) : ℝ))) : ε₁ < ε * A.card := by
  obtain ⟨m, hmA, hm⟩ := Finset.exists_mem_eq_sup A hne id
  simp only [id] at hm
  have hm2 : 2 ≤ m := (hA m hmA).1
  have hm1 : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hle : ∀ p ∈ A, p ≤ m := fun p hp => by rw [← hm]; exact Finset.le_sup (f := id) hp
  have ht0 : ∀ p ∈ A, t p ≠ 0 := fun p hp => by
    have h1 := (hA p hp).2
    have h2 : (0 : ℝ) < (p : ℝ) ^ ε₁ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < p by
      have := (hA p hp).1; omega)) _
    intro h; rw [h] at h1; push_cast at h1; linarith
  have hL0 : A.lcm t ≠ 0 := lcm_ne_zero t A ht0
  have htm : (t m : ℝ) ≤ ((A.lcm t : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hL0) (Finset.dvd_lcm hmA)
  have hprod : ((∏ q ∈ A, q : ℕ) : ℝ) ≤ (m : ℝ) ^ A.card := by
    have := Finset.prod_le_pow_card A (fun q => q) m hle
    exact_mod_cast this
  have hpow : ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ (m : ℝ) ^ (ε * A.card) := by
    calc ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((m : ℝ) ^ A.card) ^ ε :=
          Real.rpow_le_rpow (by positivity) hprod hε.le
      _ = (m : ℝ) ^ (ε * A.card) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), mul_comm]
  have hlt : (m : ℝ) ^ ε₁ < (m : ℝ) ^ (ε * A.card) := by
    calc (m : ℝ) ^ ε₁ ≤ (t m : ℝ) := (hA m hmA).2
      _ ≤ ((A.lcm t : ℕ) : ℝ) := htm
      _ < ((∏ q ∈ A, q : ℕ) : ℝ) ^ ε := not_le.mp hviol
      _ ≤ (m : ℝ) ^ (ε * A.card) := hpow
  exact (Real.rpow_lt_rpow_left_iff hm1).mp hlt

theorem card_of_viol (t : ℕ → ℕ) (ε ε₁ : ℝ) (hε : 0 < ε) (hε₁ : 0 < ε₁) (A : Finset ℕ)
    (hA : ∀ p ∈ A, 2 ≤ p ∧ (p : ℝ) ^ ε₁ ≤ (t p : ℝ)) (hne : A.Nonempty)
    (hviol : ¬ (((∏ q ∈ A, q : ℕ) : ℝ) ^ ε ≤ ((A.lcm t : ℕ) : ℝ))) : ⌊ε₁ / ε⌋₊ + 1 ≤ A.card := by
  have h := size_of_viol t ε ε₁ hε A hA hne hviol
  have h2 : ε₁ / ε < A.card := by rw [div_lt_iff₀ hε]; linarith
  have h3 : ⌊ε₁ / ε⌋₊ < A.card := (Nat.floor_lt (by positivity)).mpr h2
  omega

/-- The exponent bookkeeping: `κ = ε₁/2 - ε/2 - 1/k0` with `ε = ε₁²/40`, `k0 = ⌊ε₁/ε⌋₊`. -/
theorem kappa_bounds (ε₁ : ℝ) (hε₁ : 0 < ε₁) (hε₁' : ε₁ ≤ 1 / 12) :
    let ε := ε₁ ^ 2 / 40
    let k0 := ⌊ε₁ / ε⌋₊
    let κ := ε₁ / 2 - ε / 2 - 1 / (k0 : ℝ)
    1 ≤ k0 ∧ 0 < κ ∧ κ ≤ 1 ∧ 8 ≤ κ * (k0 + 1 : ℝ) := by
  intro ε k0 κ
  set a := 40 / ε₁ with ha
  have hεdef : ε₁ / ε = a := by simp only [ε, ha]; field_simp
  have ha480 : 480 ≤ a := by rw [ha, le_div_iff₀ hε₁]; linarith
  have hk0a : (k0 : ℝ) ≤ a := by rw [← hεdef]; exact Nat.floor_le (by positivity)
  have hk0a' : a - 1 < k0 := by
    rw [← hεdef]; have := Nat.lt_floor_add_one (ε₁ / ε); linarith
  have hk0pos : (0 : ℝ) < k0 := by linarith
  have hk01 : 1 ≤ k0 := by exact_mod_cast (show (1 : ℝ) ≤ k0 by linarith)
  have hε₁a : ε₁ = 40 / a := by rw [ha]; field_simp
  have hapos : 0 < a := by linarith
  -- κ ≥ 20/a - 20/a² - 1/(a-1)
  have hinv : 1 / (k0 : ℝ) ≤ 1 / (a - 1) := one_div_le_one_div_of_le (by linarith) hk0a'.le
  have hκlow : 20 / a - 20 / a ^ 2 - 1 / (a - 1) ≤ κ := by
    simp only [κ, ε]; rw [hε₁a]
    have : (40 / a) / 2 - (40 / a) ^ 2 / 40 / 2 = 20 / a - 20 / a ^ 2 := by field_simp; ring
    linarith
  have hbr : 0 < 20 / a - 20 / a ^ 2 - 1 / (a - 1) := by
    have h1 : 20 / a ^ 2 ≤ 20 / a / 480 := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h2 : 1 / (a - 1) ≤ 2 / a := by
      rw [div_le_div_iff₀ (by linarith) hapos]; linarith
    have h3 : 0 < 20 / a := by positivity
    have h4 : 2 / a = 20 / a / 10 := by ring
    linarith
  refine ⟨hk01, lt_of_lt_of_le hbr hκlow, ?_, ?_⟩
  · simp only [κ]
    have : 0 ≤ ε := by positivity
    have : 0 ≤ 1 / (k0 : ℝ) := by positivity
    linarith
  · have hκpos : 0 < κ := lt_of_lt_of_le hbr hκlow
    have h1 : κ * a ≤ κ * (k0 + 1 : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hκpos.le
    have h2 : (20 / a - 20 / a ^ 2 - 1 / (a - 1)) * a ≤ κ * a := mul_le_mul_of_nonneg_right hκlow hapos.le
    have h3 : (20 / a - 20 / a ^ 2 - 1 / (a - 1)) * a = 20 - 20 / a - a / (a - 1) := by
      field_simp
    have h4 : 20 / a ≤ 1 := by rw [div_le_one hapos]; linarith
    have h5 : a / (a - 1) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith

theorem prime_dvd_lcm (t : ℕ → ℕ) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∀ B : Finset ℕ, ℓ ∣ B.lcm t → ∃ p ∈ B, ℓ ∣ t p := by
  intro B
  induction B using Finset.induction_on with
  | empty => intro h; simp at h; exact absurd h hℓ.ne_one
  | insert a B ha ih =>
    intro h
    rw [Finset.lcm_insert, lcm_eq_nat_lcm] at h
    rcases (Nat.Prime.dvd_mul hℓ).mp (h.trans (Nat.lcm_dvd_mul _ _)) with h1 | h1
    · exact ⟨a, mem_insert_self a B, h1⟩
    · obtain ⟨p, hp, hp'⟩ := ih h1; exact ⟨p, mem_insert_of_mem hp, hp'⟩

theorem omega_lcm (t : ℕ → ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, t p ≠ 0) :
    (B.lcm t).primeFactors ⊆ B.biUnion (fun p => (t p).primeFactors) := by
  intro ℓ hℓ
  have hℓ' := Nat.mem_primeFactors.mp hℓ
  obtain ⟨p, hp, hdiv⟩ := prime_dvd_lcm t ℓ hℓ'.1 B hℓ'.2.1
  exact mem_biUnion.mpr ⟨p, hp, Nat.mem_primeFactors.mpr ⟨hℓ'.1, hdiv, hB p hp⟩⟩

/-- `∏_{ℓ ∈ L} (1 - ℓ^{-1/2})^{-1} ≤ 2` once `2 ω Y^{-1/2} ≤ log 2` and all `ℓ > Y ≥ 4`. -/
theorem euler_le_two (Y : ℕ) (hY : 4 ≤ Y) (Lp : Finset ℕ) (hL : ∀ ℓ ∈ Lp, Y < ℓ)
    (hω : 2 * (Lp.card : ℝ) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.log 2) :
    ∏ ℓ ∈ Lp, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ 2 := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast (show 0 < Y by omega)
  set u := (Y : ℝ) ^ (-(1 / 2 : ℝ)) with hu
  have hu0 : 0 ≤ u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    have : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [← this]
    exact Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hY) (by norm_num)
  have hfac : ∀ ℓ ∈ Lp, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ Real.exp (2 * u) := by
    intro ℓ hℓ
    have hv0 : 0 ≤ (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hvu : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ u :=
      Real.rpow_le_rpow_of_nonpos hY0 (by exact_mod_cast (hL ℓ hℓ).le) (by norm_num)
    set v := (ℓ : ℝ) ^ (-(1 / 2 : ℝ))
    have hv2 : v ≤ 1 / 2 := le_trans hvu hu2
    calc (1 - v)⁻¹ ≤ 1 + 2 * v := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
      _ ≤ 1 + 2 * u := by linarith
      _ ≤ Real.exp (2 * u) := by linarith [Real.add_one_le_exp (2 * u)]
  calc ∏ ℓ ∈ Lp, (1 - (ℓ : ℝ) ^ (-(1 / 2 : ℝ)))⁻¹ ≤ ∏ ℓ ∈ Lp, Real.exp (2 * u) :=
        Finset.prod_le_prod₀ (fun (ℓ : ℕ) hℓ => by
          have : (ℓ : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 :=
            le_trans (Real.rpow_le_rpow_of_nonpos hY0 (by exact_mod_cast (hL ℓ hℓ).le) (by norm_num)) hu2
          exact inv_nonneg.mpr (by linarith)) (fun ℓ hℓ => hfac ℓ hℓ)
    _ = Real.exp (2 * Lp.card * u) := by
        rw [Finset.prod_const, ← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr hω
    _ = 2 := Real.exp_log (by norm_num)

/-! ### Assembly (generic) -/

open Classical in
/-- **(NS), generic form.** With `ε = ε₁²/40`, `k0 = ⌊ε₁/ε⌋₊`, `κ = ε₁/2 - ε/2 - 1/k0` and
`η = Y^{-κ}(1 + 2/κ) ≤ 1/2`, the (NS) sum is at most `∏_{p ∈ P}(1 + 1/p) · 2 η^{k0+1}`. -/
theorem ns_bound (P : Finset ℕ) (t : ℕ → ℕ) (Y smax : ℕ) (ε₁ W : ℝ) (hε₁ : 0 < ε₁)
    (hε₁' : ε₁ ≤ 1 / 12) (hY : 4 ≤ Y) (hW0 : 0 ≤ W)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ Y < p ∧ (p : ℝ) ^ ε₁ ≤ (t p : ℝ) ∧ (∀ ℓ ∈ (t p).primeFactors, Y < ℓ) ∧
      ((t p).primeFactors.card : ℝ) ≤ W ∧ t p ∣ p - 1)
    (hω : 2 * ((smax : ℝ) * W) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Real.log 2)
    (k0 : ℕ) (hk0 : k0 = ⌊ε₁ / (ε₁ ^ 2 / 40)⌋₊) (κ : ℝ)
    (hκ : κ = ε₁ / 2 - ε₁ ^ 2 / 40 / 2 - 1 / (k0 : ℝ))
    (hη : (Y : ℝ) ^ (-κ) * (1 + 2 / κ) ≤ 1 / 2) :
    ∑ S ∈ P.powerset.filter (fun S => gspread t (ε₁ ^ 2 / 40) S ∧ S.card < smax),
      ∑ q ∈ P.filter (fun q => (∀ s ∈ S, q < s) ∧ ¬ gspread t (ε₁ ^ 2 / 40) (insert q S)),
        (1 : ℝ) / ∏ s ∈ S, (s : ℝ) ≤
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) * (2 * ((Y : ℝ) ^ (-κ) * (1 + 2 / κ)) ^ (k0 + 1)) := by
  set ε := ε₁ ^ 2 / 40 with hεdef
  have hε : 0 < ε := by positivity
  obtain ⟨hk01, hκpos, hκ1, -⟩ := kappa_bounds ε₁ hε₁ hε₁'
  rw [← hk0] at hk01 hκpos hκ1
  rw [← hκ] at hκpos hκ1
  set η := (Y : ℝ) ^ (-κ) * (1 + 2 / κ) with hηdef
  have hη0 : 0 ≤ η := by positivity
  have ht0 : ∀ p ∈ P, t p ≠ 0 := fun p hp => by
    have h1 := (hP p hp).2.2.1
    have h2 : (0 : ℝ) < (p : ℝ) ^ ε₁ := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < p by
      have := (hP p hp).1; omega)) _
    intro h; rw [h] at h1; push_cast at h1; linarith
  have hred := reduction P t ε hε k0 smax hk01 (fun p hp => ⟨by have := (hP p hp).1; omega, ht0 p hp⟩)
    (fun A hAP hne hv => by
      have := card_of_viol t ε ε₁ hε hε₁ A (fun p hp => ⟨(hP p (hAP hp)).1, (hP p (hAP hp)).2.2.1⟩) hne hv
      rw [hk0]; exact this)
  refine hred.trans (mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (hP p hp).1; omega)
    positivity))
  -- the Rankin weights
  set e := ε / 2 - 1 + 1 / (k0 : ℝ) with he
  let w : ℕ → Finset ℕ → ℝ := fun q B =>
    (q : ℝ) ^ (-1 - κ) * ((Nat.gcd (t q) (B.lcm t) : ℕ) : ℝ) ^ (1 / 2 : ℝ)
  have hw : ∀ q B, 0 ≤ w q B := fun q B => by simp only [w]; positivity
  have hins : ∀ B ⊆ P, ∀ q ∈ P \ B, Phi t e (insert q B) ≤ Phi t e B * w q B := by
    intro B hB q hq
    obtain ⟨hqP, hqB⟩ := mem_sdiff.mp hq
    have h := Phi_insert t e ε₁ B q hqB (by have := (hP q hqP).1; omega) (hP q hqP).2.2.1
      (fun p hp => ht0 p (hB hp)) (fun p hp => by have := (hP p (hB hp)).1; omega)
    have hexp : e - ε₁ / 2 = -1 - κ := by rw [he, hκ, hεdef]; ring
    rw [hexp] at h
    exact h
  have hsum : ∀ B ⊆ P, B.card < smax → ∑ q ∈ P, w q B ≤ η := by
    intro B hB hBc
    have hL0 : B.lcm t ≠ 0 := lcm_ne_zero t B (fun p hp => ht0 p (hB hp))
    have hsubω := omega_lcm t B (fun p hp => ht0 p (hB hp))
    have hLY : ∀ ℓ ∈ (B.lcm t).primeFactors, Y < ℓ := by
      intro ℓ hℓ
      obtain ⟨p, hp, hℓp⟩ := mem_biUnion.mp (hsubω hℓ)
      exact (hP p (hB hp)).2.2.2.1 ℓ hℓp
    have hcard : ((B.lcm t).primeFactors.card : ℝ) ≤ smax * W := by
      have h1 : (B.lcm t).primeFactors.card ≤ ∑ p ∈ B, (t p).primeFactors.card :=
        (Finset.card_le_card hsubω).trans Finset.card_biUnion_le
      have h2 : (∑ p ∈ B, ((t p).primeFactors.card : ℝ)) ≤ ∑ p ∈ B, W :=
        sum_le_sum fun p hp => (hP p (hB hp)).2.2.2.2.1
      rw [sum_const, nsmul_eq_mul] at h2
      have h3 : (B.card : ℝ) * W ≤ smax * W :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hBc.le) hW0
      have : ((B.lcm t).primeFactors.card : ℝ) ≤ ∑ p ∈ B, ((t p).primeFactors.card : ℝ) := by
        exact_mod_cast h1
      linarith
    have hprod := euler_le_two Y hY _ hLY (by
      have hu : 0 ≤ (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
      calc 2 * ((B.lcm t).primeFactors.card : ℝ) * (Y : ℝ) ^ (-(1 / 2 : ℝ))
          ≤ 2 * ((smax : ℝ) * W) * (Y : ℝ) ^ (-(1 / 2 : ℝ)) := by gcongr
        _ ≤ Real.log 2 := hω)
    exact perPrime κ hκpos hκ1 Y (by omega) P t
      (fun q hq => ⟨(hP q hq).1, (hP q hq).2.1, (hP q hq).2.2.2.2.2⟩) _ hL0 hLY hprod
  have hT := T_le P (Phi t e) (Phi_nonneg t e) (le_of_eq (Phi_empty t e)) w hw η hη0 smax hins hsum
  calc ∑ k ∈ Ico k0 smax, ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B, Phi t e (insert q B)
      ≤ ∑ k ∈ Ico k0 smax, η ^ (k + 1) := by
        refine sum_le_sum fun k hk => ?_
        have hk' := mem_Ico.mp hk
        calc ∑ B ∈ P.powersetCard k, ∑ q ∈ P \ B, Phi t e (insert q B)
            ≤ η * ∑ B ∈ P.powersetCard k, Phi t e B :=
              step_of_T P (Phi t e) (Phi_nonneg t e) w hw η hη0 k hins
                (fun B hB hc => hsum B hB (by omega))
          _ ≤ η * η ^ k := mul_le_mul_of_nonneg_left (hT k hk'.2.le) hη0
          _ = η ^ (k + 1) := by ring
    _ = η * ∑ k ∈ Ico k0 smax, η ^ k := by rw [Finset.mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ ≤ η * (η ^ k0 / (1 - η)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hη0 (by linarith)) hη0
    _ ≤ 2 * η ^ (k0 + 1) := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        have hx : 0 ≤ η ^ k0 * η := by positivity
        have h2 : 1 ≤ 2 * (1 - η) := by linarith
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left h2 hx]

end E3.R.NS
