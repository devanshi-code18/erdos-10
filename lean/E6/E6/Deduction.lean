import Mathlib
import E6.Numerics

/-!
# Erdős #10, paper v23: the Cauchy–Schwarz deductions behind Theorem 8.8 (`thm:fixed-explicit`),
Corollary 8.9 (`cor:fixed-classes`) and the Pintz–Ruzsa type GRH upper bound, with the analytic inputs named.

Objects (paper, Section 8). Budget `k`; odd targets `n ∈ (X, 2X]`; a finite family of shifts
`s`, each a sum of at most `k` powers `2^c`, `c ≥ 1`; `R(n) = Σ_s Λ(n - s)` (von Mangoldt);
`R'(n) = Σ_s 1_{n-s prime} log(n - s)` (the prime part of `R`). A target `n` is *represented*
(`IsRep k n`) if `n = p + (sum of at most k powers of 2)` with `p` an odd prime.

Core (kernel): Cauchy–Schwarz and Minkowski,
`#{n : R'(n) > 0} · (‖G‖ + ‖R - G‖)² ≥ (Σ R')²` for every comparison function `G` (`core_count`).
-/

open Finset Filter
open scoped Classical

namespace Erdos10.Explicit

/-! ## Representations -/

/-- `n = p + (at most k powers of 2)`, `p` an odd prime, powers `2^c` with `c ≥ 0`. -/
def IsRep (k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ Odd p ∧ ∃ l : List ℕ, l.length ≤ k ∧ n = p + (l.map (2 ^ ·)).sum

lemma IsRep.mono {k k' n : ℕ} (h : IsRep k n) (hk : k ≤ k') : IsRep k' n := by
  obtain ⟨p, hp, hpo, l, hl, rfl⟩ := h
  exact ⟨p, hp, hpo, l, hl.trans hk, rfl⟩

/-- One more power `2^0 = 1`: if `n - 1` is represented at budget `k`, `n` is at budget `k+1`. -/
lemma IsRep.succ {k n : ℕ} (hn : 1 ≤ n) (h : IsRep k (n - 1)) : IsRep (k + 1) n := by
  obtain ⟨p, hp, hpo, l, hl, he⟩ := h
  refine ⟨p, hp, hpo, 0 :: l, by simp; omega, ?_⟩
  simp only [List.map_cons, pow_zero, List.sum_cons]
  omega

/-- The odd targets in `(X, 2X]`. -/
noncomputable def targets (X : ℝ) : Finset ℕ := (Ioc ⌊X⌋₊ ⌊2 * X⌋₊).filter Odd

/-- All targets in `(X, 2X]`. -/
noncomputable def targetsAll (X : ℝ) : Finset ℕ := Ioc ⌊X⌋₊ ⌊2 * X⌋₊

lemma mem_targetsAll {X : ℝ} (hX : 0 ≤ X) {n : ℕ} : n ∈ targetsAll X ↔ X < n ∧ (n : ℝ) ≤ 2 * X := by
  unfold targetsAll
  rw [mem_Ioc, Nat.floor_lt hX, Nat.le_floor_iff (by linarith)]

lemma card_targets_le {X : ℝ} (hX : 0 ≤ X) : ((targets X).card : ℝ) ≤ X / 2 + 2 := by
  have hinj : Set.InjOn (fun n : ℕ => n / 2) (targets X : Set ℕ) := by
    intro n hn m hm h
    simp only [coe_filter, Set.mem_setOf_eq, targets] at hn hm
    obtain ⟨-, ⟨a, rfl⟩⟩ := hn
    obtain ⟨-, ⟨b, rfl⟩⟩ := hm
    simp only at h; omega
  have hsub : (targets X).image (fun n => n / 2) ⊆ Icc (⌊X⌋₊ / 2) (⌊2 * X⌋₊ / 2) := by
    intro m hm
    simp only [mem_image, targets, mem_filter, mem_Ioc] at hm
    obtain ⟨n, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hm
    simp only [mem_Icc]; omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, Nat.card_Icc] at this
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : X < ⌊X⌋₊ + 1 := Nat.lt_floor_add_one X
  have h3 : ((⌊2 * X⌋₊ / 2 + 1 - ⌊X⌋₊ / 2 : ℕ) : ℝ) ≤ X / 2 + 2 := by
    have e1 : ((⌊2 * X⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊2 * X⌋₊ : ℝ) / 2 := Nat.cast_div_le
    have e2 : ((⌊X⌋₊ : ℝ) - 1) / 2 ≤ ((⌊X⌋₊ / 2 : ℕ) : ℝ) := by
      have := Nat.div_add_mod ⌊X⌋₊ 2
      have hm : ⌊X⌋₊ % 2 ≤ 1 := by omega
      have : (⌊X⌋₊ : ℝ) = 2 * ((⌊X⌋₊ / 2 : ℕ) : ℝ) + ((⌊X⌋₊ % 2 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have hm' : ((⌊X⌋₊ % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast hm
      linarith
    have hle : ⌊X⌋₊ / 2 ≤ ⌊2 * X⌋₊ / 2 + 1 := by
      have : ⌊X⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor (by linarith)
      omega
    have : ((⌊2 * X⌋₊ / 2 + 1 - ⌊X⌋₊ / 2 : ℕ) : ℝ) = ((⌊2 * X⌋₊ / 2 : ℕ) : ℝ) + 1 - ((⌊X⌋₊ / 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hle]; push_cast; ring
    linarith
  calc ((targets X).card : ℝ) ≤ ((⌊2 * X⌋₊ / 2 + 1 - ⌊X⌋₊ / 2 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ X / 2 + 2 := h3

/-! ## The core inequality -/

/-- Cauchy–Schwarz for counts: `(Σ_T f)² ≤ #{n ∈ T : f n > 0} · Σ_T f²` for `f ≥ 0`. -/
lemma sq_sum_le_card_mul (T : Finset ℕ) (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    (∑ n ∈ T, f n) ^ 2 ≤ ((T.filter fun n => 0 < f n).card : ℝ) * ∑ n ∈ T, f n ^ 2 := by
  have h1 : ∑ n ∈ T, f n = ∑ n ∈ T.filter (fun n => 0 < f n), f n := by
    rw [sum_filter_of_ne]; intro n _ hn; exact lt_of_le_of_ne (hf n) (Ne.symm hn)
  have h2 : ∑ n ∈ T.filter (fun n => 0 < f n), f n ^ 2 ≤ ∑ n ∈ T, f n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
  rw [h1]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (T.filter fun n => 0 < f n) (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at cs
  exact cs.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))

/-- Minkowski in `ℓ²(T)`: `√(Σ (g + h)²) ≤ √(Σ g²) + √(Σ h²)`. -/
lemma sqrt_sum_sq_add_le (T : Finset ℕ) (g h : ℕ → ℝ) :
    Real.sqrt (∑ n ∈ T, (g n + h n) ^ 2) ≤ Real.sqrt (∑ n ∈ T, g n ^ 2) + Real.sqrt (∑ n ∈ T, h n ^ 2) := by
  rw [Real.sqrt_le_left (by positivity)]
  have cs := Finset.sum_mul_sq_le_sq_mul_sq T g h
  have hg := Real.sq_sqrt (show 0 ≤ ∑ n ∈ T, g n ^ 2 by positivity)
  have hh := Real.sq_sqrt (show 0 ≤ ∑ n ∈ T, h n ^ 2 by positivity)
  have hgh : ∑ n ∈ T, g n * h n ≤ Real.sqrt (∑ n ∈ T, g n ^ 2) * Real.sqrt (∑ n ∈ T, h n ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.le_sqrt_of_sq_le cs
  have : ∑ n ∈ T, (g n + h n) ^ 2 = ∑ n ∈ T, g n ^ 2 + 2 * ∑ n ∈ T, g n * h n + ∑ n ∈ T, h n ^ 2 := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl (fun n _ => by ring)
  nlinarith [Real.sqrt_nonneg (∑ n ∈ T, g n ^ 2), Real.sqrt_nonneg (∑ n ∈ T, h n ^ 2)]

/-- **Core inequality.** For `0 ≤ R' ≤ R` and any `G`:
`(Σ_T R')² ≤ #{R' > 0} · (√(Σ_T G²) + √(Σ_T (R - G)²))²`. -/
theorem core_count (T : Finset ℕ) (R' R G : ℕ → ℝ) (h0 : ∀ n, 0 ≤ R' n) (hle : ∀ n, R' n ≤ R n) :
    (∑ n ∈ T, R' n) ^ 2 ≤ ((T.filter fun n => 0 < R' n).card : ℝ) *
      (Real.sqrt (∑ n ∈ T, G n ^ 2) + Real.sqrt (∑ n ∈ T, (R n - G n) ^ 2)) ^ 2 := by
  refine (sq_sum_le_card_mul T R' h0).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have h1 : ∑ n ∈ T, R' n ^ 2 ≤ ∑ n ∈ T, R n ^ 2 :=
    sum_le_sum (fun n _ => pow_le_pow_left₀ (h0 n) (hle n) 2)
  have h2 := sqrt_sum_sq_add_le T G (fun n => R n - G n)
  simp only [add_sub_cancel] at h2
  have h3 : ∑ n ∈ T, R n ^ 2 ≤ (Real.sqrt (∑ n ∈ T, G n ^ 2) + Real.sqrt (∑ n ∈ T, (R n - G n) ^ 2)) ^ 2 := by
    calc ∑ n ∈ T, R n ^ 2 = Real.sqrt (∑ n ∈ T, R n ^ 2) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  linarith

/-! ## Shift families and the counting functions -/

/-- A shift `s` is a sum of at most `k` powers `2^c` with `c ≥ 1`. -/
def GoodShift (k s : ℕ) : Prop :=
  ∃ l : List ℕ, l.length ≤ k ∧ (∀ c ∈ l, 1 ≤ c) ∧ s = (l.map (2 ^ ·)).sum

/-- `R(n) = Σ_{s ∈ S} Λ(n - s)` (von Mangoldt `Λ`; `S` a list, repetitions allowed). -/
noncomputable def Rsum (S : List ℕ) (n : ℕ) : ℝ :=
  (S.map fun s => (ArithmeticFunction.vonMangoldt (n - s) : ℝ)).sum

/-- `R'(n) = Σ_{s ∈ S} 1_{n - s prime} log(n - s)`. -/
noncomputable def RPsum (S : List ℕ) (n : ℕ) : ℝ :=
  (S.map fun s => if (n - s).Prime then Real.log (n - s : ℕ) else 0).sum

lemma RPsum_nonneg (S : List ℕ) (n : ℕ) : 0 ≤ RPsum S n := by
  unfold RPsum
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨s, -, rfl⟩ := hx
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.one_lt.le)
  · exact le_rfl

lemma RPsum_le_Rsum (S : List ℕ) (n : ℕ) : RPsum S n ≤ Rsum S n := by
  unfold RPsum Rsum
  induction S with
  | nil => simp
  | cons s S ih =>
    simp only [List.map_cons, List.sum_cons]
    apply add_le_add _ ih
    split_ifs with h
    · rw [ArithmeticFunction.vonMangoldt_apply_prime h]
    · exact ArithmeticFunction.vonMangoldt_nonneg

lemma exists_prime_of_RPsum_pos {S : List ℕ} {n : ℕ} (h : 0 < RPsum S n) :
    ∃ s ∈ S, (n - s).Prime := by
  by_contra hne
  push_neg at hne
  have : RPsum S n = 0 := by
    unfold RPsum
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    simp [hne s hs]
  linarith

lemma isRep_of_good {k n s : ℕ} (hn : Odd n) (hs : GoodShift k s) (hp : (n - s).Prime) :
    IsRep k n := by
  obtain ⟨l, hl, hc, rfl⟩ := hs
  have hle : (l.map (2 ^ ·)).sum ≤ n := by
    by_contra h; push_neg at h
    rw [Nat.sub_eq_zero_of_le h.le] at hp; exact Nat.not_prime_zero hp
  have heven : Even (l.map (2 ^ ·)).sum := by
    rw [even_iff_two_dvd]
    apply List.dvd_sum
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨c, hcl, rfl⟩ := hx
    exact dvd_pow_self 2 (by have := hc c hcl; omega)
  refine ⟨n - (l.map (2 ^ ·)).sum, hp, ?_, l, hl, by omega⟩
  have := Nat.Odd.sub_even hle hn heven
  exact this

/-! ## The asymptotic deduction (Theorem 8.8 shape) -/

lemma sqrt_two_mul_add (C v : ℝ) (hC : 0 ≤ C) (hv : 0 ≤ v) :
    (Real.sqrt C + Real.sqrt (v / 2)) ^ 2 * 2 = (Real.sqrt (2 * C) + Real.sqrt v) ^ 2 := by
  have h1 : Real.sqrt (2 * C) = Real.sqrt 2 * Real.sqrt C := Real.sqrt_mul (by norm_num) C
  have h2 : Real.sqrt v = Real.sqrt 2 * Real.sqrt (v / 2) := by
    rw [← Real.sqrt_mul (by norm_num)]; ring_nf
  rw [h1, h2]
  have h3 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  nlinarith [h3]

/-- **Deduction (Theorem 8.8 shape).** For a family of shift lists `S X` (each shift a sum of at
most `k` powers `2^c`, `c ≥ 1`), comparison functions `G X`, and constants `C > 0`, `v ≥ 0`,
the three inputs
* (PNT) `Σ_{odd n ∈ (X,2X]} R'(n) ≥ (1 - o(1)) M X`,
* (main term) `Σ G² ≤ (2C + o(1)) X M²`,
* (variance) `Σ (R - G)² ≤ (v + o(1)) X M²`,
with `M = |S X| ≥ 1`, imply `limsup #{odd n ∈ (X,2X] not represented}/(X/2) ≤ B(C, v)`. -/
theorem odd_failures_le (k : ℕ) (S : ℝ → List ℕ) (hS : ∀ X, ∀ s ∈ S X, GoodShift k s)
    (G : ℝ → ℕ → ℝ) (C v : ℝ) (hC : 0 < C) (hv : 0 ≤ v)
    (hPNT : ∀ ε > 0, ∀ᶠ X in atTop,
      (1 - ε) * (S X).length * X ≤ ∑ n ∈ targets X, RPsum (S X) n)
    (hMain : ∀ ε > 0, ∀ᶠ X in atTop,
      ∑ n ∈ targets X, G X n ^ 2 ≤ (2 * C + ε) * X * ((S X).length : ℝ) ^ 2)
    (hVar : ∀ ε > 0, ∀ᶠ X in atTop,
      ∑ n ∈ targets X, (Rsum (S X) n - G X n) ^ 2 ≤ (v + ε) * X * ((S X).length : ℝ) ^ 2)
    (hM : ∀ᶠ X in atTop, 1 ≤ (S X).length) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (Bk C v + ε) * (X / 2) := by
  intro ε hε
  -- continuity choice of η
  set g : ℝ → ℝ := fun η => (1 - η) ^ 2 / (Real.sqrt (2 * C + η) + Real.sqrt (v + η)) ^ 2 with hg
  have hden0 : 0 < Real.sqrt (2 * C + 0) + Real.sqrt (v + 0) := by
    have : 0 < Real.sqrt (2 * C + 0) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hcont : ContinuousAt g 0 := by
    have h1 : Continuous fun η : ℝ => Real.sqrt (2 * C + η) + Real.sqrt (v + η) :=
      (Real.continuous_sqrt.comp (continuous_const.add continuous_id)).add
        (Real.continuous_sqrt.comp (continuous_const.add continuous_id))
    exact ContinuousAt.div ((continuousAt_const.sub continuousAt_id).pow 2) (h1.pow 2).continuousAt
      (by show (Real.sqrt (2 * C + 0) + Real.sqrt (v + 0)) ^ 2 ≠ 0; exact (pow_pos hden0 2).ne')
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hgη : g 0 - ε / 4 ≤ g η := by
    have := hδg (x := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith [min_le_left (δ / 2) (1 / 2)])
    rw [Real.dist_eq] at this
    linarith [abs_lt.1 this]
  filter_upwards [hPNT η hη0, hMain η hη0, hVar η hη0, hM, eventually_ge_atTop (8 / ε),
    eventually_ge_atTop (1 : ℝ)] with X hP hMa hV hMX hX8 hX1
  set M : ℝ := ((S X).length : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hMX
  have hX0 : 0 < X := by linarith
  -- the core inequality
  have hcore := core_count (targets X) (RPsum (S X)) (Rsum (S X)) (G X) (RPsum_nonneg _)
    (RPsum_le_Rsum _)
  set P := ((targets X).filter fun n => 0 < RPsum (S X) n).card
  have hs1 : Real.sqrt (∑ n ∈ targets X, G X n ^ 2) ≤ Real.sqrt ((2 * C + η) * X) * M := by
    calc Real.sqrt (∑ n ∈ targets X, G X n ^ 2) ≤ Real.sqrt ((2 * C + η) * X * M ^ 2) :=
          Real.sqrt_le_sqrt hMa
      _ = Real.sqrt ((2 * C + η) * X) * M := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  have hs2 : Real.sqrt (∑ n ∈ targets X, (Rsum (S X) n - G X n) ^ 2) ≤ Real.sqrt ((v + η) * X) * M := by
    calc Real.sqrt (∑ n ∈ targets X, (Rsum (S X) n - G X n) ^ 2) ≤ Real.sqrt ((v + η) * X * M ^ 2) :=
          Real.sqrt_le_sqrt hV
      _ = Real.sqrt ((v + η) * X) * M := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith)]
  set D := Real.sqrt (2 * C + η) + Real.sqrt (v + η)
  have hD : 0 < D := by
    have : 0 < Real.sqrt (2 * C + η) := Real.sqrt_pos.2 (by linarith)
    positivity
  have hsum : Real.sqrt ((2 * C + η) * X) * M + Real.sqrt ((v + η) * X) * M = D * Real.sqrt X * M := by
    rw [Real.sqrt_mul (by linarith), Real.sqrt_mul (by linarith)]; ring
  have hP : g η * X ≤ P := by
    have h1 : ((1 - η) * M * X) ^ 2 ≤ (∑ n ∈ targets X, RPsum (S X) n) ^ 2 :=
      pow_le_pow_left₀ (by have : 0 ≤ 1 - η := by linarith
                           positivity) hP 2
    have h2 : (∑ n ∈ targets X, RPsum (S X) n) ^ 2 ≤ (P : ℝ) * (D * Real.sqrt X * M) ^ 2 := by
      refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [← hsum]
      exact pow_le_pow_left₀ (by positivity) (add_le_add hs1 hs2) 2
    have h3 : (D * Real.sqrt X * M) ^ 2 = D ^ 2 * X * M ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hX0.le]
    rw [h3] at h2
    have h4 : g η * X * (D ^ 2 * X * M ^ 2) = ((1 - η) * M * X) ^ 2 := by
      simp only [hg]; field_simp; ring
    have hpos : 0 < D ^ 2 * X * M ^ 2 := by positivity
    nlinarith
  -- failures ≤ targets − represented
  have hsub : (targets X).filter (fun n => 0 < RPsum (S X) n) ⊆ (targets X).filter (fun n => IsRep k n) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨s, hs, hp⟩ := exists_prime_of_RPsum_pos hn.2
    have hodd : Odd n := (mem_filter.1 hn.1).2
    exact isRep_of_good hodd (hS X s hs) hp
  have hfail : (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (targets X).card - P := by
    have h1 := card_filter_add_card_filter_not (s := targets X) (fun n => IsRep k n)
    have h2 := card_le_card hsub
    have : ((targets X).filter fun n => ¬ IsRep k n).card ≤ (targets X).card - P := by omega
    calc (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (((targets X).card - P : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ (targets X).card - P := by
          rw [Nat.cast_sub (by omega)]
  have hcard := card_targets_le hX0.le
  have hg0 : g 0 = ((Real.sqrt (2 * C) + Real.sqrt v) ^ 2)⁻¹ := by
    simp only [hg, add_zero, sub_zero, one_pow, one_div]
  have hB : Bk C v = 1 - 2 * g 0 := by
    rw [hg0, Bk, ← sqrt_two_mul_add C v hC.le hv]
    have : 0 < (Real.sqrt C + Real.sqrt (v / 2)) ^ 2 := by
      have : 0 < Real.sqrt C := Real.sqrt_pos.2 hC
      positivity
    field_simp
  rw [hB]
  have hεX : ε * X ≥ 8 := by rw [ge_iff_le, ← div_le_iff₀' hε]; linarith
  have hgX := mul_le_mul_of_nonneg_right hgη hX0.le
  have e1 : (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ X / 2 + 2 - g η * X := by linarith
  have e2 : (1 - 2 * g 0 + ε) * (X / 2) = X / 2 - g 0 * X + ε * X / 2 := by ring
  rw [e2]
  have e3 : (g 0 - ε / 4) * X = g 0 * X - ε * X / 4 := by ring
  linarith

/-! ## Theorem 8.8: the concrete objects and the named inputs -/

/-- `L = ⌊log₂(X/(4k))⌋`. -/
noncomputable def Lx (k : ℕ) (X : ℝ) : ℕ := ⌊Real.logb 2 (X / (4 * k))⌋₊

/-- The ordered shifts `s(a) = Σ_{i<k} 2^{a_i}`, `a ∈ [1, L]^k` (repeats allowed), as a list
of length `N = L^k`. -/
noncomputable def tupleShifts (k : ℕ) (X : ℝ) : List ℕ :=
  (univ : Finset (Fin k → Fin (Lx k X))).toList.map fun a => ∑ i, 2 ^ ((a i : ℕ) + 1)

lemma tupleShifts_length (k : ℕ) (X : ℝ) : (tupleShifts k X).length = Lx k X ^ k := by
  simp [tupleShifts]

lemma tupleShifts_good (k : ℕ) (X : ℝ) : ∀ s ∈ tupleShifts k X, GoodShift k s := by
  intro s hs
  simp only [tupleShifts, List.mem_map, mem_toList, mem_univ, true_and] at hs
  obtain ⟨a, rfl⟩ := hs
  refine ⟨List.ofFn fun i => (a i : ℕ) + 1, by simp, ?_, ?_⟩
  · intro c hc; simp only [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; omega
  · rw [List.map_ofFn, List.sum_ofFn]; rfl

lemma eventually_tupleShifts_length (k : ℕ) : ∀ᶠ X in atTop, 1 ≤ (tupleShifts k X).length := by
  simp only [tupleShifts_length]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Eventually.of_forall (fun X => by simp)
  filter_upwards [eventually_ge_atTop (8 * (k : ℝ))] with X hX
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h2 : (2 : ℝ) ≤ X / (4 * k) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h1 : (1 : ℝ) ≤ Real.logb 2 (X / (4 * k)) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using h2
  have : 1 ≤ Lx k X := by unfold Lx; exact Nat.le_floor (by simpa using h1)
  exact Nat.one_le_pow _ _ this

/-- Ramanujan's sum `c_q(m) = Σ_{b mod q, (b,q)=1} e(bm/q) = Σ_{(b,q)=1} cos(2πbm/q)`. -/
noncomputable def ramanujanSum (q m : ℕ) : ℝ :=
  ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), Real.cos (2 * Real.pi * b * m / q)

/-- `Λ_Q(m) = 2·1_{m odd} Σ_{q ≤ Q, q odd} μ(q) c_q(m)/φ(q)`. -/
noncomputable def LambdaQ (Q : ℝ) (m : ℕ) : ℝ :=
  if Odd m then 2 * ∑ q ∈ (Icc 1 ⌊Q⌋₊).filter Odd,
    (ArithmeticFunction.moebius q : ℝ) * ramanujanSum q m / (Nat.totient q : ℝ) else 0

/-- `R_Q(n) = Σ_a Λ_Q(n - s(a))` with `Q = X^{1/4 - δ}`. -/
noncomputable def RQ (k : ℕ) (δ X : ℝ) (n : ℕ) : ℝ :=
  ((tupleShifts k X).map fun s => LambdaQ (X ^ ((1 : ℝ) / 4 - δ)) (n - s)).sum

/-- **Named input (prime number theorem).** `Σ_{odd n ∈ (X,2X]} R'(n) ≥ (1 - o(1)) N X`, `R'` the
prime part of `R` (paper: `Σ_n R(n) = NX(1+o(1))` by the PNT; prime powers contribute
`O(√X L^{k+1})`). -/
def PNTInput (k : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    (1 - ε) * (tupleShifts k X).length * X ≤ ∑ n ∈ targets X, RPsum (tupleShifts k X) n

/-- **Named input (main term, Ramanujan-sum orthogonality).** `‖R_Q‖² ≤ (2C + o(1)) X N²`
(paper: `‖R_Q‖² = X Σ_{a,a'} 𝔖_Q(s - s') + O(N²Q⁴) = 2C_k X N²(1 + o(1))`). -/
def MainTermInput (k : ℕ) (δ C : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    ∑ n ∈ targets X, RQ k δ X n ^ 2 ≤ (2 * C + ε) * X * ((tupleShifts k X).length : ℝ) ^ 2

/-- **Named input (high and low frequencies, under GRH for Dirichlet `L`-functions).**
`‖R - R_Q‖² ≤ (v + o(1)) X N²` with `v = 0.75^{2k-2}(3.75 c_R + 0.65)`. Paper: Parseval
`‖R - R_Q‖² ≤ ∫|T|²|U|^{2k}`; on `{|U| ≥ 0.75L}` the transfer-operator Chernoff bound
(`I(0.75) ≥ 0.5217`) and Prop. 8.7(ii) under GRH (`sup|T|² ≪ X^{3/2+2δ+o(1)}`) give `o(XN²)`;
on `{|U| < 0.75L}` the Selberg upper bound (Halberstam–Richert Thm 3.11), the GRH cross terms
and `c_R ≤ 2.8176` bound the off-diagonal by `3.75 c_R X L²`, the diagonal by `0.65 X L²`. -/
def GRHVarianceInput (k : ℕ) (δ v : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    ∑ n ∈ targets X, (Rsum (tupleShifts k X) n - RQ k δ X n) ^ 2 ≤
      (v + ε) * X * ((tupleShifts k X).length : ℝ) ^ 2

/-- **Theorem 8.8 (explicit fixed-budget densities), deduction modulo the named inputs.**
For `k ≥ 10`, with `C = C_k ≤ C_10 ≤ 1.0010979` (the exact certificate cited in the paper) and `c_R ≤ 2.8176`:
`limsup #{odd n ∈ (X,2X] : n ≠ p + (≤ k powers of 2)}/(X/2) ≤ B_k`, where
`B_k = B(1.0010979, v_k)`; numerically `B_k ≤ 0.2799, …` (`B10_le` …). -/
theorem thm_fixed_explicit (k : ℕ) (_hk : 10 ≤ k) (δ C cR : ℝ) (hC0 : 0 < C) (hC : C ≤ C10up)
    (hcR0 : 0 ≤ cR) (hcR : cR ≤ 28176 / 10000)
    (hPNT : PNTInput k) (hMain : MainTermInput k δ C)
    (hVar : GRHVarianceInput k δ ((3 / 4 : ℝ) ^ (2 * k - 2) * (375 / 100 * cR + 65 / 100))) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (Bk C10up (vk k) + ε) * (X / 2) := by
  intro ε hε
  have hv0 : 0 ≤ (3 / 4 : ℝ) ^ (2 * k - 2) * (375 / 100 * cR + 65 / 100) := by positivity
  have h := odd_failures_le k (tupleShifts k) (tupleShifts_good k) (RQ k δ) C _ hC0 hv0
    hPNT hMain hVar (eventually_tupleShifts_length k) ε hε
  have hmono : Bk C ((3 / 4 : ℝ) ^ (2 * k - 2) * (375 / 100 * cR + 65 / 100)) ≤ Bk C10up (vk k) :=
    Bk_mono hC0 hC hv0 (vk_of_cR k hcR)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  calc _ ≤ _ := hX
    _ ≤ (Bk C10up (vk k) + ε) * (X / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith

/-! ## All integers (even `n` reduce to `n - 1` with budget `k - 1`) -/

lemma floor_sub_one' {X : ℝ} (hX : 1 ≤ X) : ⌊X - 1⌋₊ = ⌊X⌋₊ - 1 := by
  rw [Nat.floor_sub_one]

/-- If the odd failure densities at budgets `k` and `k - 1` are at most `β_k`, `β_{k-1}`
(relative to `X/2`), the failure density among all integers in `(X, 2X]` at budget `k` is at most
`(β_k + β_{k-1})/2` (relative to `X`). -/
theorem all_failures_le (k : ℕ) (βk βk1 : ℝ)
    (hk : ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) ≤ (βk + ε) * (X / 2))
    (hk1 : ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (βk1 + ε) * (X / 2)) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targetsAll X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) ≤ ((βk + βk1) / 2 + ε) * X := by
  intro ε hε
  have hsh : Tendsto (fun X : ℝ => X - 1) atTop atTop := tendsto_atTop_add_const_right _ (-1) tendsto_id
  filter_upwards [hk (ε / 2) (by positivity), hsh.eventually (hk1 (ε / 2) (by positivity)),
    eventually_ge_atTop (2 : ℝ), eventually_ge_atTop ((|βk1| + ε + 4) / (ε / 2))] with X h1 h2 hX2 hXbig
  have hX0 : 0 ≤ X := by linarith
  set A := (targetsAll X).filter fun n => ¬ IsRep (k + 1) n
  set O := (targets X).filter fun n => ¬ IsRep (k + 1) n
  set E := (targetsAll X).filter fun n => Even n ∧ ¬ IsRep (k + 1) n
  set O' := (targets (X - 1)).filter fun n => ¬ IsRep k n
  have hsplit : A ⊆ O ∪ E := by
    intro n hn
    simp only [A, O, E, mem_filter, mem_union, targets, targetsAll] at hn ⊢
    rcases Nat.even_or_odd n with he | ho
    · exact Or.inr ⟨hn.1, he, hn.2⟩
    · exact Or.inl ⟨⟨hn.1, ho⟩, hn.2⟩
  have hE : E.image (· - 1) ⊆ O' ∪ {⌊2 * X⌋₊ - 1} := by
    intro m hm
    simp only [E, O', mem_image, mem_filter, targetsAll, mem_Ioc, mem_union, mem_singleton,
      targets] at hm ⊢
    obtain ⟨n, ⟨⟨hn1, hn2⟩, he, hrep⟩, rfl⟩ := hm
    have hn0 : 1 ≤ n := by omega
    have hrep' : ¬ IsRep k (n - 1) := fun h => hrep (IsRep.succ hn0 h)
    have hf1 : ⌊X - 1⌋₊ = ⌊X⌋₊ - 1 := floor_sub_one' (by linarith)
    have hf2 : ⌊2 * (X - 1)⌋₊ = ⌊2 * X⌋₊ - 2 := by
      rw [show 2 * (X - 1) = 2 * X - 2 by ring, Nat.floor_sub_ofNat]
    have hodd : Odd (n - 1) := by
      obtain ⟨j, rfl⟩ := he; exact ⟨j - 1, by omega⟩
    by_cases hlast : n - 1 = ⌊2 * X⌋₊ - 1
    · exact Or.inr hlast
    · left
      refine ⟨⟨⟨?_, ?_⟩, hodd⟩, hrep'⟩
      · rw [hf1]
        have h0 : 1 ≤ ⌊X⌋₊ := Nat.one_le_floor_iff _ |>.2 (by linarith)
        exact Nat.sub_lt_sub_right h0 hn1
      · rw [hf2]
        have h1 : n ≠ ⌊2 * X⌋₊ := fun h => hlast (by rw [h])
        have h2 : n < ⌊2 * X⌋₊ := lt_of_le_of_ne hn2 h1
        exact Nat.le_sub_of_add_le (by omega)
  have hinj : Set.InjOn (· - 1) (E : Set ℕ) := by
    intro a ha b hb h
    simp only [E, coe_filter, Set.mem_setOf_eq, targetsAll, mem_Ioc] at ha hb
    simp only at h; omega
  have hcardE : (E.card : ℝ) ≤ O'.card + 1 := by
    have := card_le_card hE
    rw [card_image_of_injOn hinj] at this
    have h3 := card_union_le O' {⌊2 * X⌋₊ - 1}
    rw [card_singleton] at h3
    exact_mod_cast this.trans h3
  have hcardA : (A.card : ℝ) ≤ O.card + E.card := by
    have := (card_le_card hsplit).trans (card_union_le O E)
    exact_mod_cast this
  have hβ : (βk1 + ε / 2) * ((X - 1) / 2) ≤ (βk1 + ε / 2) * (X / 2) + (|βk1| + ε) := by
    nlinarith [abs_nonneg βk1, le_abs_self βk1, neg_abs_le βk1]
  have hbig : |βk1| + ε + 4 ≤ ε / 2 * X := by
    rwa [div_le_iff₀ (by positivity), mul_comm] at hXbig
  calc (A.card : ℝ) ≤ O.card + (O'.card + 1) := by linarith
    _ ≤ (βk + ε / 2) * (X / 2) + ((βk1 + ε / 2) * ((X - 1) / 2) + 1) := by linarith
    _ ≤ ((βk + βk1) / 2 + ε) * X := by nlinarith

/-! ## Corollary 8.9: every residue class modulo `M ≤ 480` (positive lower density) -/

/-- Dyadic summation: a failure bound `≤ c X` on every block `(X, 2X]`, `X ≥ X₀`, gives
`#{n ≤ Y : bad} ≤ #{n ≤ Y/2^J : bad} + c Y` whenever `Y/2^J ≥ X₀`. -/
lemma dyadic_sum (bad : ℕ → Prop) [DecidablePred bad] (c X₀ : ℝ) (hc : 0 ≤ c) (hX₀ : 1 ≤ X₀)
    (h : ∀ X ≥ X₀, (((targetsAll X).filter bad).card : ℝ) ≤ c * X) :
    ∀ J : ℕ, ∀ Y : ℝ, X₀ ≤ Y / 2 ^ J →
      (((Icc 1 ⌊Y⌋₊).filter bad).card : ℝ) ≤
        (((Icc 1 ⌊Y / 2 ^ J⌋₊).filter bad).card : ℝ) + c * Y * (1 - (1 / 2) ^ J) := by
  intro J
  induction J with
  | zero => intro Y _; simp
  | succ J ih =>
    intro Y hY
    have h2J : (0 : ℝ) < 2 ^ J := by positivity
    have hY0 : 0 ≤ Y := by
      by_contra hneg; push_neg at hneg
      have : Y / 2 ^ (J + 1) < 0 := div_neg_of_neg_of_pos hneg (by positivity)
      linarith
    set Z := Y / 2 ^ (J + 1) with hZdef
    have hZ : Y / 2 ^ J = 2 * Z := by rw [hZdef, pow_succ]; field_simp
    have hZ0 : 0 ≤ Z := by positivity
    have hY2 : X₀ ≤ Y / 2 ^ J := by rw [hZ]; linarith
    have h1 := ih Y hY2
    have hsub : (Icc 1 ⌊2 * Z⌋₊).filter bad ⊆ (Icc 1 ⌊Z⌋₊).filter bad ∪ (targetsAll Z).filter bad := by
      intro n hn
      simp only [mem_filter, mem_Icc, mem_union, targetsAll, mem_Ioc] at hn ⊢
      by_cases hle : n ≤ ⌊Z⌋₊
      · exact Or.inl ⟨⟨hn.1.1, hle⟩, hn.2⟩
      · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2⟩
    have h2 := (card_le_card hsub).trans (card_union_le _ _)
    have h3 := h Z hY
    have h4 : (((Icc 1 ⌊2 * Z⌋₊).filter bad).card : ℝ) ≤
        (((Icc 1 ⌊Z⌋₊).filter bad).card : ℝ) + c * Z := by
      have : (((Icc 1 ⌊2 * Z⌋₊).filter bad).card : ℝ) ≤
          (((Icc 1 ⌊Z⌋₊).filter bad).card : ℝ) + (((targetsAll Z).filter bad).card : ℝ) := by
        exact_mod_cast h2
      linarith
    rw [hZ] at h1
    have hcZ : c * Z = c * Y * ((1 / 2) ^ J - (1 / 2) ^ (J + 1)) := by
      have e : (1 / 2 : ℝ) ^ J - (1 / 2) ^ (J + 1) = 1 / 2 ^ (J + 1) := by
        rw [one_div_pow, one_div_pow, pow_succ]; field_simp; ring
      rw [e, hZdef]; ring
    calc (((Icc 1 ⌊Y⌋₊).filter bad).card : ℝ) ≤
          (((Icc 1 ⌊Z⌋₊).filter bad).card : ℝ) + c * Z + c * Y * (1 - (1 / 2) ^ J) := by linarith
      _ = _ := by rw [hcZ]; ring

lemma card_class_ge (M r : ℕ) (hM : 1 ≤ M) (n : ℕ) :
    (n : ℝ) / M - 4 ≤ (((Icc 1 n).filter fun x => x ≡ r [MOD M]).card : ℝ) := by
  set r₀ := r % M + M
  set m := n / M - 2
  have hsub : (range m).image (fun j => r₀ + j * M) ⊆ (Icc 1 n).filter fun x => x ≡ r [MOD M] := by
    intro x hx
    simp only [mem_image, mem_range] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    simp only [mem_filter, mem_Icc]
    have hr : r % M < M := Nat.mod_lt _ (by omega)
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · have h1 : (j + 3) * M ≤ n / M * M := Nat.mul_le_mul_right _ (by omega)
      have h2 : n / M * M ≤ n := Nat.div_mul_le_self n M
      have hr0 : r₀ < 2 * M := by simp only [r₀]; omega
      have : r₀ + j * M ≤ (j + 3) * M := by nlinarith
      omega
    · show (r % M + M + j * M) % M = r % M
      rw [show r % M + M + j * M = r % M + (1 + j) * M by ring, Nat.add_mul_mod_self_right, Nat.mod_mod]
  have hinj : Set.InjOn (fun j => r₀ + j * M) (range m : Set ℕ) := by
    intro a _ b _ h; simp only at h
    exact Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_left_cancel h)
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at hcard
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (n : ℝ) / M - 1 ≤ ((n / M : ℕ) : ℝ) := by
    have := Nat.div_add_mod n M
    have hlt : n % M < M := Nat.mod_lt _ (by omega)
    have e : (n : ℝ) = M * ((n / M : ℕ) : ℝ) + ((n % M : ℕ) : ℝ) := by exact_mod_cast this.symm
    have hlt' : ((n % M : ℕ) : ℝ) < M := by exact_mod_cast hlt
    rw [e, add_div, mul_div_cancel_left₀ _ hMpos.ne']
    have : ((n % M : ℕ) : ℝ) / M < 1 := by rw [div_lt_one hMpos]; exact hlt'
    linarith
  have h2 : ((n / M : ℕ) : ℝ) - 2 ≤ (m : ℝ) := by
    simp only [m]
    rcases le_or_gt 2 (n / M) with h | h
    · rw [Nat.cast_sub h]; simp
    · have : n / M - 2 = 0 := by omega
      rw [this]; push_cast
      have : ((n / M : ℕ) : ℝ) < 2 := by exact_mod_cast h
      linarith
  have h3 : (m : ℝ) ≤ (((Icc 1 n).filter fun x => x ≡ r [MOD M]).card : ℝ) := by exact_mod_cast hcard
  linarith

/-- **Corollary 8.9 (every residue class), deduction.** If the failure density among all integers
in the dyadic blocks `(X, 2X]` at budget `k` is at most `δ < 1/M`, then every residue class
`r mod M` has positive lower density of integers represented at budget `k`. -/
theorem classes_of_density (k M : ℕ) (hM : 1 ≤ M) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ : δ < 1 / M)
    (hdens : ∀ ε > 0, ∀ᶠ X in atTop,
      (((targetsAll X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (δ + ε) * X) (r : ℕ) :
    ∃ c > 0, ∀ᶠ Y in atTop,
      c * Y ≤ (((Icc 1 ⌊Y⌋₊).filter fun n => n ≡ r [MOD M] ∧ IsRep k n).card : ℝ) := by
  set ε := (1 / M - δ) / 4 with hε
  have hεpos : 0 < ε := by rw [hε]; linarith
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.1 (hdens ε hεpos)
  set X₁ := max X₀ 1
  have hX1 : 1 ≤ X₁ := le_max_right _ _
  refine ⟨ε, hεpos, ?_⟩
  have hbound : ∀ X ≥ X₁, (((targetsAll X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (δ + ε) * X :=
    fun X hX => hX₀ X (le_trans (le_max_left _ _) hX)
  have hds := dyadic_sum (fun n => ¬ IsRep k n) (δ + ε) X₁ (by linarith) hX1 hbound
  filter_upwards [eventually_ge_atTop (2 * X₁), eventually_ge_atTop ((4 * X₁ + 8) / ε)] with Y hY hYbig
  have hY0 : 0 < Y := by linarith
  -- choose J with X₁ ≤ Y/2^J < 2X₁
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, X₁ ≤ Y / 2 ^ J ∧ Y / 2 ^ J < 2 * X₁ := by
    have hX1p : 0 < X₁ := by linarith
    obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (Y / X₁) (by norm_num : (1 : ℝ) < 2)
    classical
    let P : ℕ → Prop := fun j => Y / 2 ^ j < 2 * X₁
    have hex : ∃ j, P j := ⟨J, by
      simp only [P]; rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hX1p] at hJ; nlinarith [show (0:ℝ) < 2 ^ J by positivity]⟩
    refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
    by_cases h0 : Nat.find hex = 0
    · exfalso; have := Nat.find_spec hex; rw [h0] at this; simp only [P, pow_zero, div_one] at this
      linarith
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
      simp only [P, not_lt] at hmin
      rw [hj, pow_succ, ← div_div]; linarith
  have h1 := hds J Y hJ1
  have hsmall : (((Icc 1 ⌊Y / 2 ^ J⌋₊).filter fun n => ¬ IsRep k n).card : ℝ) ≤ 2 * X₁ := by
    calc (((Icc 1 ⌊Y / 2 ^ J⌋₊).filter fun n => ¬ IsRep k n).card : ℝ) ≤
          ((Icc 1 ⌊Y / 2 ^ J⌋₊).card : ℝ) := by exact_mod_cast card_filter_le _ _
      _ = ⌊Y / 2 ^ J⌋₊ := by simp
      _ ≤ Y / 2 ^ J := Nat.floor_le (by positivity)
      _ ≤ 2 * X₁ := hJ2.le
  have hJpow : 0 ≤ (δ + ε) * Y * (1 / 2) ^ J := by positivity
  have hclass := card_class_ge M r hM ⌊Y⌋₊
  have hsplit : (((Icc 1 ⌊Y⌋₊).filter fun n => n ≡ r [MOD M]).card : ℝ) ≤
      (((Icc 1 ⌊Y⌋₊).filter fun n => n ≡ r [MOD M] ∧ IsRep k n).card : ℝ) +
        (((Icc 1 ⌊Y⌋₊).filter fun n => ¬ IsRep k n).card : ℝ) := by
    have hs : (Icc 1 ⌊Y⌋₊).filter (fun n => n ≡ r [MOD M]) ⊆
        (Icc 1 ⌊Y⌋₊).filter (fun n => n ≡ r [MOD M] ∧ IsRep k n) ∪
          (Icc 1 ⌊Y⌋₊).filter (fun n => ¬ IsRep k n) := by
      intro n hn
      simp only [mem_filter, mem_union] at hn ⊢
      by_cases h : IsRep k n
      · exact Or.inl ⟨hn.1, hn.2, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    exact_mod_cast (card_le_card hs).trans (card_union_le _ _)
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hYM : 4 * X₁ + 8 ≤ ε * Y := by rw [div_le_iff₀ hεpos] at hYbig; linarith
  have hfl : Y - 1 ≤ (⌊Y⌋₊ : ℝ) := by have := Nat.lt_floor_add_one Y; linarith
  have hfloorM : (Y - 1) / M ≤ (⌊Y⌋₊ : ℝ) / M := div_le_div_of_nonneg_right hfl hMpos.le
  have hYdivM : Y / M - 1 ≤ (Y - 1) / M := by
    rw [sub_div]; have : 1 / (M : ℝ) ≤ 1 := by rw [div_le_one hMpos]; exact_mod_cast hM
    linarith
  have hkey : Y / M = (δ + 4 * ε) * Y := by
    rw [hε]; field_simp; ring
  have hJ' : (δ + ε) * Y * (1 - (1 / 2) ^ J) ≤ (δ + ε) * Y := by nlinarith [hJpow]
  linarith

lemma Bk_nonneg {C v : ℝ} (hC : 1 ≤ C) (hv : 0 ≤ v) : 0 ≤ Bk C v := by
  unfold Bk
  have h1 : 1 ≤ Real.sqrt C := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hC
  have h2 : 0 ≤ Real.sqrt (v / 2) := Real.sqrt_nonneg _
  have h3 : 1 ≤ (Real.sqrt C + Real.sqrt (v / 2)) ^ 2 := by nlinarith
  have := inv_le_one_of_one_le₀ h3
  linarith

/-- **Corollary 8.9 (every residue class, explicitly), deduction modulo the inputs of
Theorem 8.8 at `k = 30` and `k = 31`.** For every `M ≤ 480` and every `r`, the integers
`n ≡ r (mod M)` that are `p + (at most 31 powers of 2)` have positive lower density.
(Uses Thm 8.8 at budgets 31 and 30, the even-`n` reduction, `½(B_30 + B_31) < 1/480`, and
dyadic summation; Theorem 9.4 is not used for `M ≤ 480`.) -/
theorem cor_fixed_classes (δQ C30 C31 cR30 cR31 : ℝ)
    (hC30 : 0 < C30) (hC30' : C30 ≤ C10up) (hC31 : 0 < C31) (hC31' : C31 ≤ C10up)
    (hcR30 : 0 ≤ cR30) (hcR30' : cR30 ≤ 28176 / 10000) (hcR31 : 0 ≤ cR31) (hcR31' : cR31 ≤ 28176 / 10000)
    (hPNT30 : PNTInput 30) (hMain30 : MainTermInput 30 δQ C30)
    (hVar30 : GRHVarianceInput 30 δQ ((3 / 4 : ℝ) ^ (2 * 30 - 2) * (375 / 100 * cR30 + 65 / 100)))
    (hPNT31 : PNTInput 31) (hMain31 : MainTermInput 31 δQ C31)
    (hVar31 : GRHVarianceInput 31 δQ ((3 / 4 : ℝ) ^ (2 * 31 - 2) * (375 / 100 * cR31 + 65 / 100)))
    (M : ℕ) (hM : 1 ≤ M) (hM480 : M ≤ 480) (r : ℕ) :
    ∃ c > 0, ∀ᶠ Y in atTop,
      c * Y ≤ (((Icc 1 ⌊Y⌋₊).filter fun n => n ≡ r [MOD M] ∧ IsRep 31 n).card : ℝ) := by
  have h31 := thm_fixed_explicit 31 (by norm_num) δQ C31 cR31 hC31 hC31' hcR31 hcR31' hPNT31 hMain31 hVar31
  have h30 := thm_fixed_explicit 30 (by norm_num) δQ C30 cR30 hC30 hC30' hcR30 hcR30' hPNT30 hMain30 hVar30
  have hall := all_failures_le 30 (Bk C10up (vk 31)) (Bk C10up (vk 30)) h31 h30
  have hCup : (1 : ℝ) ≤ C10up := by unfold C10up; norm_num
  have hnum := half_B30_B31_lt (C := C10up) (by linarith) le_rfl
  have hM' : (1 : ℝ) / 480 ≤ 1 / M := by
    apply one_div_le_one_div_of_le (by exact_mod_cast hM); exact_mod_cast hM480
  refine classes_of_density 31 M hM ((Bk C10up (vk 31) + Bk C10up (vk 30)) / 2) ?_ ?_ hall r
  · have := Bk_nonneg hCup (show 0 ≤ vk 31 by unfold vk; positivity)
    have := Bk_nonneg hCup (show 0 ≤ vk 30 by unfold vk; positivity)
    linarith
  · linarith

/-! ## The Pintz–Ruzsa type GRH upper bound: the Cauchy–Schwarz step -/

/-- **Deduction (Pintz–Ruzsa type bound).** If `Σ_{odd n ∈ (X,2X]} R(n)² ≤ (A + o(1)) X M²` and the PNT input holds, then
`limsup #{odd failures}/(X/2) ≤ 1 - 2/A`. -/
theorem x3_failures_le (k : ℕ) (S : ℝ → List ℕ) (hS : ∀ X, ∀ s ∈ S X, GoodShift k s)
    (A : ℝ) (hA : 0 < A)
    (hPNT : ∀ ε > 0, ∀ᶠ X in atTop,
      (1 - ε) * (S X).length * X ≤ ∑ n ∈ targets X, RPsum (S X) n)
    (hPR : ∀ ε > 0, ∀ᶠ X in atTop,
      ∑ n ∈ targets X, Rsum (S X) n ^ 2 ≤ (A + ε) * X * ((S X).length : ℝ) ^ 2)
    (hM : ∀ᶠ X in atTop, 1 ≤ (S X).length) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (1 - 2 / A + ε) * (X / 2) := by
  intro ε hε
  set g : ℝ → ℝ := fun η => (1 - η) ^ 2 / (A + η) with hg
  have hcont : ContinuousAt g 0 :=
    ContinuousAt.div ((continuousAt_const.sub continuousAt_id).pow 2)
      (continuousAt_const.add continuousAt_id) (by show A + 0 ≠ 0; rw [add_zero]; exact hA.ne')
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hgη : g 0 - ε / 4 ≤ g η := by
    have := hδg (x := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith [min_le_left (δ / 2) (1 / 2)])
    rw [Real.dist_eq] at this
    linarith [abs_lt.1 this]
  filter_upwards [hPNT η hη0, hPR η hη0, hM, eventually_ge_atTop (8 / ε),
    eventually_ge_atTop (1 : ℝ)] with X hP hR hMX hX8 hX1
  set M : ℝ := ((S X).length : ℝ)
  have hM1 : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hMX
  have hX0 : 0 < X := by linarith
  have hcore := core_count (targets X) (RPsum (S X)) (Rsum (S X)) (fun _ => 0) (RPsum_nonneg _)
    (RPsum_le_Rsum _)
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
    Real.sqrt_zero, sub_zero, zero_add] at hcore
  set P := ((targets X).filter fun n => 0 < RPsum (S X) n).card
  have hP' : g η * X ≤ P := by
    have h1 : ((1 - η) * M * X) ^ 2 ≤ (∑ n ∈ targets X, RPsum (S X) n) ^ 2 :=
      pow_le_pow_left₀ (by have : 0 ≤ 1 - η := by linarith
                           positivity) hP 2
    have h2 : (∑ n ∈ targets X, RPsum (S X) n) ^ 2 ≤ (P : ℝ) * ((A + η) * X * M ^ 2) := by
      refine hcore.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [Real.sq_sqrt (by positivity)]; exact hR
    have h4 : g η * X * ((A + η) * X * M ^ 2) = ((1 - η) * M * X) ^ 2 := by
      simp only [hg]; field_simp
    have hpos : 0 < (A + η) * X * M ^ 2 := by positivity
    nlinarith
  have hsub : (targets X).filter (fun n => 0 < RPsum (S X) n) ⊆ (targets X).filter (fun n => IsRep k n) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    refine ⟨hn.1, ?_⟩
    obtain ⟨s, hs, hp⟩ := exists_prime_of_RPsum_pos hn.2
    exact isRep_of_good (mem_filter.1 hn.1).2 (hS X s hs) hp
  have hfail : (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (targets X).card - P := by
    have h1 := card_filter_add_card_filter_not (s := targets X) (fun n => IsRep k n)
    have h2 := card_le_card hsub
    have : ((targets X).filter fun n => ¬ IsRep k n).card ≤ (targets X).card - P := by omega
    calc (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (((targets X).card - P : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ (targets X).card - P := by rw [Nat.cast_sub (by omega)]
  have hcard := card_targets_le hX0.le
  have hg0 : g 0 = 1 / A := by simp [hg]
  have hεX : ε * X ≥ 8 := by rw [ge_iff_le, ← div_le_iff₀' hε]; linarith
  have hgX := mul_le_mul_of_nonneg_right hgη hX0.le
  have e2 : (1 - 2 / A + ε) * (X / 2) = X / 2 - g 0 * X + ε * X / 2 := by rw [hg0]; ring
  rw [e2]
  have e3 : (g 0 - ε / 4) * X = g 0 * X - ε * X / 4 := by ring
  linarith

/-- **Named input (Pintz–Ruzsa type limsup bound, under GRH).** After Pintz–Ruzsa I (Acta
Arith. 109, 2003), Lemma 13: `limsup_X (B_k(X) - A_k) ≤ 8.14 ρ^{2k-2}`, `ρ = 0.716344`,
`A_k = 2(1 + Δ_k)`, where `B_k(X) = Σ_{odd n ∈ (X,2X]} R(n)² / (X M²)`. -/
def PintzRuzsaInput (k : ℕ) (Δ : ℝ) (S : ℝ → List ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∑ n ∈ targets X, Rsum (S X) n ^ 2 ≤
    (2 * (1 + Δ) + 814 / 100 * rhoPR ^ (2 * k - 2) + ε) * X * ((S X).length : ℝ) ^ 2

/-- **GRH upper bound (covered fraction), deduction.** With the PNT input and the
Pintz–Ruzsa-type input, the odd failure density at budget `k` is at most
`1 - 1/(1 + Δ_k + 4.07 ρ^{2k-2})`. -/
theorem x3_upper_bound (k : ℕ) (Δ : ℝ) (hΔ : 0 ≤ Δ) (S : ℝ → List ℕ)
    (hS : ∀ X, ∀ s ∈ S X, GoodShift k s)
    (hPNT : ∀ ε > 0, ∀ᶠ X in atTop,
      (1 - ε) * (S X).length * X ≤ ∑ n ∈ targets X, RPsum (S X) n)
    (hPR : PintzRuzsaInput k Δ S) (hM : ∀ᶠ X in atTop, 1 ≤ (S X).length) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep k n).card : ℝ) ≤
        (1 - (1 + Δ + 407 / 100 * rhoPR ^ (2 * k - 2))⁻¹ + ε) * (X / 2) := by
  have hρ : 0 ≤ rhoPR ^ (2 * k - 2) := by unfold rhoPR; positivity
  have hA : 0 < 2 * (1 + Δ) + 814 / 100 * rhoPR ^ (2 * k - 2) := by positivity
  have h := x3_failures_le k S hS _ hA hPNT hPR hM
  have e : 2 / (2 * (1 + Δ) + 814 / 100 * rhoPR ^ (2 * k - 2)) =
      (1 + Δ + 407 / 100 * rhoPR ^ (2 * k - 2))⁻¹ := by
    field_simp; ring
  simpa [e] using h

/-- The Pintz–Ruzsa type bound at `k = 10` with `Δ_10 ≤ 0.0010979`: odd failure density `≤ 1.1017%`. -/
theorem x3_k10_density (Δ : ℝ) (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ 10979 / 10000000) (S : ℝ → List ℕ)
    (hS : ∀ X, ∀ s ∈ S X, GoodShift 10 s)
    (hPNT : ∀ ε > 0, ∀ᶠ X in atTop,
      (1 - ε) * (S X).length * X ≤ ∑ n ∈ targets X, RPsum (S X) n)
    (hPR : PintzRuzsaInput 10 Δ S) (hM : ∀ᶠ X in atTop, 1 ≤ (S X).length) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((targets X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤ (11017 / 1000000 + ε) * (X / 2) := by
  intro ε hε
  filter_upwards [x3_upper_bound 10 Δ hΔ0 S hS hPNT hPR hM ε hε, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  have hnum := x3_k10 hΔ0 hΔ
  calc _ ≤ _ := hX
    _ ≤ (11017 / 1000000 + ε) * (X / 2) := by
        apply mul_le_mul_of_nonneg_right _ (by linarith); linarith

end Erdos10.Explicit
