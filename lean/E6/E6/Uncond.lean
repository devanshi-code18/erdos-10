import Mathlib
import E6.Deduction
import E6.Cantelli
import E6.UncondNumerics

/-!
# Erdős #10, paper v61: Theorem 8.12 (`thm:fixed-uncond`), unconditional fixed-budget densities

Without GRH: for every fixed `k ≥ 2` the upper density of odd integers that are not
`p + (at most k powers of 2)` is at most `(Δ_k + cρ^{2k-2})/(1 + Δ_k + cρ^{2k-2})`,
`ρ = 0.789401`, with `c = 4.0826` from the published Pintz–Ruzsa II, Lemma 9, or `c = 3.25`.

Objects (paper, proof of Thm 8.12). `L = ⌊log₂ X⌋`; ordered shifts `s(a) = 2^{a_1} + ⋯ + 2^{a_k}`,
`a_i ∈ [1, L]`; `r'_k(n) = Σ_a 1_{n - s(a) = p prime, p > X^{1-ε₀}} log p` (`rp`).

Core (kernel): for `X` large, `r'_k(n) > 0` forces `n` odd and represented; Cauchy–Schwarz over the
odd `n ≤ X` turns `Σ r' ≥ (1-o(1)) X L^k` and `Σ r'² ≤ 2XL^{2k}(1 + D + o(1))` into
`#{odd n ≤ X not represented} ≤ (D/(1+D) + o(1)) X/2` (`uncond_odd_failures`).
-/

open Finset Filter
open scoped Classical

namespace Erdos10.Uncond

open Erdos10.Explicit

/-! ## Objects -/

/-- `L = ⌊log₂ X⌋`. -/
noncomputable def LL (X : ℝ) : ℕ := ⌊Real.logb 2 X⌋₊

/-- The ordered shifts `s(a) = Σ_{i<k} 2^{a_i}`, `a ∈ [1, L]^k`, as a list of length `L^k`. -/
noncomputable def shiftsU (k : ℕ) (X : ℝ) : List ℕ :=
  (univ : Finset (Fin k → Fin (LL X))).toList.map fun a => ∑ i, 2 ^ ((a i : ℕ) + 1)

lemma shiftsU_length (k : ℕ) (X : ℝ) : (shiftsU k X).length = LL X ^ k := by
  simp [shiftsU]

lemma shiftsU_good (k : ℕ) (X : ℝ) : ∀ s ∈ shiftsU k X, GoodShift k s := by
  intro s hs
  simp only [shiftsU, List.mem_map, mem_toList, mem_univ, true_and] at hs
  obtain ⟨a, rfl⟩ := hs
  refine ⟨List.ofFn fun i => (a i : ℕ) + 1, by simp, ?_, ?_⟩
  · intro c hc; simp only [List.mem_ofFn] at hc; obtain ⟨i, rfl⟩ := hc; omega
  · rw [List.map_ofFn, List.sum_ofFn]; rfl

/-- `r'_k(n) = Σ_a 1_{n - s(a) prime, n - s(a) > X^{1-ε₀}} log(n - s(a))`. -/
noncomputable def rp (k : ℕ) (ε₀ X : ℝ) (n : ℕ) : ℝ :=
  ((shiftsU k X).map fun s =>
    if (n - s).Prime ∧ X ^ (1 - ε₀) < ((n - s : ℕ) : ℝ) then Real.log (n - s : ℕ) else 0).sum

/-- The integers `1 ≤ n ≤ X`. -/
noncomputable def upTo (X : ℝ) : Finset ℕ := Icc 1 ⌊X⌋₊

/-- The odd integers `1 ≤ n ≤ X`. -/
noncomputable def oddUpTo (X : ℝ) : Finset ℕ := (upTo X).filter Odd

lemma rp_nonneg (k : ℕ) (ε₀ X : ℝ) (n : ℕ) : 0 ≤ rp k ε₀ X n := by
  unfold rp
  apply List.sum_nonneg
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨s, -, rfl⟩ := hx
  split_ifs with h
  · exact Real.log_nonneg (by exact_mod_cast h.1.one_lt.le)
  · exact le_rfl

/-- For `X^{1-ε₀} ≥ 2`, `r'_k(n) > 0` forces `n` odd and `n = p + (k powers of 2)`. -/
lemma odd_rep_of_rp_pos {k : ℕ} {ε₀ X : ℝ} (hX : 2 ≤ X ^ (1 - ε₀)) {n : ℕ}
    (h : 0 < rp k ε₀ X n) : Odd n ∧ IsRep k n := by
  by_contra hne
  have : rp k ε₀ X n = 0 := by
    unfold rp
    apply List.sum_eq_zero
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨s, hs, rfl⟩ := hx
    split_ifs with hp
    · exfalso; apply hne
      obtain ⟨l, hl, hc, rfl⟩ := shiftsU_good k X s hs
      have hle : (l.map (2 ^ ·)).sum ≤ n := by
        by_contra hlt; push_neg at hlt
        rw [Nat.sub_eq_zero_of_le hlt.le] at hp; exact Nat.not_prime_zero hp.1
      have heven : Even (l.map (2 ^ ·)).sum := by
        rw [even_iff_two_dvd]
        apply List.dvd_sum
        intro x hx
        simp only [List.mem_map] at hx
        obtain ⟨c, hcl, rfl⟩ := hx
        exact dvd_pow_self 2 (by have := hc c hcl; omega)
      have hp2 : n - (l.map (2 ^ ·)).sum ≠ 2 := by
        intro h2; rw [h2] at hp; push_cast at hp; linarith [hp.2]
      have hpo : Odd (n - (l.map (2 ^ ·)).sum) := hp.1.odd_of_ne_two hp2
      refine ⟨?_, n - (l.map (2 ^ ·)).sum, hp.1, hpo, l, hl, by omega⟩
      have e : n = (n - (l.map (2 ^ ·)).sum) + (l.map (2 ^ ·)).sum := by omega
      rw [e]; exact hpo.add_even heven
    · rfl
  linarith

/-- `#{odd n ≤ X} ≤ X/2 + 1`. -/
lemma card_oddUpTo_le {X : ℝ} (hX : 0 ≤ X) : ((oddUpTo X).card : ℝ) ≤ X / 2 + 1 := by
  have hinj : Set.InjOn (fun n : ℕ => n / 2) (oddUpTo X : Set ℕ) := by
    intro n hn m hm h
    simp only [coe_filter, Set.mem_setOf_eq, oddUpTo] at hn hm
    obtain ⟨-, ⟨a, rfl⟩⟩ := hn
    obtain ⟨-, ⟨b, rfl⟩⟩ := hm
    simp only at h; omega
  have hsub : (oddUpTo X).image (fun n => n / 2) ⊆ range (⌊X⌋₊ / 2 + 1) := by
    intro m hm
    simp only [mem_image, oddUpTo, upTo, mem_filter, mem_Icc] at hm
    obtain ⟨n, ⟨⟨h1, h2⟩, -⟩, rfl⟩ := hm
    simp only [mem_range]; omega
  have := card_le_card hsub
  rw [card_image_of_injOn hinj, card_range] at this
  have h1 : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have e1 : ((⌊X⌋₊ / 2 : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) / 2 := Nat.cast_div_le
  calc ((oddUpTo X).card : ℝ) ≤ ((⌊X⌋₊ / 2 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    _ ≤ X / 2 + 1 := by push_cast; linarith

/-- `Σ_{odd n ≤ X} r' = Σ_{n ≤ X} r'` once `X^{1-ε₀} ≥ 2`. -/
lemma sum_odd_eq {k : ℕ} {ε₀ X : ℝ} (hX : 2 ≤ X ^ (1 - ε₀)) :
    ∑ n ∈ oddUpTo X, rp k ε₀ X n = ∑ n ∈ upTo X, rp k ε₀ X n := by
  unfold oddUpTo
  rw [sum_filter_of_ne]
  intro n _ hn
  exact (odd_rep_of_rp_pos hX (lt_of_le_of_ne (rp_nonneg k ε₀ X n) (Ne.symm hn))).1

/-! ## The deduction -/

/-- **Deduction (Cauchy–Schwarz over odd targets).** If, for some `D ≥ 0`,
* (first moment) `Σ_{n ≤ X} r'_k(n) ≥ (1 - o(1)) X L^k`, and
* (second moment) `Σ_{n ≤ X} r'_k(n)² ≤ 2 X L^{2k} (1 + D + o(1))`,
then `#{odd n ≤ X : n ≠ p + (≤ k powers of 2)} ≤ (D/(1+D) + o(1)) · X/2`. -/
theorem uncond_odd_failures (k : ℕ) (ε₀ : ℝ) (hε₀ : ε₀ < 1) (D : ℝ) (hD : 0 ≤ D)
    (h1 : ∀ ε > 0, ∀ᶠ X in atTop,
      (1 - ε) * X * (LL X : ℝ) ^ k ≤ ∑ n ∈ upTo X, rp k ε₀ X n)
    (h2 : ∀ ε > 0, ∀ᶠ X in atTop,
      ∑ n ∈ upTo X, rp k ε₀ X n ^ 2 ≤ 2 * X * (LL X : ℝ) ^ (2 * k) * (1 + D + ε)) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (D / (1 + D) + ε) * (X / 2) := by
  intro ε hε
  set g : ℝ → ℝ := fun η => (1 - η) ^ 2 / (1 + D + η) with hg
  have hcont : ContinuousAt g 0 :=
    ContinuousAt.div ((continuousAt_const.sub continuousAt_id).pow 2)
      (continuousAt_const.add continuousAt_id) (by show 1 + D + 0 ≠ 0; linarith)
  obtain ⟨δ, hδ, hδg⟩ := Metric.continuousAt_iff.1 hcont (ε / 4) (by positivity)
  set η := min (δ / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  have hgη : g 0 - ε / 4 ≤ g η := by
    have := hδg (x := η) (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith [min_le_left (δ / 2) (1 / 2)])
    rw [Real.dist_eq] at this
    linarith [abs_lt.1 this]
  -- `X^{1-ε₀} ≥ 2` eventually
  have hpow : ∀ᶠ X : ℝ in atTop, 2 ≤ X ^ (1 - ε₀) :=
    (tendsto_rpow_atTop (by linarith : 0 < 1 - ε₀)).eventually_ge_atTop 2
  -- `L ≥ 1` eventually
  have hL : ∀ᶠ X : ℝ in atTop, 1 ≤ LL X := by
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX
    have h1 : (1 : ℝ) ≤ Real.logb 2 X := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith)]; simpa using hX
    unfold LL; exact Nat.le_floor (by simpa using h1)
  filter_upwards [h1 η hη0, h2 η hη0, hpow, hL, eventually_ge_atTop (8 / ε),
    eventually_ge_atTop (1 : ℝ)] with X hP hR hX2 hLX hX8 hX1
  have hX0 : 0 < X := by linarith
  set M : ℝ := (LL X : ℝ) ^ k
  have hM1 : (1 : ℝ) ≤ M := one_le_pow₀ (by exact_mod_cast hLX)
  have hM2 : (LL X : ℝ) ^ (2 * k) = M ^ 2 := by rw [pow_mul']
  rw [hM2] at hR
  -- Cauchy–Schwarz over the odd targets
  have hcs := sq_sum_le_card_mul (oddUpTo X) (rp k ε₀ X) (rp_nonneg k ε₀ X)
  rw [sum_odd_eq hX2] at hcs
  set P := ((oddUpTo X).filter fun n => 0 < rp k ε₀ X n).card
  have hsq : ∑ n ∈ oddUpTo X, rp k ε₀ X n ^ 2 ≤ ∑ n ∈ upTo X, rp k ε₀ X n ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)
  have hP' : g η * X ≤ 2 * P := by
    have e1 : ((1 - η) * X * M) ^ 2 ≤ (∑ n ∈ upTo X, rp k ε₀ X n) ^ 2 :=
      pow_le_pow_left₀ (by have : 0 ≤ 1 - η := by linarith
                           positivity) hP 2
    have e2 : (∑ n ∈ upTo X, rp k ε₀ X n) ^ 2 ≤ (P : ℝ) * (2 * X * M ^ 2 * (1 + D + η)) :=
      hcs.trans (mul_le_mul_of_nonneg_left (hsq.trans hR) (Nat.cast_nonneg _))
    have e4 : g η * X * (2 * X * M ^ 2 * (1 + D + η)) = 2 * ((1 - η) * X * M) ^ 2 := by
      simp only [hg]; field_simp
    have hpos : 0 < 2 * X * M ^ 2 * (1 + D + η) := by positivity
    have : g η * X * (2 * X * M ^ 2 * (1 + D + η)) ≤ (2 * P) * (2 * X * M ^ 2 * (1 + D + η)) := by
      rw [e4]; nlinarith
    exact le_of_mul_le_mul_right this hpos
  -- failures ≤ odd targets − represented
  have hsub : (oddUpTo X).filter (fun n => 0 < rp k ε₀ X n) ⊆ (oddUpTo X).filter (fun n => IsRep k n) := by
    intro n hn
    simp only [mem_filter] at hn ⊢
    exact ⟨hn.1, (odd_rep_of_rp_pos hX2 hn.2).2⟩
  have hfail : (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (oddUpTo X).card - P := by
    have e1 := card_filter_add_card_filter_not (s := oddUpTo X) (fun n => IsRep k n)
    have e2 := card_le_card hsub
    have : ((oddUpTo X).filter fun n => ¬ IsRep k n).card ≤ (oddUpTo X).card - P := by omega
    calc (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (((oddUpTo X).card - P : ℕ) : ℝ) := by
          exact_mod_cast this
      _ ≤ (oddUpTo X).card - P := by rw [Nat.cast_sub (by omega)]
  have hcard := card_oddUpTo_le hX0.le
  have hg0 : g 0 = 1 / (1 + D) := by simp [hg]
  have hεX : ε * X ≥ 8 := by rw [ge_iff_le, ← div_le_iff₀' hε]; linarith
  have hgX := mul_le_mul_of_nonneg_right hgη hX0.le
  have e2 : (D / (1 + D) + ε) * (X / 2) = X / 2 - g 0 * X / 2 + ε * X / 2 := by
    rw [hg0]; field_simp; ring
  rw [e2]
  have e3 : (g 0 - ε / 4) * X = g 0 * X - ε * X / 4 := by ring
  have hg0' : g 0 ≤ 1 := by rw [hg0, div_le_one (by linarith)]; linarith
  nlinarith

/-! ## The named inputs and Theorem 8.12 -/

open Erdos10.Variance

/-- **Named input (prime number theorem).** `Σ_{n ≤ X} r'_k(n) ≥ (1 - o(1)) X L^k` (paper:
`Σ_{n ≤ X} r'_k(n) ∼ X L^k`, by the prime number theorem summed over the `L^k` shifts). -/
def FirstMomentInput (k : ℕ) (ε₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, (1 - ε) * X * (LL X : ℝ) ^ k ≤ ∑ n ∈ upTo X, rp k ε₀ X n

/-- The second-moment bound with constant `c`:
`Σ_{n ≤ X} r'_k(n)² ≤ 2 X L^{2k} (1 + Δ_k + c ρ^{2k-2} + o(1))`, `Δ_k` = `DeltaK k`. -/
def SecondMomentBound (k : ℕ) (ε₀ c : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∑ n ∈ upTo X, rp k ε₀ X n ^ 2 ≤
    2 * X * (LL X : ℝ) ^ (2 * k) * (1 + DeltaK k + c * rhoU ^ (2 * k - 2) + ε)

/-- **Named input (Pintz–Ruzsa II, Lemma 9).** J. Pintz, I. Z. Ruzsa, *On Linnik's approximation to
Goldbach's problem, II*, Acta Math. Hungar. 161 (2020), 569–582, Lemma 9 (unconditional):
`Σ_{n ≤ X} r'_k(n)² ≤ 2 X L^{2k} (1 + Δ_k + C₂' ρ^{2k-2} + ε)` for `X ≥ X₀(ε)`, with
`C₂' = 4.0825442` and `ρ = 0.789401` (the large-value constant of Pintz–Ruzsa I, Acta Arith. 109
(2003), §7, Corollary 2). -/
def PRIILemma9 (k : ℕ) (ε₀ : ℝ) : Prop := SecondMomentBound k ε₀ (40825442 / 10000000)

/-- **Named numerical input (caps on `Δ_k`).** `Δ_k ≤ cap_k`: for `k ≥ 5` the values of X3's
certificate (exact head over odd squarefree `q ≤ 32768` plus a large-sieve dyadic tail; recomputed
independently, the referee's caps are at most these for `k = 5, …, 30`); for `k = 2, 3, 4` the
Khalfalah–Pintz values quoted by Johnston–Trudgian (arXiv:2605.17825). -/
def DeltaCap (k : ℕ) (cap : ℝ) : Prop := DeltaK k ≤ cap

/-- **Theorem 8.12, deduction for any constant `c ≥ 0`.** The first-moment input and the
second-moment bound with constant `c` give: the odd failure density at budget `k` is at most
`F(Δ_k, c, k) = (Δ_k + cρ^{2k-2})/(1 + Δ_k + cρ^{2k-2})`. -/
theorem thm_fixed_uncond_of (k : ℕ) (ε₀ : ℝ) (hε₀ : ε₀ < 1) (c : ℝ) (hc : 0 ≤ c)
    (h1 : FirstMomentInput k ε₀) (h2 : SecondMomentBound k ε₀ c) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (uncondF (DeltaK k) c k + ε) * (X / 2) := by
  have hΔ := DeltaK_nonneg k
  have hr := rhoU_pow_nonneg k
  have hD : 0 ≤ DeltaK k + c * rhoU ^ (2 * k - 2) := by positivity
  have h := uncond_odd_failures k ε₀ hε₀ _ hD h1 (fun ε hε => by
    filter_upwards [h2 ε hε] with X hX; linarith)
  have e : uncondF (DeltaK k) c k = (DeltaK k + c * rhoU ^ (2 * k - 2)) /
      (1 + (DeltaK k + c * rhoU ^ (2 * k - 2))) := by unfold uncondF; ring_nf
  rw [e]; exact h

/-- **Theorem 8.12, the column `c = 4.0826` (published Pintz–Ruzsa II only).** -/
theorem thm_fixed_uncond_PR (k : ℕ) (ε₀ : ℝ) (hε₀ : ε₀ < 1)
    (h1 : FirstMomentInput k ε₀) (h2 : PRIILemma9 k ε₀) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤
      (uncondF (DeltaK k) (40826 / 10000) k + ε) * (X / 2) := by
  intro ε hε
  have h := thm_fixed_uncond_of k ε₀ hε₀ _ (by norm_num) h1 h2 ε hε
  have hm := uncondF_mono (Δ := DeltaK k) (Δ' := DeltaK k) k (DeltaK_nonneg k) (by norm_num)
    le_rfl (show (40825442 / 10000000 : ℝ) ≤ 40826 / 10000 by norm_num)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- **Theorem 8.12 at `k = 10`, published inputs only: `≤ 5.4692%`.** -/
theorem thm_fixed_uncond_k10_PR (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : PRIILemma9 10 ε₀) (hcap : DeltaCap 10 (72522426 / 10000000000000)) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (54692 / 1000000 + ε) * (X / 2) := by
  intro ε hε
  have hn := (headline_k10 (DeltaK_nonneg 10) (by unfold DeltaCap at hcap; norm_num at hcap ⊢; linarith)).2
  filter_upwards [thm_fixed_uncond_PR 10 ε₀ hε₀ h1 h2 ε hε, eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`: `≤ 4.4031%`.** The second-moment bound with
`c = 3.25` is `secondMoment_325` (Uncond325.lean), from the circle-method inputs. -/
theorem thm_fixed_uncond_k10_325 (ε₀ : ℝ) (hε₀ : ε₀ < 1) (h1 : FirstMomentInput 10 ε₀)
    (h2 : SecondMomentBound 10 ε₀ (325 / 100)) (hcap : DeltaCap 10 (72522426 / 10000000000000)) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44031 / 1000000 + ε) * (X / 2) := by
  intro ε hε
  have hn := (headline_k10 (DeltaK_nonneg 10) (by unfold DeltaCap at hcap; norm_num at hcap ⊢; linarith)).1
  filter_upwards [thm_fixed_uncond_of 10 ε₀ hε₀ _ (by norm_num) h1 h2 ε hε,
    eventually_ge_atTop (0 : ℝ)] with X hX hX0
  exact hX.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

/-! ## All integers: even `n` reduce to `n - 1` with budget `k - 1` -/

/-- `#{n ≤ X : n ≠ p + (≤ k powers)} ≤ #{odd n ≤ X fail at k} + #{odd n ≤ X fail at k - 1}`. -/
lemma all_le_odd (k : ℕ) (X : ℝ) :
    ((upTo X).filter fun n => ¬ IsRep (k + 1) n).card ≤
      ((oddUpTo X).filter fun n => ¬ IsRep (k + 1) n).card +
        ((oddUpTo X).filter fun n => ¬ IsRep k n).card := by
  have hsplit := card_filter_add_card_filter_not (s := (upTo X).filter fun n => ¬ IsRep (k + 1) n)
    (fun n => Odd n)
  have h1 : ((upTo X).filter fun n => ¬ IsRep (k + 1) n).filter (fun n => Odd n) =
      (oddUpTo X).filter fun n => ¬ IsRep (k + 1) n := by
    ext n; simp only [oddUpTo, mem_filter]; tauto
  have h2 : (((upTo X).filter fun n => ¬ IsRep (k + 1) n).filter (fun n => ¬ Odd n)).card ≤
      ((oddUpTo X).filter fun n => ¬ IsRep k n).card := by
    apply card_le_card_of_injOn (fun n => n - 1)
    · intro n hn
      rw [mem_coe, mem_filter, mem_filter, upTo, mem_Icc] at hn
      obtain ⟨⟨⟨h1n, hnX⟩, hrep⟩, hev⟩ := hn
      have hev' : Even n := Nat.not_odd_iff_even.1 hev
      have hn2 : 2 ≤ n := by obtain ⟨r, hr⟩ := hev'; omega
      rw [mem_coe, oddUpTo, upTo, mem_filter, mem_filter, mem_Icc]
      dsimp only
      refine ⟨⟨⟨by omega, by omega⟩, ?_⟩, fun h => hrep (IsRep.succ (by omega) h)⟩
      obtain ⟨r, hr⟩ := hev'; exact ⟨r - 1, by omega⟩
    · intro a ha b hb hab
      rw [mem_coe, mem_filter, mem_filter, upTo, mem_Icc] at ha hb
      simp only at hab
      have ha2 : 2 ≤ a := by
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.1 ha.2; omega
      have hb2 : 2 ≤ b := by
        obtain ⟨r, hr⟩ := Nat.not_odd_iff_even.1 hb.2; omega
      omega
  rw [h1] at hsplit; omega

/-- **Theorem 8.12, all integers.** If the odd failure densities at budgets `k + 1` and `k` are at
most `β₁`, `β₀` (relative to `X/2`), the failure density among all `n ≤ X` at budget `k + 1` is at
most `(β₁ + β₀)/2`. -/
theorem all_failures_uncond (k : ℕ) (β₁ β₀ : ℝ)
    (h1 : ∀ ε > 0, ∀ᶠ X in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) ≤ (β₁ + ε) * (X / 2))
    (h0 : ∀ ε > 0, ∀ᶠ X in atTop,
      (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤ (β₀ + ε) * (X / 2)) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((upTo X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) ≤ ((β₁ + β₀) / 2 + ε) * X := by
  intro ε hε
  filter_upwards [h1 ε hε, h0 ε hε] with X hX1 hX0
  have := all_le_odd k X
  have h : (((upTo X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) ≤
      (((oddUpTo X).filter fun n => ¬ IsRep (k + 1) n).card : ℝ) +
        (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) := by exact_mod_cast this
  calc _ ≤ _ := h
    _ ≤ (β₁ + ε) * (X / 2) + (β₀ + ε) * (X / 2) := add_le_add hX1 hX0
    _ = ((β₁ + β₀) / 2 + ε) * X := by ring

end Erdos10.Uncond
