import E7.CapR2
import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# E7 / Theorem 10.6 `thm:barriers-tail` (large-order primes cannot finish a cover): finite lemmas

* `Nq_le`: `N_q = #{t ∈ [0,H)^k : Σ2^{t_i} ≡ r_q} ≤ (H+d)^k M_3(q)`, and `≤ H^{k−1}` when `d ≥ H`;
* `kappa_le`: `κ(d) = (8(t^{1/3}+1)²+1)/d² ≤ 73 Y^{−4/3}` for `d ≥ Y ≥ 1` (paper: `≤ 20 d^{−4/3}` for `d ≥ 100`);
* `card_large_le`: `#{q ∣ W : q > Y} ≤ log₂W / log₂Y`;
* `recip_le`: `Σ_{q∈S} 1/q ≤ Σ_{Y₀<p≤Z} 1/p + #S/Z` for a set `S` of primes `> Y₀`.
-/

open Finset BigOperators E7.Korobov E7.Capacity

namespace E7.Tail

/-- `N_q` for an integer residue `r` -/
noncomputable def Nq (q k H : ℕ) (r : ℤ) : ℕ :=
  (univ.filter (fun t : Fin k → Fin H => (q : ℤ) ∣ (∑ i, (2 : ℤ) ^ (t i : ℕ)) - r)).card

lemma Nq_eq (q k H : ℕ) (r : ℤ) [NeZero q] :
    Nq q k H r = (univ.filter (fun t : Fin k → Fin H => (((∑ i, 2 ^ (t i : ℕ) : ℕ)) : ZMod q) = (r : ZMod q))).card := by
  unfold Nq; congr 1; ext t
  simp only [mem_filter, mem_univ, true_and]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast
  constructor
  · intro h; linear_combination h
  · intro h; rw [h, sub_self]

/-- `N_q ≤ (H+d)^k M_3(q)` -/
lemma Nq_le (q k H : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hk : 3 ≤ k) (r : ℤ) :
    (Nq q k H r : ℝ) ≤ ((H : ℝ) + ordT q) ^ k * M q 3 := by
  rw [Nq_eq]
  refine (E7.CapCrit.tuples_le hq2 k H _).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (conv_le_M q k _).trans (capacity_a q k (hq.out.odd_of_ne_two hq2) hk)

/-- `N_q ≤ H^{k−1}` when `d ≥ H` -/
lemma Nq_le_large (q k H : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) (hk : 1 ≤ k) (hdH : H ≤ ordT q) (r : ℤ) :
    Nq q k H r ≤ H ^ (k - 1) := by
  rw [Nq_eq]; exact E7.CapCrit.tuples_large hq2 k H hk hdH _

/-- `κ(d) = (8(t^{1/3}+1)²+1)/d² ≤ 73 Y^{−4/3}` for `d ≥ Y ≥ 1` (`t ≤ 2d`) -/
lemma kappa_le (q : ℕ) (Y : ℝ) (hY : 1 ≤ Y) (hdY : Y ≤ ordT q) :
    (8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 + 1) / (ordT q : ℝ) ^ 2 ≤ 73 * (Y ^ (1 / 3 : ℝ)) ^ (-4 : ℤ) := by
  have ht : (tq q : ℝ) ≤ 2 * (ordT q : ℝ) := by
    have h0 : (0:ℝ) ≤ (ordT q : ℝ) := Nat.cast_nonneg _
    unfold tq; split_ifs
    · linarith
    · push_cast; linarith
  set d : ℝ := (ordT q : ℝ)
  have hd1 : 1 ≤ d := le_trans hY hdY
  have hd0 : 0 < d := by linarith
  set u := (tq q : ℝ) ^ (1 / 3 : ℝ)
  set v := d ^ (1 / 3 : ℝ)
  have hv1 : 1 ≤ v := Real.one_le_rpow hd1 (by norm_num)
  have hv3 : v ^ 3 = d := by
    simp only [v]; rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; norm_num
  have hu : u ≤ 2 * v := by
    have h1 : u ≤ (2 * d) ^ (1 / 3 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) ht (by norm_num)
    have h2 : (2 * d) ^ (1 / 3 : ℝ) ≤ 2 * v := by
      rw [Real.mul_rpow (by norm_num) hd0.le]
      have : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      nlinarith [Real.rpow_nonneg hd0.le (1 / 3 : ℝ)]
    linarith
  have hu0 : 0 ≤ u := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hnum : 8 * (u + 1) ^ 2 + 1 ≤ 73 * v ^ 2 := by
    have h1 : u + 1 ≤ 3 * v := by linarith
    have h2 : (u + 1) ^ 2 ≤ (3 * v) ^ 2 := pow_le_pow_left₀ (by linarith) h1 2
    nlinarith
  set w := Y ^ (1 / 3 : ℝ)
  have hw1 : 1 ≤ w := Real.one_le_rpow hY (by norm_num)
  have hwv : w ≤ v := Real.rpow_le_rpow (by linarith) hdY (by norm_num)
  rw [div_le_iff₀ (by positivity), zpow_neg, ← hv3]
  have e : (w ^ (4 : ℤ))⁻¹ * (v ^ 3) ^ 2 = v ^ 6 / w ^ 4 := by
    rw [zpow_ofNat]; field_simp
  rw [mul_assoc, e]
  have : v ^ 2 ≤ v ^ 6 / w ^ 4 := by
    rw [le_div_iff₀ (by positivity)]
    have : w ^ 4 ≤ v ^ 4 := pow_le_pow_left₀ (by linarith) hwv 4
    nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ v) 2]
  nlinarith

/-- `#{q ∣ W : q > Y} · log₂ Y ≤ log₂ W` -/
lemma card_large_le (W : ℕ) (Y : ℝ) (hW : W ≠ 0) (hY : 1 < Y) :
    ((W.primeFactors.filter (fun q : ℕ => Y < (q : ℝ))).card : ℝ) * Real.logb 2 Y ≤ Real.logb 2 W := by
  set S := W.primeFactors.filter (fun q : ℕ => Y < (q : ℝ))
  have hprod : ((∏ q ∈ S, q : ℕ) : ℝ) ≤ W := by
    have : ∏ q ∈ S, q ≤ W := le_trans (Finset.prod_le_prod_of_subset_of_one_le' (filter_subset _ _)
      (fun q hq _ => (Nat.prime_of_mem_primeFactors hq).one_le))
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hW) (Nat.prod_primeFactors_dvd W))
    exact_mod_cast this
  have hY0 : 0 < Y := by linarith
  have h1 : Y ^ S.card ≤ ((∏ q ∈ S, q : ℕ) : ℝ) := by
    push_cast
    rw [← prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => hY0.le) (fun q hq => (mem_filter.mp hq).2.le)
  have h2 : Real.logb 2 (Y ^ S.card) ≤ Real.logb 2 W :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) (h1.trans hprod)
  rwa [Real.logb_pow] at h2

/-- a set of primes `> Y₀`: `Σ 1/q ≤ Σ_{Y₀<p≤Z} 1/p + #S/Z` -/
lemma recip_le (S : Finset ℕ) (Y₀ Z : ℕ) (hS : ∀ q ∈ S, q.Prime ∧ Y₀ < q) (hZ : 0 < Z) :
    ∑ q ∈ S, (1 : ℝ) / q ≤
      ∑ p ∈ (Nat.primesLE Z).filter (fun p => Y₀ < p), (1 : ℝ) / p + S.card / Z := by
  rw [← sum_filter_add_sum_filter_not S (fun q => q ≤ Z)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg
    · intro q hq
      simp only [mem_filter] at hq ⊢
      exact ⟨Nat.mem_primesLE.mpr ⟨hq.2, (hS q hq.1).1⟩, (hS q hq.1).2⟩
    · intro _ _ _; positivity
  · have hZr : (0:ℝ) < Z := by exact_mod_cast hZ
    calc ∑ q ∈ S.filter (fun q => ¬ q ≤ Z), (1 : ℝ) / q ≤ ∑ _q ∈ S.filter (fun q => ¬ q ≤ Z), (1 : ℝ) / Z := by
          apply sum_le_sum; intro q hq
          simp only [mem_filter, not_le] at hq
          exact one_div_le_one_div_of_le hZr (by exact_mod_cast hq.2.le)
      _ = (S.filter (fun q => ¬ q ≤ Z)).card / Z := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ S.card / Z := by
          apply div_le_div_of_nonneg_right _ hZr.le
          exact_mod_cast card_filter_le _ _

/-- a prime `q` with `d_q ≥ Y` exceeds `Y` -/
lemma prime_gt_ord (q : ℕ) [hq : Fact q.Prime] (hq2 : q ≠ 2) : ordT q < q := by
  have hdvd : ordT q ∣ q - 1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero' hq2)
  have := Nat.le_of_dvd (by have := hq.out.two_le; omega) hdvd
  have := hq.out.two_le
  omega

end E7.Tail
