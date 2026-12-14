import E7.MaskIn2

/-!
# E7 / masked primes, inputs clause (3): bounded differences

* `bF_update`: flipping a centre changes `b(p)` only for the `p` it can delete;
* `nhit x S i`: the number of `p ∈ S` centre `i` can delete; `nhit_le`: `≤ |B_r|`;
* `bdd_lin`: `|ΔG| ≤ A e^{w/2} nhit` for `G = Σ_{p∈S} a_p (b(p) − 1)`, `|a_p| ≤ A`;
* `Bm_le_BX`: `|B_r| ≤ BX x = (8 x log₂ x)^{5/32}` for the relevant masks;
* `sum_c_sq`: `Σ_i (A e^{w/2} nhit_i)² ≤ A² e^w BX² (log₂ x + 1) |S|`.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal

namespace E7.Mask

lemma delF_update (x p : ℕ) (y : Ix x → Bool) (i : Ix x) (b : Bool) (h : ¬ hits x p i) :
    delF x (Function.update y i b) p ↔ delF x y p := by
  rw [delF_iff, delF_iff]
  constructor
  · rintro ⟨j, hj, hy⟩
    have hji : j ≠ i := by rintro rfl; exact h hj
    exact ⟨j, hj, by rwa [Function.update_of_ne hji] at hy⟩
  · rintro ⟨j, hj, hy⟩
    have hji : j ≠ i := by rintro rfl; exact h hj
    exact ⟨j, hj, by rwa [Function.update_of_ne hji]⟩

lemma bF_update (w : ℝ) (x p : ℕ) (y : Ix x → Bool) (i : Ix x) (b : Bool) (h : ¬ hits x p i) :
    bF w x (Function.update y i b) p = bF w x y p := by
  classical
  unfold bF; simp only [delF_update x p y i b h]

open Classical in
/-- the number of `p ∈ S` that centre `i` can delete -/
noncomputable def nhit (x : ℕ) (S : Finset ℕ) (i : Ix x) : ℕ := (S.filter (fun p => hits x p i)).card

theorem nhit_le (x : ℕ) (S : Finset ℕ) (i : Ix x) : nhit x S i ≤ Bm i.1.1 := by
  classical
  unfold nhit Bm
  apply card_le_card_of_injOn (fun p : ℕ => ((p : ZMod (Nm i.1.1)) - i.2))
  · intro p hp; rw [mem_coe, mem_filter] at hp; exact hp.2.2
  · intro p hp p' hp' h
    rw [mem_coe, mem_filter] at hp hp'
    have h1 := hp.2.1.2.2.2
    have h2 := hp'.2.1.2.2.2
    simp only [sub_left_inj] at h
    exact cast_inj_lt h1 h2 h

open Classical in
/-- **bounded differences** for linear forms in the weights -/
theorem bdd_lin (w : ℝ) (hw : 0 ≤ w) (x : ℕ) (S : Finset ℕ) (a : ℕ → ℝ) (A : ℝ)
    (hA : ∀ p ∈ S, |a p| ≤ A) (y : Ix x → Bool) (i : Ix x) (b : Bool) :
    |∑ p ∈ S, a p * (bF w x (Function.update y i b) p - 1) - ∑ p ∈ S, a p * (bF w x y p - 1)| ≤
      A * Real.exp (w / 2) * nhit x S i := by
  rw [← sum_sub_distrib]
  have e : ∀ p ∈ S, a p * (bF w x (Function.update y i b) p - 1) - a p * (bF w x y p - 1) =
      if hits x p i then a p * (bF w x (Function.update y i b) p - bF w x y p) else 0 := by
    intro p _
    split_ifs with h
    · ring
    · rw [bF_update w x p y i b h]; ring
  rw [sum_congr rfl e, ← sum_filter]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : ∀ p ∈ S.filter (fun p => hits x p i),
      |a p * (bF w x (Function.update y i b) p - bF w x y p)| ≤ A * Real.exp (w / 2) := by
    intro p hp
    rw [mem_filter] at hp
    rw [abs_mul]
    have h1 := bF_nonneg w x (Function.update y i b) p
    have h2 := bF_le w hw x (Function.update y i b) p
    have h3 := bF_nonneg w x y p
    have h4 := bF_le w hw x y p
    have h5 : |bF w x (Function.update y i b) p - bF w x y p| ≤ Real.exp (w / 2) := by
      rw [abs_le]; constructor <;> linarith
    exact mul_le_mul (hA p hp.1) h5 (abs_nonneg _) ((abs_nonneg _).trans (hA p hp.1))
  refine (sum_le_sum hb).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul]; unfold nhit; ring

/-- the ball-size bound at scale `x` -/
noncomputable def BX (x : ℕ) : ℝ := ((8 * x * Nat.log 2 x : ℕ) : ℝ) ^ (5 / 32 : ℝ)

theorem Bm_le_BX (x : ℕ) (m : ℕ × ℕ) (hm : m ∈ Fx x) : (Bm m : ℝ) ≤ BX x := by
  obtain ⟨hk, hj, hx⟩ := Fx_band x hm
  obtain ⟨k, j⟩ := m
  simp only at hk hj hx
  -- `|B_r| ≤ 2^{10 ⌊L/64⌋}`
  have h1 : Bm (k, j) ≤ 2 ^ (10 * (Lm (k, j) / 64)) :=
    (card_le_card (B_mono _ _ (rad_le _ _))).trans (card_B_R _ _)
  -- `N ≤ 8 x log₂ x`
  have hx0 : x ≠ 0 := by
    rw [Nm_div_eq k j hj] at hx; exact (lt_of_lt_of_le (Nat.two_pow_pos _) hx).ne'
  have h2k : 2 ^ k ≤ Nat.log 2 x := by
    rw [Nat.le_log_iff_pow_le (by norm_num) hx0]
    rw [Nm_div_eq k j hj] at hx
    exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) hx
  have hN : Nm (k, j) ≤ 8 * x * Nat.log 2 x := by
    have hdvd : 2 ^ (k + 3) ∣ Nm (k, j) := by
      unfold Nm; apply pow_dvd_pow; rw [Lm_eq]
      have : k + 3 ≤ (k + 3) * j := Nat.le_mul_of_pos_right _ hj
      exact this.trans (Nat.le_add_left _ _)
    have e := Nat.div_mul_cancel hdvd
    have h8 : 2 ^ (k + 3) = 8 * 2 ^ k := by rw [pow_add]; ring
    calc Nm (k, j) = Nm (k, j) / 2 ^ (k + 3) * 2 ^ (k + 3) := e.symm
      _ ≤ x * (8 * 2 ^ k) := by rw [← h8]; exact Nat.mul_le_mul_right _ hx
      _ ≤ x * (8 * Nat.log 2 x) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2k)
      _ = 8 * x * Nat.log 2 x := by ring
  have h1r : (Bm (k, j) : ℝ) ≤ (2 : ℝ) ^ ((10 * (Lm (k, j) / 64) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]; exact_mod_cast h1
  have h2r : (2 : ℝ) ^ ((10 * (Lm (k, j) / 64) : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((Lm (k, j) : ℝ) * (5 / 32)) := by
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have : ((Lm (k, j) / 64 : ℕ) : ℝ) ≤ (Lm (k, j) : ℝ) / 64 := Nat.cast_div_le
    push_cast; linarith
  have h3r : (2 : ℝ) ^ ((Lm (k, j) : ℝ) * (5 / 32)) = ((Nm (k, j) : ℕ) : ℝ) ^ (5 / 32 : ℝ) := by
    unfold Nm; rw [Real.rpow_mul (by norm_num)]; push_cast; rw [Real.rpow_natCast]
  have h4r : ((Nm (k, j) : ℕ) : ℝ) ^ (5 / 32 : ℝ) ≤ BX x := by
    unfold BX; apply Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN) (by norm_num)
  linarith

/-- at most `log₂ x + 1` relevant masks can delete a given `p` -/
theorem card_bands (x p : ℕ) [DecidablePred (fun m => inBand m p)] :
    ((Fx x).filter (fun m => inBand m p)).card ≤ Nat.log 2 x + 1 := by
  calc ((Fx x).filter (fun m => inBand m p)).card ≤ (range (Nat.log 2 x + 1)).card := by
        apply card_le_card_of_injOn (fun m => m.1)
        · intro m hm
          rw [mem_coe, mem_filter] at hm
          unfold Fx at hm; simp only [mem_filter, mem_product] at hm
          exact hm.1.1.1
        · intro m hm m' hm' h
          rw [mem_coe, mem_filter] at hm hm'
          obtain ⟨k, j⟩ := m; obtain ⟨k', j'⟩ := m'
          simp only at h; subst h
          rw [band_unique k j j' p hm.2 hm'.2]
    _ = Nat.log 2 x + 1 := card_range _

open Classical in
theorem card_hits_p (x p : ℕ) :
    ((univ : Finset (Ix x)).filter (fun i => hits x p i)).card =
      ∑ m : Fx x, (if inBand m.1 p then Bm m.1 else 0) := by
  rw [card_filter, Fintype.sum_sigma]
  apply sum_congr rfl; intro m _
  unfold hits
  by_cases hb : inBand m.1 p
  · simp only [hb, true_and, if_true]; rw [← card_filter, card_hits]
  · simp [hb]

open Classical in
theorem sum_nhit (x : ℕ) (S : Finset ℕ) :
    ∑ i : Ix x, (nhit x S i : ℝ) ≤ S.card * (Nat.log 2 x + 1) * BX x := by
  have e : ∑ i : Ix x, (nhit x S i : ℝ) = ∑ p ∈ S, (((univ : Finset (Ix x)).filter (fun i => hits x p i)).card : ℝ) := by
    unfold nhit
    simp_rw [card_filter]; push_cast
    rw [sum_comm]
  rw [e]
  have hBX0 : 0 ≤ BX x := by unfold BX; positivity
  have hp : ∀ p ∈ S, (((univ : Finset (Ix x)).filter (fun i => hits x p i)).card : ℝ) ≤ (Nat.log 2 x + 1) * BX x := by
    intro p _
    rw [card_hits_p]; push_cast
    calc ∑ m : Fx x, (if inBand m.1 p then (Bm m.1 : ℝ) else 0)
        ≤ ∑ m : Fx x, (if inBand m.1 p then BX x else 0) := by
          apply sum_le_sum; intro m _
          split_ifs
          · exact Bm_le_BX x m.1 m.2
          · exact le_rfl
      _ = ((Fx x).filter (fun m => inBand m p)).card * BX x := by
          rw [Finset.sum_coe_sort (Fx x) (fun m => if inBand m p then BX x else 0), ← sum_filter, sum_const,
            nsmul_eq_mul]
      _ ≤ (Nat.log 2 x + 1) * BX x := by
          apply mul_le_mul_of_nonneg_right _ hBX0
          exact_mod_cast card_bands x p
  calc ∑ p ∈ S, (((univ : Finset (Ix x)).filter (fun i => hits x p i)).card : ℝ)
      ≤ ∑ _p ∈ S, (Nat.log 2 x + 1) * BX x := sum_le_sum hp
    _ = S.card * (Nat.log 2 x + 1) * BX x := by rw [sum_const, nsmul_eq_mul]; ring

/-- **the variance proxy** -/
theorem sum_c_sq (w : ℝ) (x : ℕ) (S : Finset ℕ) (A : ℝ) (hA : 0 ≤ A) :
    ∑ i : Ix x, (A * Real.exp (w / 2) * nhit x S i) ^ 2 ≤
      A ^ 2 * Real.exp w * BX x ^ 2 * (Nat.log 2 x + 1) * S.card := by
  have hBX0 : 0 ≤ BX x := by unfold BX; positivity
  have hle : ∀ i : Ix x, (nhit x S i : ℝ) ≤ BX x := fun i =>
    le_trans (by exact_mod_cast nhit_le x S i) (Bm_le_BX x i.1.1 i.1.2)
  have e : ∀ i : Ix x, (A * Real.exp (w / 2) * nhit x S i) ^ 2 = A ^ 2 * Real.exp w * ((nhit x S i : ℝ) * nhit x S i) := by
    intro i
    rw [show Real.exp w = Real.exp (w / 2) ^ 2 by rw [← Real.exp_nat_mul]; norm_num; ring_nf]
    ring
  simp_rw [e]
  rw [← mul_sum]
  have h2 : ∑ i : Ix x, (nhit x S i : ℝ) * nhit x S i ≤ BX x * ∑ i : Ix x, (nhit x S i : ℝ) := by
    rw [mul_sum]; apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (hle i) (Nat.cast_nonneg _)
  have h3 := sum_nhit x S
  have hc : 0 ≤ A ^ 2 * Real.exp w := by positivity
  calc A ^ 2 * Real.exp w * ∑ i : Ix x, (nhit x S i : ℝ) * nhit x S i
      ≤ A ^ 2 * Real.exp w * (BX x * (S.card * (Nat.log 2 x + 1) * BX x)) :=
        mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_left h3 hBX0)) hc
    _ = A ^ 2 * Real.exp w * BX x ^ 2 * (Nat.log 2 x + 1) * S.card := by ring

end E7.Mask
