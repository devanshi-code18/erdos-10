import E5.CarryMarkovSource

/-!
# Word masses of the input chain

* `sum_range_two_pow_succ`: `Σ_{w < 2^(r+1)} f w = Σ_{x : Fin 2} Σ_{w' < 2^r} f (x + 2 w')`.
* `pm_pos`, `sum_pm`: `pm S s r` is a probability mass on `range (2^r)`.
* `surp_iter`: `Σ_w pm(s,r,w) φ(a − log pm(s,r,w)/G) = (inChain S).iter (surpReward S) r φ a s`.
-/

namespace E5.Carry.Markov

open Finset Real

noncomputable section

variable {d : ℕ}

lemma sum_range_two_mul (f : ℕ → ℝ) (n : ℕ) :
    ∑ w ∈ range (2 * n), f w = ∑ w ∈ range n, (f (2 * w) + f (2 * w + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma sum_range_two_pow_succ (f : ℕ → ℝ) (r : ℕ) :
    ∑ w ∈ range (2 ^ (r + 1)), f w = ∑ x : Fin 2, ∑ w ∈ range (2 ^ r), f (x + 2 * w) := by
  rw [pow_succ, mul_comm, sum_range_two_mul, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.val_zero, Fin.val_one, zero_add]
  ring_nf

lemma pm_succ_split (S : BinarySource d) (s r w : ℕ) (x : Fin 2) :
    pm S s (r + 1) (x + 2 * w) = emit S.probOne s x * pm S (nextReg d s x) r w := by
  have h1 : ((x : ℕ) + 2 * w) % 2 = x := by omega
  have h2 : ((x : ℕ) + 2 * w) / 2 = w := by omega
  rw [pm, h1, h2]

lemma pm_pos (S : BinarySource d) (r : ℕ) : ∀ (s w : ℕ), s < 2 ^ d → 0 < pm S s r w := by
  induction r with
  | zero => intro s w _; simp [pm]
  | succ r ih =>
    intro s w hs
    rw [pm]
    exact mul_pos (emit_pos S hs _) (ih _ _ (nextReg_lt d s _))

lemma pm_nonneg (S : BinarySource d) (r : ℕ) (s w : ℕ) (hs : s < 2 ^ d) : 0 ≤ pm S s r w :=
  (pm_pos S r s w hs).le

lemma sum_pm (S : BinarySource d) (r : ℕ) : ∀ s : ℕ, s < 2 ^ d → ∑ w ∈ range (2 ^ r), pm S s r w = 1 := by
  induction r with
  | zero => intro s _; simp [pm]
  | succ r ih =>
    intro s hs
    rw [sum_range_two_pow_succ]
    simp_rw [pm_succ_split, ← Finset.mul_sum]
    simp_rw [ih _ (nextReg_lt d s _), mul_one]
    exact sum_emit _ _

/-- **Surprisal identity.** -/
theorem surp_iter (S : BinarySource d) (φ : ℝ → ℝ) (r : ℕ) : ∀ (a : ℝ) (s : Fin (2 ^ d)),
    ∑ w ∈ range (2 ^ r), pm S s r w * φ (a - Real.log (pm S s r w) / surpScale S) =
      (inChain S).iter (surpReward S) r (fun x _ => φ x) a s := by
  induction r with
  | zero => intro a s; simp [pm, LChain.iter]
  | succ r ih =>
    intro a s
    rw [sum_range_two_pow_succ, LChain.iter_succ]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp_rw [pm_succ_split]
    have hG := surpScale_pos S
    have he := emit_pos S s.2 x
    rw [← ih (a + surpReward S s x) ((inChain S).next s x), Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hp := pm_pos S r (nextReg d s x) w (nextReg_lt d s x)
    rw [Real.log_mul he.ne' hp.ne']
    have e1 : a - (Real.log (emit S.probOne s x) + Real.log (pm S (nextReg d s x) r w)) / surpScale S =
        a + surpReward S s x - Real.log (pm S (nextReg d s x) r w) / surpScale S := by
      unfold surpReward; field_simp; ring
    rw [e1, mul_assoc]
    rfl

end

end E5.Carry.Markov
