import E2.WG9

/-!
# Proposition 6.16(ii), part 10: high conductors and the ball sum over residues

`high_cond`: if `χ` is not `2^j`-periodic (`2 ≤ j ≤ K`), its conductor `2^J` has `J > j`, and
`|ball_sum χ n β| ≤ C 2^{K H2(β)} 2^{−(j/2) b}`.
`ball_sum_zmod`: `Σ_{x : ZMod 2^K, wt((n − x).val) ≤ βK} χ(x) = ball_sum χ n β`. Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks Erdos10.E2.Weight

variable {K : ℕ}

/-- The constant of the ball bound. -/
noncomputable def Cb (δ β : ℝ) : ℝ :=
  (Real.exp (2 * (β * (1 - β))) + 9 * (2 : ℝ) ^ (D2 δ β)) / (1 - β / (1 - β))

/-- The exponent `b = min(D2(δ‖β), β(1−β)(1 − (1+2δ)^{−1/2})/ln 2)`. -/
noncomputable def bexp (δ β : ℝ) : ℝ :=
  min (D2 δ β) (β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) / Real.log 2)

theorem bexp_nonneg (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) : 0 ≤ bexp δ β := by
  have hβ0 : 0 < β := lt_trans hδ hδβ
  apply le_min (D2_pos δ β hδ (by linarith) hβ0 (by linarith) hδβ.ne).le
  apply div_nonneg _ log2_pos.le
  apply mul_nonneg (by nlinarith)
  have hsq : 1 ≤ Real.sqrt (1 + 2 * δ) := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have : 1 / Real.sqrt (1 + 2 * δ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hsq
  linarith

theorem high_cond (χ : DirichletCharacter ℂ (2 ^ K)) (n j : ℕ) (hj : 2 ≤ j) (hjK : j ≤ K)
    (hχ : ¬ Per χ j) (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) :
    ‖ball_sum χ n β‖ ≤ Cb δ β * (2 : ℝ) ^ (K * H2 β) * (2 : ℝ) ^ (-((j : ℝ) / 2 * bexp δ β)) := by
  have hK : 1 ≤ K := by omega
  have hex : ∃ J, Per χ J := ⟨K, per_K χ⟩
  classical
  set J := Nat.find hex with hJdef
  have hJ : Per χ J := Nat.find_spec hex
  have hJK : J ≤ K := Nat.find_min' hex (per_K χ)
  have hjJ : j < J := by
    by_contra h; push Not at h; exact hχ (per_mono χ h hJ)
  have hJ' : ¬ Per χ (J - 1) := Nat.find_min hex (by omega)
  set s := J / 2
  set r := J - J / 2
  have hrs : r + s = J := by omega
  obtain ⟨k, _, hk⟩ := add_char χ r s (by rw [hrs]; exact hJ) (by omega)
  have hkodd := k_odd χ hK r s k (by omega) (by omega) (by rw [hrs]; exact hJ') (by rw [hrs]; exact hJ) hk
  have hb := ball_sum_bound χ hK n r s k (by omega) (by omega) (by omega) (by omega) (by rw [hrs]; exact hJ)
    hk hkodd δ β hδ hδβ hβ
  refine hb.trans ?_
  unfold Cb bexp
  apply mul_le_mul_of_nonneg_left _ (by
    have hβ0 : 0 < β := lt_trans hδ hδβ
    have h1β : 0 < 1 - β := by linarith
    have hy1 : β / (1 - β) < 1 := by rw [div_lt_one h1β]; linarith
    apply mul_nonneg (div_nonneg (by positivity) (by linarith)) (by positivity))
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hb0 := bexp_nonneg δ β hδ hδβ hβ
  unfold bexp at hb0
  have : (j : ℝ) / 2 ≤ (s : ℝ) := by
    have h1 : (j : ℝ) + 1 ≤ J := by exact_mod_cast hjJ
    have h2 : (J : ℝ) ≤ 2 * s + 1 := by exact_mod_cast (show J ≤ 2 * s + 1 by omega)
    linarith
  nlinarith

/-- The ball sum as a sum over residues. -/
theorem ball_sum_zmod (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (β : ℝ) :
    ∑ x ∈ (univ : Finset (ZMod (2 ^ K))).filter (fun x => (wt ((n : ZMod (2 ^ K)) - x).val : ℝ) ≤ β * K), χ x =
      ball_sum χ n β := by
  have : NeZero (2 ^ K) := ⟨by positivity⟩
  unfold ball_sum
  -- substitute `x = n − t`
  rw [show ((univ : Finset (ZMod (2 ^ K))).filter (fun x => (wt ((n : ZMod (2 ^ K)) - x).val : ℝ) ≤ β * K)) =
      ((univ : Finset (ZMod (2 ^ K))).filter (fun t => (wt t.val : ℝ) ≤ β * K)).image (fun t => (n : ZMod (2 ^ K)) - t) by
    ext x; simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro h; exact ⟨(n : ZMod (2 ^ K)) - x, h, by ring⟩
    · rintro ⟨t, ht, rfl⟩; simpa using ht]
  rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
  -- `ZMod (2^K)` as `range (2^K)`
  symm
  apply Finset.sum_nbij' (fun t : ℕ => (t : ZMod (2 ^ K))) (fun t => t.val)
  · intro t ht
    simp only [coe_filter, mem_range, Set.mem_setOf_eq, mem_coe, mem_filter, mem_univ, true_and] at ht ⊢
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht.1]; exact ht.2
  · intro t ht
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_coe, mem_filter, mem_range] at ht ⊢
    exact ⟨ZMod.val_lt t, ht⟩
  · intro t ht
    simp only [mem_filter, mem_range] at ht
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt ht.1]
  · intro t _; simp
  · intro t _; push_cast; ring_nf

end Erdos10.E2.WG
