import E5.CarryMarkovFinite
import E5.CarryMarkovInterface
import E4.Weight

/-!
# The input and pair-plus-carry chains of a `BinarySource`

* `inChain S`: states `Fin (2^d)` (the last `d` bits), labels `Fin 2` (the next bit).
* `jChain S`: states `Fin (2^d) × Fin (2^d) × Fin 2` (both registers and the carry out of the
  current position), labels `Fin 2 × Fin 2` (the next bit pair); output bit `(x + y + c) % 2`.
* `pm S s r w`: probability that the source started at register `s` emits the `r` bits of `w`
  (least significant first).
-/

namespace E5.Carry.Markov

open Finset Real

noncomputable section

variable {d : ℕ}

/-- next register -/
def nextReg (d s x : ℕ) : ℕ := (2 * s + x) % 2 ^ d

lemma nextReg_lt (d s x : ℕ) : nextReg d s x < 2 ^ d := Nat.mod_lt _ (by positivity)

lemma emit_nonneg (S : BinarySource d) {s : ℕ} (hs : s < 2 ^ d) (b : ℕ) : 0 ≤ emit S.probOne s b := by
  have h := S.prob_open s (Finset.mem_range.2 hs)
  unfold emit; split_ifs <;> linarith

lemma emit_pos (S : BinarySource d) {s : ℕ} (hs : s < 2 ^ d) (b : ℕ) : 0 < emit S.probOne s b := by
  have h := S.prob_open s (Finset.mem_range.2 hs)
  unfold emit; split_ifs <;> linarith

lemma emit_le_one (S : BinarySource d) {s : ℕ} (hs : s < 2 ^ d) (b : ℕ) : emit S.probOne s b ≤ 1 := by
  have h := S.prob_open s (Finset.mem_range.2 hs)
  unfold emit; split_ifs <;> linarith

lemma sum_emit (a : ℕ → ℝ) (s : ℕ) : ∑ x : Fin 2, emit a s x = 1 := by
  simp [Fin.sum_univ_two, emit]

/-- The input chain. -/
def inChain (S : BinarySource d) : LChain (Fin (2 ^ d)) (Fin 2) where
  p s x := emit S.probOne s x
  next s x := ⟨nextReg d s x, nextReg_lt d s x⟩
  nonneg s x := emit_nonneg S s.2 x
  row_sum s := sum_emit S.probOne s

/-- The pair-plus-carry chain. -/
def jChain (S : BinarySource d) : LChain (Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) (Fin 2 × Fin 2) where
  p q xy := emit S.probOne q.1 xy.1 * emit S.probOne q.2.1 xy.2
  next q xy := (⟨nextReg d q.1 xy.1, nextReg_lt d _ _⟩, ⟨nextReg d q.2.1 xy.2, nextReg_lt d _ _⟩,
    ⟨((xy.1 : ℕ) + xy.2 + q.2.2) / 2, by omega⟩)
  nonneg q xy := mul_nonneg (emit_nonneg S q.1.2 _) (emit_nonneg S q.2.1.2 _)
  row_sum q := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_emit, mul_one]
    exact sum_emit _ _

/-- output-bit reward -/
def outReward (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) (xy : Fin 2 × Fin 2) : ℝ :=
  (((xy.1 : ℕ) + xy.2 + q.2.2) % 2 : ℕ)

/-- surprisal scale: `1 + max_s max(−log a_s, −log(1 − a_s))` -/
def surpScale (S : BinarySource d) : ℝ :=
  1 + ∑ s : Fin (2 ^ d), (-Real.log (S.probOne s) - Real.log (1 - S.probOne s))

/-- normalized surprisal reward -/
def surpReward (S : BinarySource d) (s : Fin (2 ^ d)) (x : Fin 2) : ℝ :=
  -Real.log (emit S.probOne s x) / surpScale S

lemma neg_log_nonneg_of_le_one {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : 0 ≤ -Real.log u := by
  have := Real.log_nonpos h0.le h1; linarith

lemma surpScale_ge (S : BinarySource d) (s : Fin (2 ^ d)) (x : Fin 2) :
    -Real.log (emit S.probOne s x) + 1 ≤ surpScale S := by
  have hterm : ∀ t : Fin (2 ^ d), 0 ≤ -Real.log (S.probOne t) - Real.log (1 - S.probOne t) := by
    intro t
    have h := S.prob_open t (Finset.mem_range.2 t.2)
    have h1 := neg_log_nonneg_of_le_one h.1 h.2.le
    have h2 := neg_log_nonneg_of_le_one (by linarith : 0 < 1 - S.probOne t) (by linarith)
    linarith
  have hs := Finset.single_le_sum (fun t _ => hterm t) (Finset.mem_univ s)
  have h := S.prob_open s (Finset.mem_range.2 s.2)
  have h1 := neg_log_nonneg_of_le_one h.1 h.2.le
  have h2 := neg_log_nonneg_of_le_one (by linarith : 0 < 1 - S.probOne s) (by linarith)
  have : -Real.log (emit S.probOne s x) ≤ -Real.log (S.probOne s) - Real.log (1 - S.probOne s) := by
    unfold emit; split_ifs <;> linarith
  unfold surpScale; linarith

lemma surpScale_pos (S : BinarySource d) : 0 < surpScale S := by
  have h := surpScale_ge S ⟨0, by positivity⟩ 0
  have h1 := neg_log_nonneg_of_le_one (emit_pos S (show (0 : ℕ) < 2 ^ d by positivity) 0)
    (emit_le_one S (show (0 : ℕ) < 2 ^ d by positivity) 0)
  simp only [Fin.val_zero] at h h1
  linarith

lemma surpReward_unit (S : BinarySource d) : LChain.UnitReward (surpReward S) := by
  intro s x
  have hG := surpScale_pos S
  have h1 := neg_log_nonneg_of_le_one (emit_pos S s.2 x) (emit_le_one S s.2 x)
  have h2 := surpScale_ge S s x
  refine ⟨div_nonneg h1 hG.le, ?_⟩
  unfold surpReward; rw [div_le_one hG]; linarith

lemma outReward_unit : LChain.UnitReward (outReward (d := d)) := by
  intro q xy
  unfold outReward
  have : (((xy.1 : ℕ) + xy.2 + q.2.2) % 2) < 2 := Nat.mod_lt _ (by norm_num)
  constructor
  · positivity
  · have : (((xy.1 : ℕ) + xy.2 + q.2.2) % 2 : ℕ) ≤ 1 := by omega
    exact_mod_cast this

/-- Path mass of the `r` bits of `w` (least significant first) from register `s`. -/
def pm (S : BinarySource d) : ℕ → ℕ → ℕ → ℝ
  | _, 0, _ => 1
  | s, r + 1, w => emit S.probOne s (w % 2) * pm S (nextReg d s (w % 2)) r (w / 2)

end

end E5.Carry.Markov
