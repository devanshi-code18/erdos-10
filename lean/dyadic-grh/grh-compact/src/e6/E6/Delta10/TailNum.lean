import E6.Delta10.TailBins

/-!
# The near tail: dyadic blocks `(2^s, 2^{s+1}]`, `16 ≤ s ≤ 80`

Each block is bounded by `bin_deltaTerm` with an explicit block length `b_s` and primorial index `k_s`.
The block data are checked by the kernel (`decide +kernel`). The resulting rational bounds are summed
by native evaluation (`native_decide` in `nearQ_le`, compiled from `D10Core`): `D_K(b)` is evaluated
through the carry table `tab`, whose correctness is the kernel theorem `DK_eq_DKv`.
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-- The odd primes up to `71`. -/
def opL : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71]

def opQ (j : ℕ) : ℕ := opL.getD j 0

lemma op_eq_opQ {j : ℕ} (hj : j < 19) : op j = opQ j := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18⟩ :=
    op_values
  interval_cases j <;> simp [opQ, opL, *]

/-- `R(k)` as a rational number. -/
def RkQ (k : ℕ) : ℚ := ∏ j ∈ range k, ((opQ j : ℚ) / ((opQ j : ℚ) - 1)) ^ 2

lemma Rk_eq {k : ℕ} (hk : k ≤ 19) : Rk k = (RkQ k : ℝ) := by
  unfold Rk RkQ
  push_cast
  refine prod_congr rfl (fun j hj => ?_)
  rw [op_eq_opQ (by have := mem_range.mp hj; omega)]

lemma prod_op_eq {k : ℕ} (hk : k ≤ 19) : ∏ j ∈ range k, op j = ∏ j ∈ range k, opQ j :=
  prod_congr rfl (fun j hj => op_eq_opQ (by have := mem_range.mp hj; omega))

/-- The rational bound for a block (with `π < 3.1416`), given the value `D` of `D_K(b)`. -/
def binQv (K s b k D : ℕ) : ℚ :=
  RkQ k / (4 : ℚ) ^ s * ((4 * (4 : ℚ) ^ s + 31416 / 10000 * ((K * 2 ^ (b - 1) : ℕ) : ℚ)) *
    ((D : ℚ) / (b : ℚ) ^ (2 * K)))

def binQ (K s b k : ℕ) : ℚ := binQv K s b k (DKv K b)

theorem bin_le_binQ (K b s k : ℕ) (hb : 1 ≤ b) (hk19 : k + 1 ≤ 19)
    (hk : 2 ^ (s + 1) < ∏ j ∈ range (k + 1), opQ j) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e ≤ (binQ K s b k : ℝ) := by
  have hk' : 2 ^ (s + 1) < ∏ j ∈ range (k + 1), op j := by rwa [prod_op_eq hk19]
  refine (bin_deltaTerm K b s k (by omega) hk').trans ?_
  unfold binQ binQv
  rw [Rk_eq (by omega), DK_eq_DKv K b hb]
  push_cast
  have e4 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e4]
  have hR : (0 : ℝ) ≤ (RkQ k : ℝ) / (4 : ℝ) ^ s := by
    have := Rk_nonneg k; rw [Rk_eq (by omega)] at this; positivity
  have hD : (0 : ℝ) ≤ (DKv K b : ℝ) / (b : ℝ) ^ (2 * K) := by positivity
  apply mul_le_mul_of_nonneg_left _ hR
  apply mul_le_mul_of_nonneg_right _ hD
  have hpi : π ≤ 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have hN : (0 : ℝ) ≤ (K : ℝ) * 2 ^ (b - 1) := by positivity
  nlinarith

/-! ## The block data and the near-tail sum -/

/-- Block lengths `b_s` for `s = 16 + j`. -/
def bsel : List ℕ := [30, 32, 34, 36, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 60, 62, 64, 66,
  68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94, 96, 98, 100, 102, 103, 105, 107, 109, 111,
  113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 133, 135, 137, 139, 141, 143, 145, 147, 149, 151,
  153, 155]

/-- Primorial indices `k_s` for `s = 16 + j`. -/
def ksel : List ℕ := [5, 6, 6, 6, 6, 6, 7, 7, 7, 7, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 10, 10, 10, 10, 10,
  11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 13, 13, 14, 14, 14, 14, 14, 15, 15, 15,
  15, 15, 15, 16, 16, 16, 16, 16, 16, 17, 17, 17, 17, 17, 17]

/-- The checks on the block data. -/
def nearDataOK : Bool :=
  (List.range 65).all (fun j =>
    decide (1 ≤ bsel.getD j 0) && decide (bsel.getD j 0 ≤ 160) && decide (ksel.getD j 0 + 1 ≤ 19) &&
    decide (2 ^ (16 + j + 1) < ∏ i ∈ range (ksel.getD j 0 + 1), opQ i))

/-- The near-tail total (all `D_K(b)`, `b ≤ 160`, from one pass of the carry table). -/
def nearQ (K : ℕ) : ℚ :=
  let L := DKlist K 160
  ∑ j ∈ range 65, binQv K (16 + j) (bsel.getD j 0) (ksel.getD j 0) (L.getD (bsel.getD j 0 - 1) 0)

set_option maxRecDepth 100000 in
theorem nearDataOK_true : nearDataOK = true := by decide +kernel

theorem nearQ_le : nearQ 10 ≤ 431977 / 100000000000 := by native_decide

/-- **The near tail.** `∑_{16 ≤ s ≤ 80} ∑_{2^s < e ≤ 2^{s+1}} deltaTerm 10 e ≤ 4.31977 · 10⁻⁶`. -/
theorem near_tail :
    ∑ j ∈ range 65, ∑ e ∈ Ioc (2 ^ (16 + j)) (2 ^ (16 + j + 1)), deltaTerm 10 e
      ≤ (431977 / 100000000000 : ℝ) := by
  have hdata := nearDataOK_true
  unfold nearDataOK at hdata
  rw [List.all_eq_true] at hdata
  have hb : ∀ j < 65, ∑ e ∈ Ioc (2 ^ (16 + j)) (2 ^ (16 + j + 1)), deltaTerm 10 e
      ≤ (binQ 10 (16 + j) (bsel.getD j 0) (ksel.getD j 0) : ℝ) := by
    intro j hj
    have h := hdata j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact bin_le_binQ 10 _ _ _ h.1.1.1 h.1.2 h.2
  calc ∑ j ∈ range 65, ∑ e ∈ Ioc (2 ^ (16 + j)) (2 ^ (16 + j + 1)), deltaTerm 10 e
      ≤ ∑ j ∈ range 65, (binQ 10 (16 + j) (bsel.getD j 0) (ksel.getD j 0) : ℝ) :=
        sum_le_sum (fun j hj => hb j (mem_range.mp hj))
    _ = (nearQ 10 : ℝ) := by
        unfold nearQ binQ
        push_cast
        refine sum_congr rfl (fun j hj => ?_)
        have h := hdata j (List.mem_range.mpr (mem_range.mp hj))
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [DKlist_get 10 160 _ h.1.1.1 h.1.1.2]
    _ ≤ (431977 / 100000000000 : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).mpr nearQ_le
        rw [show ((431977 / 100000000000 : ℚ) : ℝ) = (431977 / 100000000000 : ℝ) by push_cast; ring]
          at h
        exact h

end Erdos10.Delta10
