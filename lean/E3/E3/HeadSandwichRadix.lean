module

public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Fintype.Card

public section

/-!
# Digit reversal and integer rounding for Chinese-remainder blocks

Reversing a fixed-width digit list turns low-digit agreement into high-digit agreement.
Integer rounding has interval fibers, including after grouping consecutive output labels.
-/

namespace E3

private def radixDigits {q v : ℕ} (y : Fin (q ^ v)) : List ℕ :=
  Nat.digitsAppend q v y.val

private theorem radixDigits_length {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    (radixDigits y).length = v :=
  Nat.length_digitsAppend hq v y.isLt

private theorem radixDigits_lt {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    ∀ d ∈ radixDigits y, d < q :=
  fun d hd => Nat.lt_of_mem_digitsAppend hq v d hd

private theorem radixDigits_reverse_lt {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    ∀ d ∈ (radixDigits y).reverse, d < q :=
  fun d hd => radixDigits_lt hq y d (List.mem_reverse.mp hd)

private theorem ofDigits_radixDigits {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    Nat.ofDigits q (radixDigits y) = y.val :=
  (Nat.setInvOn_digitsAppend_ofDigits hq v).2 y.isLt

private def digitRevFun {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) : Fin (q ^ v) :=
  ⟨Nat.ofDigits q (radixDigits y).reverse, by
    simpa only [List.length_reverse, radixDigits_length hq y] using
      Nat.ofDigits_lt_base_pow_length hq (radixDigits_reverse_lt hq y)⟩

private theorem radixDigits_digitRevFun {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    radixDigits (digitRevFun hq y) = (radixDigits y).reverse := by
  change Nat.digitsAppend q v (Nat.ofDigits q (radixDigits y).reverse) = (radixDigits y).reverse
  exact (Nat.setInvOn_digitsAppend_ofDigits hq v).1
    ⟨List.length_reverse.trans (radixDigits_length hq y), radixDigits_reverse_lt hq y⟩

/-- Reverse the `v` base-`q` digits, including any zeros used for padding. -/
def digitRev {q : ℕ} (hq : 2 ≤ q) (v : ℕ) : Fin (q ^ v) ≃ Fin (q ^ v) where
  toFun := digitRevFun hq
  invFun := digitRevFun hq
  left_inv := inv
  right_inv := inv
where
  inv (y : Fin (q ^ v)) : digitRevFun hq (digitRevFun hq y) = y := by
    apply Fin.ext
    change Nat.ofDigits q (radixDigits (digitRevFun hq y)).reverse = y.val
    rw [radixDigits_digitRevFun, List.reverse_reverse, ofDigits_radixDigits hq]

/-- The value of the reversed digit list, read in base `q`. -/
theorem digitRev_val {q v : ℕ} (hq : 2 ≤ q) (y : Fin (q ^ v)) :
    (digitRev hq v y).val = Nat.ofDigits q (Nat.digitsAppend q v y.val).reverse := by
  unfold digitRev digitRevFun radixDigits
  rfl

private theorem mod_pow_eq_ofDigits_take {q v : ℕ} (hq : 2 ≤ q) (j : ℕ)
    (y : Fin (q ^ v)) : y.val % q ^ j = Nat.ofDigits q ((radixDigits y).take j) := by
  have h := Nat.ofDigits_mod_pow_eq_ofDigits_take j (show 0 < q by omega)
    (radixDigits y) (radixDigits_lt hq y)
  rwa [ofDigits_radixDigits hq] at h

private theorem digitRev_div_eq_ofDigits_reverse_take {q v : ℕ} (hq : 2 ≤ q) (j : ℕ)
    (y : Fin (q ^ v)) :
    (digitRev hq v y).val / q ^ (v - j) = Nat.ofDigits q ((radixDigits y).take j).reverse := by
  change Nat.ofDigits q (radixDigits y).reverse / q ^ (v - j) = _
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop (v - j) (show 0 < q by omega) _
    (radixDigits_reverse_lt hq y), List.reverse_take, radixDigits_length hq y]

/-- A low-digit residue class becomes a high-digit prefix class under digit reversal. -/
theorem mod_pow_eq_iff_digitRev_div_eq {q v j : ℕ} (hq : 2 ≤ q) (hj : j ≤ v)
    (y z : Fin (q ^ v)) :
    y.val % q ^ j = z.val % q ^ j ↔
      (digitRev hq v y).val / q ^ (v - j) = (digitRev hq v z).val / q ^ (v - j) := by
  have hlen : ∀ x : Fin (q ^ v), ((radixDigits x).take j).length = j := by
    intro x
    rw [List.length_take, radixDigits_length hq x, min_eq_left hj]
  have hlt : ∀ x : Fin (q ^ v), ∀ d ∈ (radixDigits x).take j, d < q :=
    fun x d hd => radixDigits_lt hq x d (List.mem_of_mem_take hd)
  rw [mod_pow_eq_ofDigits_take hq j y, mod_pow_eq_ofDigits_take hq j z,
    digitRev_div_eq_ofDigits_reverse_take hq j y, digitRev_div_eq_ofDigits_reverse_take hq j z]
  constructor
  · intro h
    rw [Nat.ofDigits_inj_of_len_eq hq ((hlen y).trans (hlen z).symm) (hlt y) (hlt z) h]
  · intro h
    have hrev := Nat.ofDigits_inj_of_len_eq hq
      (by simp only [List.length_reverse, hlen])
      (fun d hd => hlt y d (List.mem_reverse.mp hd))
      (fun d hd => hlt z d (List.mem_reverse.mp hd)) h
    rw [List.reverse_inj.mp hrev]

/-- The natural-number ceiling of `a / d` for positive `d`. -/
def roundCeil (a d : ℕ) : ℕ := (a + (d - 1)) / d

private theorem roundCeil_le_iff {a d i : ℕ} (hd : 0 < d) :
    roundCeil a d ≤ i ↔ a ≤ d * i := by
  calc
    roundCeil a d ≤ i ↔ (a + (d - 1)) / d < i + 1 := by unfold roundCeil; omega
    _ ↔ a + (d - 1) < (i + 1) * d := Nat.div_lt_iff_lt_mul hd
    _ ↔ a ≤ d * i := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm i d]; omega

private theorem roundCeil_add_mul (a k : ℕ) {d : ℕ} (hd : 0 < d) :
    roundCeil (a + d * k) d = roundCeil a d + k := by
  unfold roundCeil
  rw [show a + d * k + (d - 1) = (a + (d - 1)) + d * k by ac_rfl,
    Nat.add_mul_div_left _ _ hd]

/-- Send `i : Fin N` to `⌊D * i / N⌋ : Fin D`. -/
def roundIndex {N D : ℕ} (hD : 0 < D) (i : Fin N) : Fin D :=
  ⟨D * i.val / N, (Nat.div_lt_iff_lt_mul (Nat.zero_lt_of_lt i.isLt)).2
    (Nat.mul_lt_mul_of_pos_left i.isLt hD)⟩

/-- The natural-number value of the rounding map is a floor quotient. -/
@[simp] theorem roundIndex_val {N D : ℕ} (hD : 0 < D) (i : Fin N) :
    (roundIndex hD i).val = D * i.val / N := by
  unfold roundIndex
  rfl

/-- The preimage of a rounded value is a half-open interval with ceiling endpoints. -/
theorem roundIndex_val_eq_iff {N D : ℕ} (hD : 0 < D) (i : Fin N) (w : ℕ) :
    (roundIndex hD i).val = w ↔
      roundCeil (w * N) D ≤ i.val ∧ i.val < roundCeil ((w + 1) * N) D := by
  have hN := Nat.zero_lt_of_lt i.isLt
  change D * i.val / N = w ↔ _
  have hlo : w ≤ D * i.val / N ↔ roundCeil (w * N) D ≤ i.val := by
    rw [Nat.le_div_iff_mul_le hN, roundCeil_le_iff hD]
  have hhi : D * i.val / N < w + 1 ↔ i.val < roundCeil ((w + 1) * N) D := by
    rw [Nat.div_lt_iff_lt_mul hN]
    simp only [← not_le, roundCeil_le_iff hD]
  rw [show (D * i.val / N = w) ↔ w ≤ D * i.val / N ∧ D * i.val / N < w + 1 by omega,
    hlo, hhi]

/-- The finite-valued version of the rounding interval formula. -/
theorem roundIndex_eq_iff {N D : ℕ} (hD : 0 < D) (i : Fin N) (y : Fin D) :
    roundIndex hD i = y ↔
      roundCeil (y.val * N) D ≤ i.val ∧ i.val < roundCeil ((y.val + 1) * N) D :=
  Fin.ext_iff.trans (roundIndex_val_eq_iff hD i y.val)

/-- Each fiber of the rounding map has at least `⌊N / D⌋` elements. -/
theorem roundIndex_fiber_card_ge {N D : ℕ} (hD : 0 < D) (y : Fin D) :
    N / D ≤ (Finset.univ.filter (fun i : Fin N => roundIndex hD i = y)).card := by
  let lo := roundCeil (y.val * N) D
  let hi := roundCeil ((y.val + 1) * N) D
  have hhi : hi ≤ N :=
    (roundCeil_le_iff hD).2 (Nat.mul_le_mul_right N (Nat.succ_le_of_lt y.isLt))
  have hmul : D * (N / D) ≤ N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self N D
  have hwidth : lo + N / D ≤ hi := calc
    lo + N / D = roundCeil (y.val * N + D * (N / D)) D :=
      (roundCeil_add_mul _ _ hD).symm
    _ ≤ hi := by
      unfold hi roundCeil
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.div_le_div_right (Nat.add_le_add_right (Nat.add_le_add_left hmul _) _)
  have hlt (t : Fin (N / D)) : lo + t.val < hi := by
    have ht := t.isLt
    omega
  let f (t : Fin (N / D)) : {i : Fin N // roundIndex hD i = y} :=
    ⟨⟨lo + t.val, (hlt t).trans_le hhi⟩,
      (roundIndex_eq_iff hD _ y).2 ⟨Nat.le_add_right _ _, hlt t⟩⟩
  have hf : Function.Injective f := by
    intro a b h
    exact Fin.ext (Nat.add_left_cancel (congrArg (fun t => t.val.val) h))
  simpa only [Fintype.card_fin, Fintype.card_subtype] using Fintype.card_le_of_injective f hf

/-- Grouping labels in groups of `r` rounds directly to the `s` groups. -/
theorem roundIndex_div_eq_roundIndex {N r s : ℕ} (hr : 0 < r) (hs : 0 < s) (i : Fin N) :
    (roundIndex (Nat.mul_pos hr hs) i).val / r = (roundIndex hs i).val := by
  change r * s * i.val / N / r = s * i.val / N
  rw [Nat.div_div_eq_div_mul, Nat.mul_comm N r, ← Nat.div_div_eq_div_mul,
    show r * s * i.val = (s * i.val) * r by ac_rfl, Nat.mul_div_cancel _ hr]

/-- The preimage of an output prefix is the rounding interval for the grouped labels. -/
theorem roundIndex_prefix_eq_iff {N r s : ℕ} (hr : 0 < r) (hs : 0 < s) (i : Fin N) (w : ℕ) :
    (roundIndex (Nat.mul_pos hr hs) i).val / r = w ↔
      roundCeil (w * N) s ≤ i.val ∧ i.val < roundCeil ((w + 1) * N) s := by
  rw [roundIndex_div_eq_roundIndex hr hs, roundIndex_val_eq_iff hs]

end E3
