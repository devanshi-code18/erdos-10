import E8.VarianceAssembly

/-!
# Exact Fourier coefficients of the growing-budget shift kernel

The normalized Haar Fourier coefficient of the prime polynomial convolved with the
paper's shift law vanishes at a shell exception. The odd model coefficient is exactly
`2`. All statements here are finite polynomial identities and arithmetic; no estimates
for prime sums, zeros, or the low-zero correction are assumed or asserted.
-/

namespace E8.Assembly.ShiftKernel

open MeasureTheory
open scoped BigOperators

noncomputable section

abbrev CirclePoly := C(UnitAddCircle, ℂ)

private lemma poly_integrable (f : CirclePoly) : Integrable (⇑f) AddCircle.haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma coeff_add (f g : CirclePoly) (n : ℤ) :
    fourierCoeff (⇑(f + g)) n = fourierCoeff (⇑f) n + fourierCoeff (⇑g) n := by
  simpa only [ContinuousMap.coe_add, Pi.add_apply] using
    congrFun (fourierCoeff.add (poly_integrable f) (poly_integrable g)) n

private lemma coeff_smul (c : ℂ) (f : CirclePoly) (n : ℤ) :
    fourierCoeff (⇑(c • f)) n = c * fourierCoeff (⇑f) n := by
  simpa only [ContinuousMap.coe_smul, smul_eq_mul] using fourierCoeff.const_smul (⇑f) c n

private lemma coeff_sub (f g : CirclePoly) (n : ℤ) :
    fourierCoeff (⇑(f - g)) n = fourierCoeff (⇑f) n - fourierCoeff (⇑g) n := by
  rw [sub_eq_add_neg, coeff_add, sub_eq_add_neg]
  have h : -g = (-1 : ℂ) • g := by
    ext t
    simp [smul_eq_mul]
  rw [h, coeff_smul, neg_one_mul]

/-- The polynomial with frequencies `s` and complex weights `c`. -/
def poly (s : Finset ℕ) (c : ℕ → ℂ) : CirclePoly := ∑ m ∈ s, c m • fourier (m : ℤ)

lemma coeff_poly (s : Finset ℕ) (c : ℕ → ℂ) (n : ℕ) :
    fourierCoeff (⇑(poly s c)) (n : ℤ) = if n ∈ s then c n else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [poly, fourierCoeff]
  | insert a s ha ih =>
    rw [show poly (insert a s) c = c a • fourier (a : ℤ) + poly s c by simp [poly, ha],
      coeff_add, coeff_smul, fourierCoeff_fourier, ih]
    by_cases h : n = a
    · subst n; simp [ha]
    · have h' : (n : ℤ) ≠ (a : ℤ) := by exact_mod_cast h
      simp [h, h']

/-- Unnormalized Fourier polynomial of a list of shifts, retaining their multiplicities. -/
def shiftSum (shifts : List ℕ) : CirclePoly :=
  (shifts.map fun m => (fourier (m : ℤ) : CirclePoly)).sum

/-- Uniform normalized polynomial of a list of shifts. -/
def shiftAverage (shifts : List ℕ) : CirclePoly := ((shifts.length : ℂ)⁻¹) • shiftSum shifts

@[simp] lemma shiftSum_nil : shiftSum [] = 0 := rfl

@[simp] lemma shiftSum_cons (a : ℕ) (s : List ℕ) :
    shiftSum (a :: s) = fourier (a : ℤ) + shiftSum s := rfl

lemma coeff_mul_monomial (f : CirclePoly) (m n : ℤ) :
    fourierCoeff (⇑(f * (fourier (T := 1) m : CirclePoly) : CirclePoly)) n =
      fourierCoeff (⇑f) (n - m) := by
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [smul_eq_mul, ContinuousMap.mul_apply]
  calc
    _ = fourier (-n) t * fourier m t * f t := by ring
    _ = _ := by rw [← fourier_add, show -n + m = -(n - m) by omega]

lemma coeff_mul_shiftSum (f : CirclePoly) (shifts : List ℕ) (n : ℤ) :
    fourierCoeff (⇑(f * shiftSum shifts)) n =
      (shifts.map fun (m : ℕ) => fourierCoeff (⇑f) (n - (m : ℤ))).sum := by
  induction shifts with
  | nil => simp [fourierCoeff]
  | cons a s ih =>
    rw [shiftSum_cons, mul_add, coeff_add, coeff_mul_monomial, ih]
    rfl

lemma coeff_mul_shiftAverage (f : CirclePoly) (shifts : List ℕ) (n : ℤ) :
    fourierCoeff (⇑(f * shiftAverage shifts)) n =
      (shifts.length : ℂ)⁻¹ * (shifts.map fun (m : ℕ) => fourierCoeff (⇑f) (n - (m : ℤ))).sum := by
  rw [show f * shiftAverage shifts = (shifts.length : ℂ)⁻¹ • (f * shiftSum shifts) by
    ext t
    simp [shiftAverage, smul_eq_mul]
    ring, coeff_smul, coeff_mul_shiftSum]

/-- The finite prime sum `S`; frequencies beyond `3Y` have zero weight for the paper's bump. -/
def primePoly (Y : ℝ) (w : ℝ → ℝ) : CirclePoly :=
  poly ((Finset.range (⌊3 * Y⌋₊ + 1)).filter Nat.Prime)
    (fun p => ((w ((p : ℝ) / Y) * Real.log p : ℝ) : ℂ))

/-- The finite odd model `S₀` with the same bump and the factor of two. -/
def oddPoly (Y : ℝ) (w : ℝ → ℝ) : CirclePoly :=
  poly ((Finset.range (⌊3 * Y⌋₊ + 1)).filter Odd)
    (fun p => (2 : ℂ) * (w ((p : ℝ) / Y) : ℂ))

/-- List supports may repeat the same shift, but every shift is even, short, and in budget. -/
def Admissible (r : ℕ) (Y : ℝ) (shifts : List ℕ) : Prop :=
  ∀ s ∈ shifts, Even s ∧ (s : ℝ) ≤ Y / 4 ∧
    ∃ es : List ℕ, es.length ≤ r ∧ s = (es.map fun e => 2 ^ e).sum

private lemma sum_map_of_const {α : Type*} (l : List α) (f : α → ℂ) (c : ℂ)
    (h : ∀ a ∈ l, f a = c) : (l.map f).sum = (l.length : ℂ) * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.cast_succ,
      add_mul, one_mul, add_comm]

/-- The exact coefficients on an odd shell, including the vanishing prime coefficient if
there is no representation at the shift budget. -/
theorem exact_coefficients {r n : ℕ} {Y : ℝ} {w : ℝ → ℝ} {shifts : List ℕ}
    (hY : 0 < Y) (hlo : Y ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * Y) (hodd : Odd n)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1)
    (hne : shifts ≠ []) (hshift : Admissible r Y shifts) (hbad : ¬ Representable r n) :
    fourierCoeff (⇑(primePoly Y w * shiftAverage shifts)) (n : ℤ) = 0 ∧
      fourierCoeff (⇑(oddPoly Y w * shiftAverage shifts)) (n : ℤ) = 2 := by
  have hterm (s : ℕ) (hs : s ∈ shifts) :
      fourierCoeff (⇑(primePoly Y w)) ((n : ℤ) - s) = 0 ∧
      fourierCoeff (⇑(oddPoly Y w)) ((n : ℤ) - s) = 2 := by
    obtain ⟨he, hsmall, es, helen, hes⟩ := hshift s hs
    have hsn : s ≤ n := by
      have h : (s : ℝ) ≤ n := by linarith
      exact_mod_cast h
    have hpR : ((n - s : ℕ) : ℝ) = (n : ℝ) - s := by exact Nat.cast_sub hsn
    have hpo : Odd (n - s) := by
      rw [Nat.odd_iff] at hodd ⊢
      have he' : s % 2 = 0 := Nat.not_odd_iff.mp (Nat.not_odd_iff_even.mpr he)
      omega
    have hwin : w (((n - s : ℕ) : ℝ) / Y) = 1 := by
      apply hw
      · apply (le_div_iff₀ hY).mpr; rw [hpR]; linarith
      · apply (div_le_iff₀ hY).mpr; rw [hpR]; linarith [show 0 ≤ (s : ℝ) by positivity]
    have hin : n - s ∈ Finset.range (⌊3 * Y⌋₊ + 1) := by
      apply Finset.mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      rw [hpR]
      linarith [show 0 ≤ (s : ℝ) by positivity]
    have hnp : ¬ (n - s).Prime := by
      intro hp
      apply hbad
      refine ⟨n - s, hp, es, helen, ?_⟩
      rw [← hes]
      omega
    rw [← Int.ofNat_sub hsn]
    constructor
    · simp [primePoly, coeff_poly, hnp]
    · simp [oddPoly, coeff_poly, hin, hpo, hwin]
  rw [coeff_mul_shiftAverage, coeff_mul_shiftAverage]
  constructor
  · rw [sum_map_of_const shifts _ 0 (fun s hs => (hterm s hs).1), mul_zero, mul_zero]
  · rw [sum_map_of_const shifts _ 2 (fun s hs => (hterm s hs).2)]
    have hlen : (shifts.length : ℂ) ≠ 0 := by
      exact_mod_cast (show shifts.length ≠ 0 by simpa using hne)
    rw [← mul_assoc, inv_mul_cancel₀ hlen, one_mul]

/-- The Fourier coefficient of `(S-S₀)` times the normalized shift polynomial. -/
theorem coeff_weighted_difference {r n : ℕ} {Y : ℝ} {w : ℝ → ℝ} {shifts : List ℕ}
    (hY : 0 < Y) (hlo : Y ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * Y) (hodd : Odd n)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1)
    (hne : shifts ≠ []) (hshift : Admissible r Y shifts) (hbad : ¬ Representable r n) :
    fourierCoeff (⇑((primePoly Y w - oddPoly Y w) * shiftAverage shifts)) (n : ℤ) = -2 := by
  obtain ⟨hp, hm⟩ := exact_coefficients hY hlo hhi hodd hw hne hshift hbad
  rw [sub_mul, coeff_sub, hp, hm, zero_sub]

/-- Pairwise sums with multiplicities (the finite convolution of two lists). -/
def addSupports (s t : List ℕ) : List ℕ := s.flatMap (fun a => t.map (fun b => a + b))

lemma mem_addSupports {m : ℕ} {s t : List ℕ} (hm : m ∈ addSupports s t) :
    ∃ a ∈ s, ∃ b ∈ t, m = a + b := by
  obtain ⟨a, ha, hm'⟩ := List.mem_flatMap.mp hm
  obtain ⟨b, hb, h⟩ := List.mem_map.mp hm'
  exact ⟨a, ha, b, hb, h.symm⟩

@[simp] lemma length_addSupports (s t : List ℕ) :
    (addSupports s t).length = s.length * t.length := by
  induction s with
  | nil => simp [addSupports]
  | cons a s ih =>
    change (t.map (fun b => a + b) ++ addSupports s t).length = (a :: s).length * t.length
    simp [ih, Nat.succ_mul, add_comm]

private lemma shiftSum_append (s t : List ℕ) : shiftSum (s ++ t) = shiftSum s + shiftSum t := by
  simp [shiftSum]

private lemma shiftSum_map_add (a : ℕ) (t : List ℕ) :
    shiftSum (t.map (fun b => a + b)) = fourier (a : ℤ) * shiftSum t := by
  induction t with
  | nil => simp
  | cons b t ih =>
    simp only [List.map_cons, shiftSum_cons, ih, mul_add]
    congr 1
    ext x
    simpa only [ContinuousMap.mul_apply, Nat.cast_add] using
      (fourier_add (m := (a : ℤ)) (n := (b : ℤ)) (x := x))

lemma shiftSum_addSupports (s t : List ℕ) : shiftSum (addSupports s t) = shiftSum s * shiftSum t := by
  induction s with
  | nil => simp [addSupports]
  | cons a s ih =>
    change shiftSum (t.map (fun b => a + b) ++ addSupports s t) = shiftSum (a :: s) * shiftSum t
    rw [shiftSum_append, shiftSum_map_add, ih, shiftSum_cons, add_mul]

lemma shiftAverage_addSupports (s t : List ℕ) :
    shiftAverage (addSupports s t) = shiftAverage s * shiftAverage t := by
  ext x
  simp only [shiftAverage, length_addSupports, Nat.cast_mul, shiftSum_addSupports,
    ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul]
  rw [mul_inv_rev]
  ring

/-- Exponents in the long average run from `1` through `L`. -/
def longAtoms (L : ℕ) : List ℕ := (List.range L).map (fun j => 2 ^ (j + 1))

/-- The block with `b` free bits, starting at bit position `d`. -/
def binaryAtoms (d b : ℕ) : List ℕ := (List.range (2 ^ b)).map (fun u => 2 ^ d * u)

/-- The ordered `h`-fold convolution of the long-average support. -/
def longSupport (L : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | h + 1 => addSupports (longAtoms L) (longSupport L h)

@[simp] lemma length_longSupport (L h : ℕ) : (longSupport L h).length = L ^ h := by
  induction h with
  | zero => simp [longSupport]
  | succ h ih => simp [longSupport, longAtoms, ih, pow_succ']

/-- The support of `U^h Q₀ Q₁`, retaining the uniform outcome multiplicities. -/
def paperSupport (L h b₀ b₁ d : ℕ) : List ℕ :=
  addSupports (addSupports (longSupport L h) (binaryAtoms 1 b₀)) (binaryAtoms d b₁)

lemma paperSupport_ne_nil {L h b₀ b₁ d : ℕ} (hL : 0 < L) : paperSupport L h b₀ b₁ d ≠ [] := by
  have hp : 0 < (paperSupport L h b₀ b₁ d).length := by
    simp only [paperSupport, length_addSupports, length_longSupport, binaryAtoms,
      List.length_map, List.length_range]
    exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hL) (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  exact fun hnil => by simp [hnil] at hp

/-- `U^h Q₀ Q₁`: the normalized long average and normalized low/high binary blocks. -/
def paperKernel (L h b₀ b₁ d : ℕ) : CirclePoly :=
  shiftAverage (longAtoms L) ^ h * shiftAverage (binaryAtoms 1 b₀) * shiftAverage (binaryAtoms d b₁)

lemma paperKernel_eq_average (L h b₀ b₁ d : ℕ) :
    paperKernel L h b₀ b₁ d = shiftAverage (paperSupport L h b₀ b₁ d) := by
  have hlong : shiftAverage (longSupport L h) = shiftAverage (longAtoms L) ^ h := by
    induction h with
    | zero =>
      ext x
      simp [longSupport, shiftAverage]
    | succ h ih => rw [longSupport, shiftAverage_addSupports, ih, pow_succ']
  simp only [paperKernel, paperSupport, shiftAverage_addSupports, hlong]

private def powSum (es : List ℕ) : ℕ := (es.map (fun e => 2 ^ e)).sum

@[simp] private lemma powSum_nil : powSum [] = 0 := rfl

@[simp] private lemma powSum_cons (e : ℕ) (es : List ℕ) :
    powSum (e :: es) = 2 ^ e + powSum es := rfl

private lemma powSum_append (es fs : List ℕ) : powSum (es ++ fs) = powSum es + powSum fs := by
  simp [powSum]

private lemma powSum_map_shift (d : ℕ) (es : List ℕ) :
    powSum (es.map (fun e => d + e)) = 2 ^ d * powSum es := by
  induction es with
  | nil => simp
  | cons e es ih => simp [pow_add, mul_add, ih]

/-- Elementary binary expansion with at most `b` exponents for `u < 2^b`. -/
lemma binary_expansion {u b : ℕ} (hu : u < 2 ^ b) :
    ∃ es : List ℕ, es.length ≤ b ∧ u = (es.map (fun e => 2 ^ e)).sum := by
  change ∃ es : List ℕ, es.length ≤ b ∧ u = powSum es
  induction b generalizing u with
  | zero =>
    have h : u = 0 := by simpa using hu
    exact ⟨[], by simp, by simpa using h⟩
  | succ b ih =>
    have hu' : u / 2 < 2 ^ b := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hu)
    obtain ⟨es, hlen, hes⟩ := ih hu'
    have hsum := powSum_map_shift 1 es
    by_cases hmod : u % 2 = 0
    · refine ⟨es.map (fun e => 1 + e), by simpa using hlen.trans (Nat.le_succ b), ?_⟩
      rw [hsum, ← hes]
      simp only [pow_one]
      omega
    · refine ⟨0 :: es.map (fun e => 1 + e), by simpa using Nat.succ_le_succ hlen, ?_⟩
      rw [powSum_cons, hsum, ← hes]
      simp only [pow_zero, pow_one]
      omega

private lemma longSupport_spec {L h s : ℕ} (hs : s ∈ longSupport L h) :
    Even s ∧ (s : ℝ) ≤ (h : ℝ) * (2 : ℝ)^L ∧
      ∃ es : List ℕ, es.length ≤ h ∧ s = powSum es := by
  induction h generalizing s with
  | zero =>
    simp only [longSupport, List.mem_singleton] at hs
    subst s
    exact ⟨⟨0, rfl⟩, by simp, [], by simp, rfl⟩
  | succ h ih =>
    obtain ⟨a, ha, v, hv, rfl⟩ := mem_addSupports hs
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hev, hvR, es, hlen, hes⟩ := ih hv
    have hjL : j + 1 ≤ L := Nat.succ_le_of_lt (List.mem_range.mp hj)
    have hpow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ L :=
      pow_le_pow_right₀ (by norm_num) hjL
    refine ⟨?_, ?_, (j + 1) :: es, by simpa using Nat.succ_le_succ hlen, ?_⟩
    · apply Even.add _ hev
      rw [pow_succ']
      exact even_two_mul _
    · push_cast
      rw [add_mul, one_mul]
      linarith
    · simp [hes]

private lemma binaryAtoms_spec {d b s : ℕ} (hd : 1 ≤ d) (hs : s ∈ binaryAtoms d b) :
    Even s ∧ (s : ℝ) ≤ (2 : ℝ)^d * (2 : ℝ)^b ∧
      ∃ es : List ℕ, es.length ≤ b ∧ s = powSum es := by
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hs
  have hu' := List.mem_range.mp hu
  obtain ⟨es, hlen, hes⟩ := binary_expansion hu'
  change u = powSum es at hes
  refine ⟨?_, ?_, es.map (fun e => d + e), by simpa using hlen, ?_⟩
  · have hd' : d = (d - 1) + 1 := by omega
    nth_rewrite 1 [hd']
    rw [pow_succ', mul_assoc]
    exact even_two_mul _
  · push_cast
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu'.le) (by positivity)
  · rw [powSum_map_shift, ← hes]

/-- Under the three elementary size bounds, every shift is even, lies below `Y/4`,
and is a sum of at most `h + b₀ + b₁` powers of two. -/
theorem paperSupport_admissible {L h b₀ b₁ d : ℕ} {Y : ℝ} (hd : 1 ≤ d)
    (hLong : (h : ℝ) * (2 : ℝ)^L ≤ Y / 16)
    (hLow : 2 * (2 : ℝ)^b₀ ≤ Y / 8)
    (hHigh : (2 : ℝ)^d * (2 : ℝ)^b₁ ≤ Y / 16) :
    Admissible (h + b₀ + b₁) Y (paperSupport L h b₀ b₁ d) := by
  intro s hs
  obtain ⟨a, ha, high, hh, rfl⟩ := mem_addSupports hs
  obtain ⟨j, hj, low, hl, rfl⟩ := mem_addSupports ha
  obtain ⟨eJ, sJ, lJ, lenJ, repJ⟩ := longSupport_spec hj
  obtain ⟨eL, sL, lL, lenL, repL⟩ := binaryAtoms_spec le_rfl hl
  obtain ⟨eH, sH, lH, lenH, repH⟩ := binaryAtoms_spec hd hh
  refine ⟨(eJ.add eL).add eH, ?_, (lJ ++ lL) ++ lH, ?_, ?_⟩
  · push_cast
    norm_num at sL
    linarith
  · simpa only [List.length_append] using add_le_add (add_le_add lenJ lenL) lenH
  · change j + low + high = powSum ((lJ ++ lL) ++ lH)
    rw [powSum_append, powSum_append, ← repJ, ← repL, ← repH]

/-- The separate prime and odd-model coefficient identities for the concrete `U^h Q₀ Q₁`. -/
theorem paperKernel_coefficients {L h b₀ b₁ d n : ℕ} {Y : ℝ} {w : ℝ → ℝ}
    (hY : 0 < Y) (hL : 0 < L) (hd : 1 ≤ d)
    (hLong : (h : ℝ) * (2 : ℝ)^L ≤ Y / 16)
    (hLow : 2 * (2 : ℝ)^b₀ ≤ Y / 8)
    (hHigh : (2 : ℝ)^d * (2 : ℝ)^b₁ ≤ Y / 16)
    (hlo : Y ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ 2 * Y) (hodd : Odd n)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1)
    (hbad : ¬ Representable (h + b₀ + b₁) n) :
    fourierCoeff (⇑(primePoly Y w * paperKernel L h b₀ b₁ d)) (n : ℤ) = 0 ∧
      fourierCoeff (⇑(oddPoly Y w * paperKernel L h b₀ b₁ d)) (n : ℤ) = 2 := by
  rw [paperKernel_eq_average]
  exact exact_coefficients hY hlo hhi hodd hw (paperSupport_ne_nil hL)
    (paperSupport_admissible hd hLong hLow hHigh) hbad

/-- The actual weighted difference as a complex L² function on the unit additive circle. -/
def weightedFull (Y : ℝ) (w : ℝ → ℝ) (L h b₀ b₁ d : ℕ) : CircleL2 :=
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ
    ((primePoly Y w - oddPoly Y w) * paperKernel L h b₀ b₁ d)

/-- This is the exact `hFull` hypothesis for `localVariance_of_weightedPieces`, with the
paper's choices `b₀ = b₁ = ⌊(k-1)/25⌋` and `h = k-1-b₀-b₁`. The three dyadic
size inequalities, positivity and the bump plateau are the only scale inputs. -/
theorem weightedFull_coeff_on_oddShell {k N L d : ℕ} {Y : ℝ} {w : ℝ → ℝ}
    (hY : 0 < Y) (hk : 1 ≤ k) (hL : 0 < L) (hd : 1 ≤ d)
    (hLong : (longBudget k : ℝ) * (2 : ℝ)^L ≤ Y / 16)
    (hLow : 2 * (2 : ℝ)^blockBits k ≤ Y / 8)
    (hHigh : (2 : ℝ)^d * (2 : ℝ)^blockBits k ≤ Y / 16)
    (hw : ∀ x : ℝ, 3 / 4 ≤ x → x ≤ 2 → w x = 1) :
    ∀ n ∈ oddShell (k - 1) N Y,
      fourierCoeff (⇑(weightedFull Y w L (longBudget k) (blockBits k) (blockBits k) d)) (n : ℤ) = -2 := by
  intro n hn
  have hmem : ((((1 ≤ n ∧ n ≤ N) ∧ ¬ Representable (k - 1) n) ∧ Odd n) ∧
      (Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * Y)) := by
    simpa only [oddShell, oddBad, bad, Finset.mem_filter, Finset.mem_Icc] using hn
  obtain ⟨⟨⟨_, hbad⟩, hodd⟩, hlo, hhi⟩ := hmem
  have hAd := paperSupport_admissible hd hLong hLow hHigh
  have hbudget : longBudget k + blockBits k + blockBits k = k - 1 := by
    have h := budget_exact hk
    omega
  rw [hbudget] at hAd
  unfold weightedFull
  rw [fourierCoeff_congr_ae (ContinuousMap.coeFn_toLp AddCircle.haarAddCircle _), paperKernel_eq_average]
  exact coeff_weighted_difference hY hlo hhi hodd hw (paperSupport_ne_nil hL) hAd hbad

end

end E8.Assembly.ShiftKernel
