import E8.ExplicitWindow
import E8.Gauss
import E8.Archimedes

/-!
# Pointwise character expansion on a major arc

All height-truncated zeros are kept, with their analytic multiplicities. The only
literature hypothesis used is I3. The two finite corrections (prime powers and
changing the level of a character) are proved by counting their support.
-/

namespace E8.CharacterMajor

open Finset ArithmeticFunction DirichletCharacter MeasureTheory
open scoped ContDiff
open E8.Archimedes (Cutoff)

set_option autoImplicit false

noncomputable section

/-- The finite summation interval contains the entire physical support, with the
zero term at the left endpoint omitted. -/
def window (Y : ℝ) : Finset ℕ := Ioc ⌊Y / 2⌋₊ ⌊3 * Y⌋₊

/-- The weight is `log p` at primes and zero elsewhere. -/
def primeWeight (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

/-- The paper's sum `S` over primes, with the physical window made explicit. -/
def primeSum (w : Cutoff) (Y α : ℝ) : ℂ :=
  ∑ n ∈ window Y, archWindowKernel w.w Y α n * (primeWeight n : ℂ)

/-- Tapered von Mangoldt sum on residues coprime to `q`. -/
def reducedMangoldt (w : Cutoff) (Y α : ℝ) (q : ℕ) : ℂ :=
  ∑ n ∈ window Y, if n.Coprime q then
    archWindowKernel w.w Y α n * (vonMangoldt n : ℂ) else 0

private theorem circleExp_eq_ee (x : ℝ) : circleExp x = E5.ee x := by
  unfold circleExp E5.ee
  congr 1
  push_cast
  ring

private theorem kernel_norm_le_one (w : Cutoff) (Y β t : ℝ) : ‖archWindowKernel w.w Y β t‖ ≤ 1 := by
  rw [archWindowKernel, norm_mul, circleExp_eq_ee, E5.norm_ee, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)]
  exact w.le_one _

private theorem window_le {Y : ℝ} (hY : 0 ≤ Y) {n : ℕ} (hn : n ∈ window Y) : (n : ℝ) ≤ 3 * Y :=
  (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ 3 * Y)).mp (mem_Ioc.mp hn).2

private theorem log_three_mul_le {Y : ℝ} (hY : 4 ≤ Y) : Real.log (3 * Y) ≤ 2 * Real.log Y := by
  have hY0 : 0 < Y := by linarith
  rw [Real.log_mul (by norm_num) hY0.ne']
  linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 3) (show 3 ≤ Y by linarith)]

private theorem mangoldt_le_two_log {Y : ℝ} (hY : 4 ≤ Y) {n : ℕ} (hn : n ∈ window Y) :
    vonMangoldt n ≤ 2 * Real.log Y := by
  have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hn).1
  exact (vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (window_le (by linarith) hn))).trans
    (log_three_mul_le hY)

/-- Proper prime powers in the physical window. -/
def properPowers (Y : ℝ) : Finset ℕ := (window Y).filter (fun n => IsPrimePow n ∧ ¬ n.Prime)

/-- An elementary `O(√Y log Y)` bound for the number of proper prime powers. -/
theorem properPowers_card_le {Y : ℝ} (hY : 4 ≤ Y) :
    ((properPowers Y).card : ℝ) ≤ (9 / Real.log 2) * Real.sqrt Y * Real.log Y := by
  classical
  have hY0 : 0 < Y := by linarith
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith)
  have hlog3 : 0 ≤ Real.log (3 * Y) := Real.log_nonneg (by linarith)
  let N := ⌊Real.sqrt (3 * Y)⌋₊ + 1
  let K := ⌊Real.log (3 * Y) / Real.log 2⌋₊ + 1
  let F := range N ×ˢ range K
  have hsub : properPowers Y ⊆ F.image (fun p => p.1 ^ p.2) := by
    intro n hn
    obtain ⟨hnW, hpp, hnp⟩ := mem_filter.mp hn
    obtain ⟨p, k, hp, hk, hpn⟩ := (isPrimePow_nat_iff n).mp hpp
    have hk2 : 2 ≤ k := by
      by_contra! h
      have hk1 : k = 1 := by omega
      rw [hk1, pow_one] at hpn
      exact hnp (hpn ▸ hp)
    have hnR : (n : ℝ) ≤ 3 * Y := window_le hY0.le hnW
    have hpR : (p : ℝ) ^ 2 ≤ 3 * Y := by
      have hn' : p ^ 2 ≤ n := hpn ▸ Nat.pow_le_pow_right hp.pos hk2
      exact (show (p : ℝ) ^ 2 ≤ (n : ℝ) by exact_mod_cast hn').trans hnR
    have hpS : (p : ℝ) ≤ Real.sqrt (3 * Y) := by
      exact (Real.le_sqrt (by positivity) (by positivity)).2 hpR
    have hkR : (k : ℝ) ≤ Real.log (3 * Y) / Real.log 2 := by
      have hpow : (2 : ℝ) ^ k ≤ 3 * Y := by
        have hnat : (2 : ℕ) ^ k ≤ n := hpn ▸ Nat.pow_le_pow_left hp.two_le k
        exact (show (2 : ℝ) ^ k ≤ (n : ℝ) by exact_mod_cast hnat).trans hnR
      have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hpow
      rw [Real.log_pow] at h
      exact (le_div_iff₀ hL2).2 h
    apply mem_image.mpr
    refine ⟨(p, k), mem_product.mpr ⟨mem_range.mpr ?_, mem_range.mpr ?_⟩, hpn⟩
    · exact Nat.lt_succ_of_le (Nat.le_floor hpS)
    · exact Nat.lt_succ_of_le (Nat.le_floor hkR)
  have hN : (N : ℝ) ≤ 3 * Real.sqrt Y := by
    have h1 : (1 : ℝ) ≤ Real.sqrt Y := by simpa using Real.sqrt_le_sqrt (show 1 ≤ Y by linarith)
    have hs : Real.sqrt (3 * Y) ≤ 2 * Real.sqrt Y := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff).2 ⟨by norm_num, by norm_num⟩) (by positivity)
    have hf := Nat.floor_le (Real.sqrt_nonneg (3 * Y))
    dsimp [N]
    push_cast
    linarith
  have hK : (K : ℝ) ≤ (3 / Real.log 2) * Real.log Y := by
    have hf := Nat.floor_le (div_nonneg hlog3 hL2.le)
    dsimp [K]
    push_cast
    have h1 : (1 : ℝ) ≤ Real.log Y / Real.log 2 := (le_div_iff₀ hL2).mpr (by simpa using hlog)
    have h3 := div_le_div_of_nonneg_right (log_three_mul_le hY) hL2.le
    calc
      _ ≤ Real.log (3 * Y) / Real.log 2 + 1 := by linarith
      _ ≤ 2 * Real.log Y / Real.log 2 + Real.log Y / Real.log 2 := add_le_add h3 h1
      _ = _ := by ring
  have hc : ((properPowers Y).card : ℝ) ≤ (N : ℝ) * (K : ℝ) := by
    have hn : (properPowers Y).card ≤ N * K := by
      calc
        _ ≤ (F.image (fun p => p.1 ^ p.2)).card := card_le_card hsub
        _ ≤ F.card := card_image_le
        _ = _ := by simp [F]
    exact_mod_cast hn
  exact hc.trans ((mul_le_mul hN hK (by positivity) (by positivity)).trans_eq (by ring))

/-- The union of proper prime powers and primes excluded by the modulus. -/
def correctionSupport (Y : ℝ) (q : ℕ) : Finset ℕ :=
  (window Y).filter (fun n => IsPrimePow n ∧ (¬ n.Prime ∨ ¬ n.Coprime q))

private theorem correctionSupport_card_le {Y : ℝ} (hY : 4 ≤ Y) {q : ℕ} (hq : 0 < q)
    (hqs : (q : ℝ) ≤ Real.sqrt Y) :
    ((correctionSupport Y q).card : ℝ) ≤ (11 / Real.log 2) * Real.sqrt Y * Real.log Y := by
  classical
  have hs : correctionSupport Y q ⊆ properPowers Y ∪ range (q + 1) := by
    intro n hn
    obtain ⟨hnW, hpp, he⟩ := mem_filter.mp hn
    by_cases hp : n.Prime
    · have hnot : ¬ n.Coprime q := he.resolve_left (by simpa using hp)
      have hd : n ∣ q := by
        by_contra h
        exact hnot ((hp.coprime_iff_not_dvd).mpr h)
      exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_dvd hq hd)))
    · exact mem_union_left _ (mem_filter.mpr ⟨hnW, hpp, hp⟩)
  have hcard : ((correctionSupport Y q).card : ℝ) ≤ ((properPowers Y).card : ℝ) + (q : ℝ) + 1 := by
    have hn := (card_le_card hs).trans (card_union_le (properPowers Y) (range (q + 1)))
    rw [card_range] at hn
    exact_mod_cast (show (correctionSupport Y q).card ≤ (properPowers Y).card + q + 1 by omega)
  have hsq : (1 : ℝ) ≤ Real.sqrt Y := by simpa using Real.sqrt_le_sqrt (show 1 ≤ Y by linarith)
  have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith)
  have hp : (q : ℝ) + 1 ≤ (2 / Real.log 2) * Real.sqrt Y * Real.log Y := by
    calc
      _ ≤ 2 * Real.sqrt Y := by linarith
      _ ≤ _ := by
        have h1 : (1 : ℝ) ≤ Real.log Y / Real.log 2 := (le_div_iff₀ hL2).mpr (by simpa using hlog)
        have h := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * Real.sqrt Y by positivity)
        exact (by simpa only [mul_one] using h : 2 * Real.sqrt Y ≤ 2 * Real.sqrt Y * (Real.log Y / Real.log 2)).trans_eq (by ring)
  linarith [properPowers_card_le hY, hp,
    show (11 / Real.log 2) * Real.sqrt Y * Real.log Y =
      (9 / Real.log 2) * Real.sqrt Y * Real.log Y + (2 / Real.log 2) * Real.sqrt Y * Real.log Y by ring]

/-- Finite prime-power / bad-prime correction estimate for any summand whose
support and pointwise log bound have been verified. -/
theorem norm_correction_le {Y : ℝ} (hY : 4 ≤ Y) {q : ℕ} (hq : 0 < q)
    (hqs : (q : ℝ) ≤ Real.sqrt Y) (f : ℕ → ℂ)
    (hzero : ∀ n ∈ window Y, n ∉ correctionSupport Y q → f n = 0)
    (hsize : ∀ n ∈ correctionSupport Y q, ‖f n‖ ≤ 2 * Real.log Y) :
    ‖∑ n ∈ window Y, f n‖ ≤ (22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2 := by
  classical
  have hs : (∑ n ∈ window Y, f n) = ∑ n ∈ correctionSupport Y q, f n := by
    symm
    exact sum_subset (filter_subset _ _) hzero
  rw [hs]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ correctionSupport Y q, 2 * Real.log Y := sum_le_sum hsize
    _ = ((correctionSupport Y q).card : ℝ) * (2 * Real.log Y) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (correctionSupport_card_le hY hq hqs)
      (by positivity [Real.log_nonneg (show 1 ≤ Y by linarith)])).trans_eq (by ring)

private theorem primeWeight_eq (n : ℕ) : primeWeight n = if n.Prime then vonMangoldt n else 0 := by
  unfold primeWeight
  split_ifs with hp
  · rw [vonMangoldt_apply_prime hp]
  · rfl

private theorem norm_kernel_mangoldt_le {Y : ℝ} (hY : 4 ≤ Y) {n : ℕ} (hn : n ∈ window Y)
    (w : Cutoff) (β : ℝ) : ‖archWindowKernel w.w Y β n * (vonMangoldt n : ℂ)‖ ≤ 2 * Real.log Y := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vonMangoldt_nonneg (n := n))]
  simpa only [one_mul] using mul_le_mul (kernel_norm_le_one w Y β n) (mangoldt_le_two_log hY hn)
    vonMangoldt_nonneg (by norm_num : (0 : ℝ) ≤ 1)

/-- Replacing the prime sum by the reduced von Mangoldt sum costs only proper
prime powers and primes dividing the modulus. -/
theorem prime_reduced_correction_le (w : Cutoff) {Y : ℝ} (hY : 4 ≤ Y) (α : ℝ)
    {q : ℕ} (hq : 0 < q) (hqs : (q : ℝ) ≤ Real.sqrt Y) :
    ‖primeSum w Y α - reducedMangoldt w Y α q‖ ≤
      (22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2 := by
  classical
  unfold primeSum reducedMangoldt
  rw [← sum_sub_distrib]
  refine norm_correction_le hY hq hqs _ ?_ ?_
  · intro n hn hbad
    rw [primeWeight_eq]
    by_cases hp : n.Prime
    · have hc : n.Coprime q := by
        by_contra h
        exact hbad (mem_filter.mpr ⟨hn, hp.prime.isPrimePow, Or.inr h⟩)
      rw [ite_eq_left hp, ite_eq_left hc, sub_self]
    · have hpp : ¬ IsPrimePow n := fun h => hbad (mem_filter.mpr ⟨hn, h, Or.inl hp⟩)
      rw [ite_eq_right hp, vonMangoldt_eq_zero_iff.mpr hpp]
      split <;> simp
  · intro n hn
    have hnW := (mem_filter.mp hn).1
    have hbound := norm_kernel_mangoldt_le hY hnW w α
    rw [primeWeight_eq]
    have hlog : 0 ≤ 2 * Real.log Y := mul_nonneg (by norm_num) (Real.log_nonneg (by linarith))
    by_cases hp : n.Prime
    · by_cases hc : n.Coprime q
      · rw [ite_eq_left hp, ite_eq_left hc, sub_self, norm_zero]
        exact hlog
      · rw [ite_eq_left hp, ite_eq_right hc, sub_zero]
        exact hbound
    · by_cases hc : n.Coprime q
      · rw [ite_eq_right hp, ite_eq_left hc, Complex.ofReal_zero, mul_zero, zero_sub, norm_neg]
        exact hbound
      · rw [ite_eq_right hp, ite_eq_right hc, Complex.ofReal_zero, mul_zero, sub_zero, norm_zero]
        exact hlog

/-- The `Λ` sum twisted by a character at its current level. -/
def levelSum {q : ℕ} (w : Cutoff) (Y β : ℝ) (χ : DirichletCharacter ℂ q) : ℂ :=
  ∑ n ∈ window Y, archWindowKernel w.w Y β n * ((vonMangoldt n : ℂ) * χ (n : ZMod q))

/-- Replacing a lifted character by its primitive source only costs terms
whose prime base divides the modulus. We bound them by the same correction majorant. -/
theorem imprimitive_correction_le (w : Cutoff) {Y : ℝ} (hY : 4 ≤ Y) (β : ℝ)
    {q : ℕ} [NeZero q] (hqs : (q : ℝ) ≤ Real.sqrt Y) (χ : DirichletCharacter ℂ q) :
    ‖levelSum w Y β χ - levelSum w Y β χ.primitiveCharacter‖ ≤
      (22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2 := by
  classical
  have hunit (n : ℕ) (hn : n.Coprime q) : χ (n : ZMod q) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
    have hi : IsCoprime (n : ℤ) (q : ℤ) := by
      simpa only [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast] using hn
    simpa only [Int.cast_natCast] using (χ.primitiveCharacter_apply_of_isCoprime hi).symm
  unfold levelSum
  rw [← sum_sub_distrib]
  refine norm_correction_le hY (NeZero.pos q) hqs _ ?_ ?_
  · intro n hn hb
    by_cases hc : n.Coprime q
    · rw [hunit n hc, sub_self]
    · have hnpp : ¬ IsPrimePow n := fun hpp => hb (mem_filter.mpr ⟨hn, hpp, Or.inr hc⟩)
      rw [vonMangoldt_eq_zero_iff.mpr hnpp]
      simp
  · intro n hn
    have hbound := norm_kernel_mangoldt_le hY (mem_filter.mp hn).1 w β
    by_cases hc : n.Coprime q
    · rw [hunit n hc, sub_self, norm_zero]
      exact (norm_nonneg _).trans hbound
    · rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hc), mul_zero, mul_zero, zero_sub, norm_neg,
        ← mul_assoc, norm_mul]
      simpa only [mul_one] using mul_le_mul hbound (χ.primitiveCharacter.norm_le_one _)
        (norm_nonneg _) (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))

/-- The window kernel used by I3 and the one used in the conductor-energy
module have identical normalization. -/
theorem archWindowI_eq_I (w : Cutoff) (Y β : ℝ) : archWindowI w.w Y β = E8.Archimedes.I w Y β := by
  simp only [archWindowI, E8.Archimedes.I, E8.Archimedes.plusFourier, archWindowKernel,
    E8.Archimedes.mainInput, circleExp_eq_ee]

theorem archWindowF_eq_Fρ (w : Cutoff) (Y β : ℝ) (ρ : ℂ) :
    archWindowF w.w Y β ρ = E8.Archimedes.Fρ w Y ρ β := by
  simp only [archWindowF, E8.Archimedes.Fρ, E8.Archimedes.plusFourier, archWindowKernel,
    E8.Archimedes.zeroInput, E8.Archimedes.mainInput, circleExp_eq_ee]
  apply integral_congr_ae
  exact ae_of_all _ (fun t => by ring)

/-- The coefficient of a level-`q` character in the additive-phase expansion. -/
def characterCoeff {q : ℕ} (a : ℕ) (χ : DirichletCharacter ℂ q) : ℂ :=
  χ (a : ZMod q) * E8.Gauss.gaussRange q χ⁻¹ / (q.totient : ℂ)

private theorem stdAddChar_nat_eq {q : ℕ} [NeZero q] (b : ℕ) :
    ZMod.stdAddChar (b : ZMod q) = circleExp ((b : ℝ) / q) := by
  have he := ZMod.stdAddChar_coe (N := q) (b : ℤ)
  simp only [Int.cast_natCast] at he
  rw [he, circleExp]
  congr 1
  push_cast
  ring

/-- Character inversion for a reduced numerator and a unit residue `n`. -/
theorem character_phase {q : ℕ} [NeZero q] {a n : ℕ} (ha : a.Coprime q) (hn : n.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * χ (n : ZMod q)) =
      circleExp ((a : ℝ) * (n : ℝ) / q) := by
  classical
  let haU := (ZMod.isUnit_iff_coprime a q).mpr ha
  let hnU := (ZMod.isUnit_iff_coprime n q).mpr hn
  have h := E8.Gauss.gauss_character_expansion q (haU.unit * hnU.unit)
  simp only [Units.val_mul, haU.unit_spec, hnU.unit_spec, map_mul] at h
  have hf : (q.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  unfold characterCoeff
  simp_rw [E8.Gauss.gaussRange_eq_gaussSum, div_mul_eq_mul_div, ← sum_div]
  have he : (∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar * χ (n : ZMod q)) =
      ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q) * χ (n : ZMod q) * gaussSum χ⁻¹ ZMod.stdAddChar := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [he, h, mul_div_cancel_left₀ _ hf, ← Nat.cast_mul, stdAddChar_nat_eq]
  push_cast
  rfl

/-- Exact finite expansion of the coprime von Mangoldt sum on the arc. -/
theorem reducedMangoldt_character_sum (w : Cutoff) (Y β : ℝ) {q : ℕ} [NeZero q] {a : ℕ}
    (ha : a.Coprime q) : reducedMangoldt w Y ((a : ℝ) / q + β) q =
      ∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * levelSum w Y β χ := by
  classical
  unfold reducedMangoldt levelSum
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases hn : n.Coprime q
  · rw [ite_eq_left hn]
    have h := character_phase ha hn
    let K := archWindowKernel w.w Y β n * (vonMangoldt n : ℂ)
    have he : archWindowKernel w.w Y ((a : ℝ) / q + β) n * (vonMangoldt n : ℂ) =
        K * circleExp ((a : ℝ) * (n : ℝ) / q) := by
      unfold K archWindowKernel
      simp only [circleExp_eq_ee]
      rw [show ((a : ℝ) / q + β) * (n : ℝ) = β * (n : ℝ) + (a : ℝ) * (n : ℝ) / q by ring,
        E5.ee_add]
      ring
    rw [he, ← h, mul_sum]
    exact sum_congr rfl (fun _ _ => by dsimp [K]; ring)
  · rw [ite_eq_right hn]
    symm
    exact sum_eq_zero fun χ _ => by
      rw [χ.map_nonunit (mt (ZMod.isUnit_iff_coprime n q).mp hn), mul_zero, mul_zero, mul_zero]

/-- The total absolute coefficient is at most `√φ(q)`. -/
theorem sum_norm_characterCoeff_le {q : ℕ} [NeZero q] (a : ℕ) :
    ∑ χ : DirichletCharacter ℂ q, ‖characterCoeff a χ‖ ≤ Real.sqrt (q.totient : ℝ) := by
  refine (sum_le_sum ?_).trans (E8.Gauss.sum_gauss_normalized_le q)
  intro χ _
  rw [characterCoeff, norm_div, norm_mul, Complex.norm_natCast, E8.Gauss.gaussRange_eq_gaussSum,
    χ.norm_gaussSum_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)

private theorem gaussRange_principal (q : ℕ) [NeZero q] :
    E8.Gauss.gaussRange q (1 : DirichletCharacter ℂ q) = (moebius q : ℂ) := by
  have h := E8.Gauss.gaussRange_changeLevel_mul 1 q (by decide) (NeZero.pos q) (1 : DirichletCharacter ℂ 1)
  have hu : (q : ZMod 1) = 1 := Subsingleton.elim _ _
  have hG : E8.Gauss.gaussRange 1 (1 : DirichletCharacter ℂ 1) = 1 := by
    simp [E8.Gauss.gaussRange, E5.ee_zero]
  have he : E8.Gauss.gaussRange (1 * q) (1 : DirichletCharacter ℂ (1 * q)) =
      (moebius q : ℂ) * (1 : DirichletCharacter ℂ 1) (q : ZMod 1) *
        E8.Gauss.gaussRange 1 (1 : DirichletCharacter ℂ 1) := by
    rwa [map_one] at h
  have hcast (x y : ℕ) (hxy : x = y) :
      E8.Gauss.gaussRange x (1 : DirichletCharacter ℂ x) =
      E8.Gauss.gaussRange y (1 : DirichletCharacter ℂ y) := by subst y; rfl
  rw [← hcast (1 * q) q (Nat.one_mul q), he, hu, map_one, mul_one, hG, mul_one]

/-- The sole conductor-one main term combines to `μ(q)/φ(q)`. -/
theorem summed_principalCoeff {q : ℕ} [NeZero q] {a : ℕ} (ha : a.Coprime q) :
    (∑ χ : DirichletCharacter ℂ q, characterCoeff a χ *
      (if χ.conductor = 1 then (1 : ℂ) else 0)) = E8.ConductorEnergy.principalCoeff q := by
  classical
  rw [sum_eq_single (1 : DirichletCharacter ℂ q)]
  · have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).mpr ha
    simp [conductor_one, characterCoeff, MulChar.one_apply hu,
      gaussRange_principal, E8.ConductorEnergy.principalCoeff]
  · intro χ _ hχ
    rw [ite_eq_right ((eq_one_iff_conductor_eq_one).not.mp hχ), mul_zero]
  · simp

/-- The positive conductor selects the precise primitive character for I3. -/
def conductorPos {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) : ℕ+ :=
  ⟨χ.conductor, Nat.pos_of_ne_zero χ.conductor_ne_zero⟩

/-- A witness that each character's entire height-truncated zero set is finite. -/
abbrev ZeroFamily (q : ℕ) [NeZero q] (T : ℝ) :=
  ∀ χ : DirichletCharacter ℂ q,
    (truncatedDirichletZeros (r := conductorPos χ) χ.primitiveCharacter T).Finite

/-- Exact truncated sum for the primitive source of `χ`, without a real-part cutoff. -/
def allZeroKernel {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (w : Cutoff) (Y β : ℝ) {T : ℝ}
    (hZ : (truncatedDirichletZeros (r := conductorPos χ) χ.primitiveCharacter T).Finite) : ℂ :=
  ∑ ρ ∈ hZ.toFinset, (dirichletZeroMultiplicity (r := conductorPos χ) χ.primitiveCharacter ρ : ℂ) *
    archWindowF w.w Y β ρ

/-- The pointwise major approximation, including every zero up to height `T`. -/
def majorApprox {q : ℕ} [NeZero q] (w : Cutoff) (Y β : ℝ) (a : ℕ) {T : ℝ}
    (Z : ZeroFamily q T) : ℂ :=
  E8.ConductorEnergy.principalCoeff q * archWindowI w.w Y β -
    ∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * allZeroKernel χ w Y β (Z χ)

/-- Pointwise expansion before specializing `T` and the major-arc cutoff.
The explicit-formula and finite correction terms are displayed separately. -/
theorem pointwise_expansion_general (hI3 : I3) (w : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y T β : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
      4 ≤ Y → 2 ≤ T → T ≤ Y / 2 → (q : ℝ) ≤ Real.sqrt Y → a.Coprime q →
      ∃ Z : ZeroFamily q T,
        ‖primeSum w Y ((a : ℝ) / q + β) - majorApprox w Y β a Z‖ ≤
          (22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2 + Real.sqrt (q.totient : ℝ) *
            ((22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2 +
              C * (Y / T) * (1 + Y * |β|) * Real.log Y ^ 2) := by
  classical
  have hw₁ : ContDiff ℝ 1 w.w := w.smooth.of_le (by simp)
  have hs : Function.support w.w ⊆ Set.Icc (1 / 2 : ℝ) 3 := by
    intro t ht
    by_contra hn
    exact ht (w.zero_off _ hn)
  have hnorm (t : ℝ) : ‖w.w t‖ ≤ 1 := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (w.nonneg _)] using w.le_one t
  obtain ⟨C, hC, hExplicit⟩ := explicitFormula_archWindow hI3 w.w hw₁ hs hnorm
  refine ⟨C, hC, fun Y T β q _ a hY hT hTY hqs ha => ?_⟩
  let Eimp := (22 / Real.log 2) * Real.sqrt Y * Real.log Y ^ 2
  let EIF := C * (Y / T) * (1 + Y * |β|) * Real.log Y ^ 2
  let δ := fun χ : DirichletCharacter ℂ q => if χ.conductor = 1 then (1 : ℂ) else 0
  have hqY : (q : ℝ) ≤ Y := hqs.trans ((Real.sqrt_le_iff).2 ⟨by linarith, by nlinarith⟩)
  have hdata (χ : DirichletCharacter ℂ q) :
      ∃ hZ : (truncatedDirichletZeros (r := conductorPos χ) χ.primitiveCharacter T).Finite,
        ‖levelSum w Y β χ.primitiveCharacter -
          (δ χ * archWindowI w.w Y β - allZeroKernel χ w Y β hZ)‖ ≤ EIF := by
    have hrq : (χ.conductor : ℝ) ≤ (q : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos q) χ.conductor_dvd_level
    obtain ⟨hZ, h⟩ := hExplicit (conductorPos χ) χ.primitiveCharacter χ.primitiveCharacter_isPrimitive
      Y T β hT hTY (hrq.trans hqY)
    refine ⟨hZ, ?_⟩
    exact h
  choose Z hE using hdata
  refine ⟨Z, ?_⟩
  let M := fun χ : DirichletCharacter ℂ q => δ χ * archWindowI w.w Y β - allZeroKernel χ w Y β (Z χ)
  have hpoint (χ : DirichletCharacter ℂ q) : ‖levelSum w Y β χ - M χ‖ ≤ Eimp + EIF := by
    calc
      _ ≤ ‖levelSum w Y β χ - levelSum w Y β χ.primitiveCharacter‖ +
            ‖levelSum w Y β χ.primitiveCharacter - M χ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ _ := add_le_add (imprimitive_correction_le w hY β hqs χ) (hE χ)
  have hMain : (∑ χ : DirichletCharacter ℂ q, characterCoeff a χ * M χ) = majorApprox w Y β a Z := by
    unfold M majorApprox
    simp_rw [mul_sub, ← mul_assoc]
    rw [sum_sub_distrib, ← sum_mul, summed_principalCoeff ha]
  have hNonneg : 0 ≤ Eimp + EIF := (norm_nonneg _).trans (hpoint (1 : DirichletCharacter ℂ q))
  have hSum : ‖reducedMangoldt w Y ((a : ℝ) / q + β) q - majorApprox w Y β a Z‖ ≤
      Real.sqrt (q.totient : ℝ) * (Eimp + EIF) := by
    rw [reducedMangoldt_character_sum w Y β ha, ← hMain, ← sum_sub_distrib]
    simp_rw [← mul_sub]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ χ : DirichletCharacter ℂ q, ‖characterCoeff a χ‖ * (Eimp + EIF) := by
        exact sum_le_sum (fun χ _ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hpoint χ) (norm_nonneg _))
      _ = (∑ χ : DirichletCharacter ℂ q, ‖characterCoeff a χ‖) * (Eimp + EIF) := by rw [sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sum_norm_characterCoeff_le a) hNonneg
  calc
    _ ≤ ‖primeSum w Y ((a : ℝ) / q + β) - reducedMangoldt w Y ((a : ℝ) / q + β) q‖ +
          ‖reducedMangoldt w Y ((a : ℝ) / q + β) q - majorApprox w Y β a Z‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := add_le_add (prime_reduced_correction_le w hY _ (NeZero.pos q) hqs) hSum

/-- The paper's denominator exponent, height exponent, and resulting error exponent. -/
def θ : ℝ := 3 / 50

def heightExponent : ℝ := 79 / 500

def remainderExponent : ℝ := 1 - heightExponent + 3 * θ / 2

def paperCutoff (Y : ℝ) : ℝ := Y ^ θ

def paperHeight (Y : ℝ) : ℝ := Y ^ heightExponent

theorem paperCutoff_le_sqrt {Y : ℝ} (hY : 1 ≤ Y) : paperCutoff Y ≤ Real.sqrt Y := by
  rw [paperCutoff, Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hY (by norm_num [θ])

theorem paperHeight_le_half {Y : ℝ} (hY : 4 ≤ Y) : paperHeight Y ≤ Y / 2 := by
  calc
    _ ≤ Real.sqrt Y := by
      rw [paperHeight, Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num [heightExponent])
    _ ≤ _ := (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩

theorem paperHeight_ge_two {Y : ℝ} (hY : 128 ≤ Y) : 2 ≤ paperHeight Y := by
  have h : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ ((7 : ℕ) * heightExponent : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [heightExponent])
  rw [Real.rpow_one, Real.rpow_natCast_mul (by norm_num)] at h
  exact h.trans (Real.rpow_le_rpow (by norm_num) (by norm_num at *; linarith)
    (by norm_num [heightExponent]))

private theorem paper_arc_factors {Y β : ℝ} (hY : 4 ≤ Y) {q : ℕ} [NeZero q]
    (hq : (q : ℝ) ≤ paperCutoff Y) (hβ : |β| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y)) :
    (Real.sqrt Y ≤ Y ^ remainderExponent) ∧
    (Real.sqrt (q.totient : ℝ) * Real.sqrt Y ≤ Y ^ remainderExponent) ∧
    (Real.sqrt (q.totient : ℝ) * (Y / paperHeight Y) * (1 + Y * |β|) ≤ 3 * Y ^ remainderExponent) := by
  have hY0 : 0 < Y := by linarith
  have hY1 : 1 ≤ Y := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hP1 : 1 ≤ paperCutoff Y := Real.one_le_rpow hY1 (by norm_num [θ])
  have hφq : (q.totient : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hφ : Real.sqrt (q.totient : ℝ) ≤ Y ^ (θ / 2) := by
    refine (Real.sqrt_le_sqrt (hφq.trans hq)).trans_eq ?_
    rw [paperCutoff, Real.sqrt_eq_rpow, ← Real.rpow_mul hY0.le]
    congr 1
    ring
  have hb : 1 + Y * |β| ≤ 3 * paperCutoff Y := by
    have hmul : Y * |β| ≤ 2 * paperCutoff Y / (q : ℝ) := by
      refine (mul_le_mul_of_nonneg_left hβ hY0.le).trans_eq ?_
      field_simp
    have hdiv := div_le_self (show 0 ≤ 2 * paperCutoff Y by positivity) hq1
    linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [remainderExponent, heightExponent, θ])
  · calc
      _ ≤ Y ^ (θ / 2) * Real.sqrt Y := mul_le_mul_of_nonneg_right hφ (by positivity)
      _ = Y ^ (θ / 2 + 1 / 2 : ℝ) := by rw [Real.sqrt_eq_rpow, Real.rpow_add hY0]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num [remainderExponent, heightExponent, θ])
  · calc
      _ ≤ Y ^ (θ / 2) * (Y / paperHeight Y) * (3 * paperCutoff Y) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right hφ (by positivity [show 0 < paperHeight Y from by unfold paperHeight; positivity])
        · exact hb
        · positivity
        · unfold paperHeight; positivity
      _ = _ := by
        have hratio : Y / paperHeight Y = Y ^ (1 - heightExponent) := by
          rw [paperHeight, Real.rpow_sub hY0, Real.rpow_one]
        rw [hratio, paperCutoff, remainderExponent]
        have he : (1 - heightExponent + 3 * θ / 2 : ℝ) = (θ / 2 + (1 - heightExponent)) + θ := by ring
        rw [he, Real.rpow_add hY0, Real.rpow_add hY0]
        ring

/-- **Pointwise major-arc formula (all zeros).** The only external input is I3.
For the paper's `P=Y^(3/50)` and `T=Y^(79/500)`, the remainder is bounded by
`C Y^(1-79/500+3*(3/50)/2) log² Y`, with no zero removed or estimated. -/
theorem pointwise_majorArc (hI3 : I3) (w : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y β : ℝ) (q : ℕ) [NeZero q] (a : ℕ),
      128 ≤ Y → (q : ℝ) ≤ paperCutoff Y → a.Coprime q →
      |β| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y) →
      ∃ Z : ZeroFamily q (paperHeight Y),
        ‖primeSum w Y ((a : ℝ) / q + β) - majorApprox w Y β a Z‖ ≤
          C * Y ^ remainderExponent * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hGen⟩ := pointwise_expansion_general hI3 w
  let C₀ : ℝ := 22 / Real.log 2
  have hC₀ : 0 ≤ C₀ := div_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  refine ⟨2 * C₀ + 3 * C, by positivity, fun Y β q _ a hY hq ha hβ => ?_⟩
  have hY4 : 4 ≤ Y := by linarith
  obtain ⟨Z, hGen⟩ := hGen Y (paperHeight Y) β q a hY4 (paperHeight_ge_two hY)
    (paperHeight_le_half hY4) (hq.trans (paperCutoff_le_sqrt (by linarith))) ha
  refine ⟨Z, hGen.trans ?_⟩
  obtain ⟨hU, hW, hE⟩ := paper_arc_factors hY4 hq hβ
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU hC₀) (sq_nonneg (Real.log Y))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW hC₀) (sq_nonneg (Real.log Y))
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE hC.le) (sq_nonneg (Real.log Y))
  dsimp [C₀] at *
  linarith

/-- The cutoff vanishes at the left endpoint by continuity from outside its support. -/
theorem cutoff_left_zero (w : Cutoff) : w.w (1 / 2) = 0 := by
  have hclosed : IsClosed {x : ℝ | w.w x = 0} := isClosed_eq w.smooth.continuous continuous_const
  have hsub : Set.Iio (1 / 2 : ℝ) ⊆ {x : ℝ | w.w x = 0} := by
    intro x hx
    exact w.zero_off x (fun h => (not_lt_of_ge h.1) hx)
  apply closure_minimal hsub hclosed
  rw [closure_Iio]
  exact Set.mem_Iic.mpr (le_refl (1 / 2 : ℝ))

/-- The finite definition is exactly the paper's full positive-prime sum. -/
theorem primeSum_eq_tsum (w : Cutoff) {Y : ℝ} (hY : 0 < Y) (α : ℝ) :
    primeSum w Y α = ∑' n : ℕ, archWindowKernel w.w Y α n * (primeWeight n : ℂ) := by
  unfold primeSum
  symm
  apply tsum_eq_sum
  intro n hn
  have hwin : (n : ℝ) ∉ Set.Ioc (Y / 2) (3 * Y) := by
    intro h
    exact hn (mem_Ioc.mpr ⟨(Nat.floor_lt (by positivity)).mpr h.1,
      (Nat.le_floor_iff (by positivity)).mpr h.2⟩)
  have hz : w.w ((n : ℝ) / Y) = 0 := by
    by_cases hi : (n : ℝ) ∈ E8.Archimedes.inputWindow Y
    · have he : (n : ℝ) = Y / 2 := by
        apply le_antisymm _ hi.1
        exact le_of_not_gt (fun hh => hwin ⟨hh, hi.2⟩)
      rw [he, show Y / 2 / Y = 1 / 2 by field_simp, cutoff_left_zero]
    · have h := E8.Archimedes.mainInput_zero_off w hY hi
      change ((w.w ((n : ℝ) / Y) : ℝ) : ℂ) = 0 at h
      exact_mod_cast h
  simp [archWindowKernel, hz]

/-- The coefficient in this expansion is precisely the induced coefficient
used by the zero-conductor energy bound. -/
theorem characterCoeff_eq_zeroCoeff {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (a : ℕ) :
    characterCoeff a χ = E8.Gauss.zeroCoeff χ.primitiveCharacter q a := by
  unfold characterCoeff E8.Gauss.zeroCoeff
  rw [dite_eq_left χ.conductor_dvd_level, MonoidHom.map_inv, changeLevel_primitiveCharacter]

/-- Choose the height-truncated zero family once for each `Y,q`, independently
of the arc numerator and beta coordinate. This form is convenient for integration. -/
theorem pointwise_majorArc_fixed_zeros (hI3 : I3) (w : Cutoff) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ) (q : ℕ) [NeZero q],
      128 ≤ Y → (q : ℝ) ≤ paperCutoff Y →
      ∃ Z : ZeroFamily q (paperHeight Y), ∀ (β : ℝ) (a : ℕ),
        a.Coprime q → |β| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y) →
        ‖primeSum w Y ((a : ℝ) / q + β) - majorApprox w Y β a Z‖ ≤
          C * Y ^ remainderExponent * Real.log Y ^ 2 := by
  obtain ⟨C, hC, hArc⟩ := pointwise_majorArc hI3 w
  refine ⟨C, hC, fun Y q _ hY hq => ?_⟩
  have h0 : |(0 : ℝ)| ≤ 2 * paperCutoff Y / ((q : ℝ) * Y) := by
    rw [abs_zero]
    unfold paperCutoff
    positivity
  obtain ⟨Z, _⟩ := hArc Y 0 q 1 hY hq (Nat.coprime_one_left q) h0
  refine ⟨Z, fun β a ha hβ => ?_⟩
  obtain ⟨Z', he⟩ := hArc Y β q a hY hq ha hβ
  exact (Subsingleton.elim Z' Z) ▸ he

end

end E8.CharacterMajor
