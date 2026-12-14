import E2.WG2

/-!
# Proposition 6.16(ii), part 3: the doubling-orbit inequality

For `ℓ < 2^s` put `Z_i = e(2^i ℓ / 2^s)` and let `trans s ℓ` count the `k < s − 1` where bits `k` and
`k + 1` of `ℓ` differ. Each such `k` gives `Re Z_{s−2−k} ≤ 0` (the orbit point lies in `[1/4, 3/4)`), so
`Σ_{i<s} Re Z_i ≤ s − trans` (`sum_re_le`). With `Z_i² = Z_{i+1}`, `Z_s = 1` the orbit mean `M`,
`R = |M|` satisfies `R |1 − M| ≤ 1 − R² + 2/s`, hence `R² (1 + 2δ) ≤ (1 + 2/s)²` whenever
`trans ≥ δ s` (`orbit_bound`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks

/-! ## The abstract inequality -/

theorem orbit_abstract (s : ℕ) (hs : 1 ≤ s) (Z : ℕ → ℂ) (hn : ∀ i, ‖Z i‖ = 1)
    (hsq : ∀ i, Z (i + 1) = Z i ^ 2) (hZs : Z s = 1) (δ : ℝ)
    (hre : ∑ i ∈ range s, (Z i).re ≤ s * (1 - δ)) :
    ‖(∑ i ∈ range s, Z i) / s‖ ^ 2 * (1 + 2 * δ) ≤ (1 + 2 / s) ^ 2 := by
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  set S1 := ∑ i ∈ range s, Z i with hS1
  set M := S1 / (s : ℂ) with hM
  set R := ‖M‖ with hR
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  have hS1M : S1 = s * M := by rw [hM]; field_simp
  -- `R ≤ 1`
  have hR1 : R ≤ 1 := by
    rw [hR, hM, norm_div, Complex.norm_natCast, div_le_one hs0]
    calc ‖S1‖ ≤ ∑ i ∈ range s, ‖Z i‖ := norm_sum_le _ _
      _ = s := by simp [hn]
  have hR0 : 0 ≤ R := norm_nonneg _
  -- `S2 = S1 + 1 − Z 0`
  have hS2 : ∑ i ∈ range s, Z i ^ 2 = S1 + 1 - Z 0 := by
    have h1 : ∑ i ∈ range s, Z i ^ 2 = ∑ i ∈ range s, Z (i + 1) :=
      Finset.sum_congr rfl (fun i _ => (hsq i).symm)
    have h2 := Finset.sum_range_succ' Z s
    have h3 := Finset.sum_range_succ Z s
    rw [h1]; rw [hZs] at h3; rw [hS1]; linear_combination h2.symm.trans h3
  -- `Σ (Z − M)² = S2 − s M²`
  have hV : ∑ i ∈ range s, (Z i - M) ^ 2 = (S1 + 1 - Z 0) - s * M ^ 2 := by
    have : ∑ i ∈ range s, (Z i - M) ^ 2 = ∑ i ∈ range s, Z i ^ 2 - 2 * M * S1 + s * M ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, hS1, Finset.mul_sum]
      apply congrArg₂ _ (congrArg₂ _ rfl (Finset.sum_congr rfl (fun i _ => by ring))) rfl
    rw [this, hS2, hS1M]; ring
  -- `‖Σ (Z − M)²‖ ≤ s (1 − R²)`
  have hVn : ‖∑ i ∈ range s, (Z i - M) ^ 2‖ ≤ s * (1 - R ^ 2) := by
    calc ‖∑ i ∈ range s, (Z i - M) ^ 2‖ ≤ ∑ i ∈ range s, ‖Z i - M‖ ^ 2 := by
          refine (norm_sum_le _ _).trans (le_of_eq ?_)
          apply Finset.sum_congr rfl; intro i _; rw [norm_pow]
      _ = ∑ i ∈ range s, (1 - 2 * (Z i * (starRingEnd ℂ) M).re + R ^ 2) := by
          apply Finset.sum_congr rfl; intro i _
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
            Complex.normSq_eq_norm_sq, hn i, hR]; ring
      _ = s - 2 * (S1 * (starRingEnd ℂ) M).re + s * R ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, mul_one, ← Finset.mul_sum, hS1,
            Finset.sum_mul, Complex.re_sum]
      _ = s * (1 - R ^ 2) := by
          rw [hS1M, mul_assoc, Complex.mul_conj, ← Complex.ofReal_natCast]
          rw [show ((s : ℝ) : ℂ) * ((Complex.normSq M : ℝ) : ℂ) = ((s * Complex.normSq M : ℝ) : ℂ) by
            push_cast; ring, Complex.ofReal_re, Complex.normSq_eq_norm_sq, ← hR]
          ring
  -- `R |1 − M| ≤ 1 − R² + 2/s`
  have hkey : R * ‖1 - M‖ ≤ 1 - R ^ 2 + 2 / s := by
    have h1 : (s : ℂ) * M - s * M ^ 2 = ((S1 + 1 - Z 0) - s * M ^ 2) + (Z 0 - 1) := by
      rw [hS1M]; ring
    have h2 : ‖(s : ℂ) * M - s * M ^ 2‖ ≤ s * (1 - R ^ 2) + 2 := by
      rw [h1]
      refine (norm_add_le _ _).trans ?_
      have : ‖Z 0 - 1‖ ≤ 2 := by
        calc ‖Z 0 - 1‖ ≤ ‖Z 0‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [hn 0, norm_one]; norm_num
      rw [← hV]; linarith
    have h3 : ‖(s : ℂ) * M - s * M ^ 2‖ = s * (R * ‖1 - M‖) := by
      rw [show (s : ℂ) * M - s * M ^ 2 = s * (M * (1 - M)) by ring, norm_mul, norm_mul,
        Complex.norm_natCast]
    rw [h3] at h2
    have : s * (R * ‖1 - M‖) ≤ s * (1 - R ^ 2 + 2 / s) := by
      rw [mul_add, mul_div_cancel₀ _ hs0.ne']; linarith
    exact le_of_mul_le_mul_left this hs0
  -- `2δ ≤ 1 − R² + |1 − M|²`
  have hReM : M.re ≤ 1 - δ := by
    rw [hM, Complex.div_natCast_re, hS1, Complex.re_sum, div_le_iff₀ hs0]; linarith
  have hid : ‖1 - M‖ ^ 2 = 1 - 2 * M.re + R ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_one, Complex.normSq_eq_norm_sq,
      ← hR]; simp; ring
  have h2δ : 2 * δ ≤ 1 - R ^ 2 + ‖1 - M‖ ^ 2 := by rw [hid]; linarith
  -- combine
  have hs2 : 0 ≤ 2 / (s : ℝ) := by positivity
  have hRt : 0 ≤ R * ‖1 - M‖ := mul_nonneg hR0 (norm_nonneg _)
  have hA : (R * ‖1 - M‖) ^ 2 ≤ (1 - R ^ 2 + 2 / s) ^ 2 := pow_le_pow_left₀ hRt hkey 2
  have hR2 : R ^ 2 ≤ 1 := by nlinarith
  have hB : R ^ 2 * (2 * δ) ≤ R ^ 2 * (1 - R ^ 2) + (R * ‖1 - M‖) ^ 2 := by
    have := mul_le_mul_of_nonneg_left h2δ (sq_nonneg R)
    nlinarith
  have hC : R ^ 2 * (1 - R ^ 2) + (1 - R ^ 2 + 2 / s) ^ 2 ≤ 1 - R ^ 2 + 4 / s + 4 / s ^ 2 := by
    have e : R ^ 2 * (1 - R ^ 2) + (1 - R ^ 2 + 2 / s) ^ 2 =
        (1 - R ^ 2) + 4 * (1 - R ^ 2) / s + 4 / s ^ 2 := by field_simp; ring
    rw [e]
    have : 4 * (1 - R ^ 2) / s ≤ 4 / s := by
      apply div_le_div_of_nonneg_right _ hs0.le; nlinarith [sq_nonneg R]
    linarith
  have e2 : (1 + 2 / (s : ℝ)) ^ 2 = 1 + 4 / s + 4 / s ^ 2 := by field_simp; ring
  rw [e2]
  nlinarith

/-! ## The doubling orbit of a frequency -/

/-- `Z_i = e(2^i ℓ / 2^s)`. -/
noncomputable def orb (s ℓ i : ℕ) : ℂ := ee (((2 ^ i * ℓ : ℕ) : ℝ) / (2 ^ s : ℝ))

/-- Number of `k < s − 1` where bits `k` and `k + 1` of `ℓ` differ. -/
def trans (s ℓ : ℕ) : ℕ := ((range (s - 1)).filter (fun k => ℓ.testBit k ≠ ℓ.testBit (k + 1))).card

theorem ee_nat (n : ℕ) : ee n = 1 := by
  have := ee_add_int 0 n
  simp only [zero_add, Int.cast_natCast] at this
  rw [this]; simp [ee]

theorem orb_sq (s ℓ i : ℕ) : orb s ℓ (i + 1) = orb s ℓ i ^ 2 := by
  unfold orb
  rw [sq, ← ee_add]; congr 1; push_cast; ring

theorem orb_s (s ℓ : ℕ) : orb s ℓ s = 1 := by
  unfold orb
  have : ((2 ^ s * ℓ : ℕ) : ℝ) / (2 ^ s : ℝ) = (ℓ : ℝ) := by push_cast; field_simp
  rw [this, ee_nat]

theorem norm_orb (s ℓ i : ℕ) : ‖orb s ℓ i‖ = 1 := norm_ee _

theorem re_ee (t : ℝ) : (ee t).re = Real.cos (2 * Real.pi * t) := by
  unfold ee
  rw [show (2 : ℂ) * (Real.pi : ℂ) * I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

theorem orb_re_nonpos (s ℓ k : ℕ) (hk : k + 1 < s) (hb : ℓ.testBit k ≠ ℓ.testBit (k + 1)) :
    (orb s ℓ (s - 2 - k)).re ≤ 0 := by
  set i := s - 2 - k with hi
  set d := 2 ^ (s - 2) with hd
  have hsd : 2 ^ s = d * 4 := by rw [hd, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  set A := 2 ^ i * ℓ with hA
  set N := A % 2 ^ s with hN
  have hAN : A = N + 2 ^ s * (A / 2 ^ s) := (Nat.mod_add_div A (2 ^ s)).symm
  -- `N / d = (ℓ / 2^k) % 4`
  have h1 : N / d = A / d % 4 := by rw [hN, hsd, Nat.mod_mul_right_div_self]
  have h2 : A / d = ℓ / 2 ^ k := by
    rw [hA, hd, show s - 2 = i + k by omega, pow_add, Nat.mul_div_mul_left _ _ (by positivity)]
  set w := ℓ / 2 ^ k with hw
  have hb0 : ℓ.testBit k = decide (w % 2 = 1) := by
    rw [← Nat.testBit_zero, hw, Nat.testBit_div_two_pow, zero_add]
  have hb1 : ℓ.testBit (k + 1) = decide (w / 2 % 2 = 1) := by
    have : ℓ.testBit (k + 1) = w.testBit 1 := by rw [hw, Nat.testBit_div_two_pow]; congr 1; omega
    rw [this, Nat.testBit_succ, Nat.testBit_zero]
  have hw4 : w % 4 = w % 2 + 2 * (w / 2 % 2) := by omega
  have hw12 : w % 4 = 1 ∨ w % 4 = 2 := by
    rw [hb0, hb1] at hb
    by_contra hc
    apply hb
    rw [decide_eq_decide]
    omega
  have hd0 : 0 < d := by positivity
  have hNd : 1 ≤ N / d ∧ N / d ≤ 2 := by rw [h1, h2]; omega
  have hlo : d ≤ N := by
    have := (Nat.le_div_iff_mul_le hd0).mp hNd.1; omega
  have hhi : N < 3 * d := (Nat.div_lt_iff_lt_mul hd0).mp (by omega)
  -- the orbit point
  have horb : orb s ℓ i = ee ((N : ℝ) / (2 ^ s : ℝ)) := by
    unfold orb
    obtain ⟨q, hq⟩ : ∃ q, A = N + 2 ^ s * q := ⟨_, hAN⟩
    have : ((2 ^ i * ℓ : ℕ) : ℝ) / (2 ^ s : ℝ) = (N : ℝ) / (2 ^ s : ℝ) + ((q : ℤ) : ℝ) := by
      rw [show 2 ^ i * ℓ = A from rfl, hq]
      push_cast; field_simp
    rw [this, ee_add_int]
  rw [horb, re_ee]
  have hdR : (2 ^ s : ℝ) = (d : ℝ) * 4 := by exact_mod_cast hsd
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd0
  have hloR : (d : ℝ) ≤ N := by exact_mod_cast hlo
  have hhiR : (N : ℝ) < 3 * d := by exact_mod_cast hhi
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · rw [hdR, ← sub_nonneg]
    have : 2 * Real.pi * ((N : ℝ) / (d * 4)) - Real.pi / 2 = Real.pi * (N - d) / (2 * d) := by
      field_simp; ring
    rw [this]; apply div_nonneg _ (by positivity); exact mul_nonneg Real.pi_pos.le (by linarith)
  · rw [hdR, ← sub_nonneg]
    have : Real.pi + Real.pi / 2 - 2 * Real.pi * ((N : ℝ) / (d * 4)) = Real.pi * (3 * d - N) / (2 * d) := by
      field_simp; ring
    rw [this]; apply div_nonneg _ (by positivity); exact mul_nonneg Real.pi_pos.le (by linarith)

theorem sum_re_le (s ℓ : ℕ) : ∑ i ∈ range s, (orb s ℓ i).re ≤ s - trans s ℓ := by
  set Tset := (range (s - 1)).filter (fun k => ℓ.testBit k ≠ ℓ.testBit (k + 1)) with hT
  have hinj : Set.InjOn (fun k => s - 2 - k) (Tset : Set ℕ) := by
    intro a ha b hb hab
    simp only [hT, coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
    simp only at hab; omega
  set I := Tset.image (fun k => s - 2 - k) with hI
  have hIs : I ⊆ range s := by
    intro i hi
    simp only [hI, hT, mem_image, mem_filter, mem_range] at hi
    obtain ⟨k, ⟨hk, _⟩, rfl⟩ := hi
    simp only [mem_range]; omega
  have hIcard : I.card = trans s ℓ := by rw [hI, Finset.card_image_of_injOn hinj]; rfl
  rw [← Finset.sum_sdiff hIs]
  have hA : ∑ i ∈ I, (orb s ℓ i).re ≤ 0 := by
    apply Finset.sum_nonpos
    intro i hi
    simp only [hI, hT, mem_image, mem_filter, mem_range] at hi
    obtain ⟨k, ⟨hk, hb⟩, rfl⟩ := hi
    exact orb_re_nonpos s ℓ k (by omega) hb
  have hB : ∑ i ∈ range s \ I, (orb s ℓ i).re ≤ ((range s \ I).card : ℝ) := by
    calc ∑ i ∈ range s \ I, (orb s ℓ i).re ≤ ∑ i ∈ range s \ I, (1 : ℝ) := by
          apply Finset.sum_le_sum; intro i _
          exact (Complex.re_le_norm _).trans (le_of_eq (norm_orb s ℓ i))
      _ = ((range s \ I).card : ℝ) := by simp
  have hC : ((range s \ I).card : ℝ) = s - trans s ℓ := by
    rw [Finset.card_sdiff_of_subset hIs, Finset.card_range, hIcard]
    have : trans s ℓ ≤ s := by rw [← hIcard, ← Finset.card_range s]; exact Finset.card_le_card hIs
    push_cast [Nat.cast_sub this]; ring
  linarith

/-- **The doubling-orbit bound.** If `trans s ℓ ≥ δ s` then `R² (1 + 2δ) ≤ (1 + 2/s)²`. -/
theorem orbit_bound (s ℓ : ℕ) (hs : 1 ≤ s) (δ : ℝ) (hT : δ * s ≤ trans s ℓ) :
    ‖(∑ i ∈ range s, orb s ℓ i) / s‖ ^ 2 * (1 + 2 * δ) ≤ (1 + 2 / s) ^ 2 := by
  apply orbit_abstract s hs (orb s ℓ) (norm_orb s ℓ) (orb_sq s ℓ) (orb_s s ℓ) δ
  have := sum_re_le s ℓ
  linarith

end Erdos10.E2.WG
