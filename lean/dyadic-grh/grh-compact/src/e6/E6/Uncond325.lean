import Mathlib
import E6.Uncond

/-!
# Theorem 8.12, column `c = 3.25`: the second moment from the circle-method inputs

`S(α) = Σ_{p ∈ 𝒫} log p · e(pα)` over the primes `𝒫 = (X^{1-ε₀}, X]`, `G(α) = Σ_{a ∈ [1,L]} e(2^a α)`,
`f_k = |S|²|G|^{2k}`. Kernel-checked here:
* Parseval: `Σ_{n ≤ X} r'_k(n)² ≤ ∫_0^1 f_k` and `∫_0^1 f_1 = Σ_{(p,a),(p',b)} log p log p' [p + 2^a = p' + 2^b]`
  (`parseval`, `rp_sq_le_integral`, `integral_f1_eq`);
* the split `[0,1] = 𝔐 ∪ 𝔪`, `𝔪 = (𝔪 ∖ E) ∪ (𝔪 ∩ E)`, `E = {|G| > ρL}`, and `f_k ≤ (ρL)^{2k-2} f_1` off `E`;
* the assembly (`secondMoment_325`): with the inputs below, `Σ_{n ≤ X} r'_k(n)² ≤ 2XL^{2k}(1 + Δ_k + cρ^{2k-2} + o(1))`
  with `c = ½(3.3907 - 1)A₁ + ½(1 - θ) log 2 ≤ 3.25` at major-arc level `P = X^θ`, `θ = 4/9 - 1/1000`.

Named inputs (each with its citation): `MajorArcInput` (Pintz's explicit formula with `P₀ ≤ X^{4/9-ε}` and the
exceptional-zero treatment of Pintz–Ruzsa II, Cor. 1 and Lemma 1), `PairSieveInput` (Lichtman's 3.3907 via
Johnston–Trudgian, Prop. 2), `SingularAverageInput` (`A₁ = 2C₀R₀ ≤ 2·1.27845`), `MinorArcInput` (Vaughan),
`LargeValuesInput` (Pintz–Ruzsa I, §7, Cor. 2), `DiagonalInput` (prime number theorem).
-/

open Finset Filter MeasureTheory
open Erdos10.Explicit (IsRep)
open scoped Classical

namespace Erdos10.Uncond

/-! ## Exponential sums and Parseval -/

/-- `e(x) = exp(2πi x)`. -/
noncomputable def ex (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  unfold ex; rw [← Complex.exp_add]; push_cast; ring_nf

lemma norm_ex (x : ℝ) : ‖ex x‖ = 1 := by
  unfold ex
  rw [show 2 * (Real.pi : ℂ) * Complex.I * x = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma conj_ex (x : ℝ) : (starRingEnd ℂ) (ex x) = ex (-x) := by
  unfold ex
  rw [← Complex.exp_conj, map_mul, map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal,
    Complex.conj_ofReal, map_ofNat]
  push_cast; ring_nf

lemma continuous_ex (m : ℝ) : Continuous fun α : ℝ => ex (m * α) := by
  unfold ex; fun_prop

/-- `∫_0^1 e(mα) dα = [m = 0]` for `m ∈ ℤ`. -/
lemma integral_ex_int (m : ℤ) : ∫ α in (0 : ℝ)..1, ex (m * α) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp [ex]
  · have hc : (2 * Real.pi * Complex.I * m : ℂ) ≠ 0 := by
      have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [hpi, Complex.I_ne_zero, this]
    have e1 : ∀ α : ℝ, ex (m * α) = Complex.exp ((2 * Real.pi * Complex.I * m) * α) := by
      intro α; unfold ex; push_cast; ring_nf
    simp_rw [e1]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * Real.pi * Complex.I * m) * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * m) * ((1 : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I m
    rw [h1]; simp

/-- **Parseval** for a finite real-weighted family with integer frequencies:
`∫_0^1 |Σ_i w_i e(ν_i α)|² dα = Σ_{i,j} w_i w_j [ν_i = ν_j]`. -/
theorem parseval {ι : Type*} (s : Finset ι) (w : ι → ℝ) (ν : ι → ℤ) :
    ∫ α in (0 : ℝ)..1, ‖∑ i ∈ s, (w i : ℂ) * ex (ν i * α)‖ ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, if ν i = ν j then w i * w j else 0 := by
  have hpt : ∀ α : ℝ, ((‖∑ i ∈ s, (w i : ℂ) * ex (ν i * α)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ∑ j ∈ s, ((w i : ℂ) * (w j : ℂ)) * ex (((ν i : ℝ) - (ν j : ℝ)) * α) := by
    intro α
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [map_mul, Complex.conj_ofReal, conj_ex, mul_mul_mul_comm, ← ex_add]
    congr 2; ring
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [hpt]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    apply Continuous.intervalIntegrable
    exact continuous_finsetSum _ (fun j _ => continuous_const.mul (continuous_ex _)))]
  push_cast
  apply Finset.sum_congr rfl; intro i _
  rw [intervalIntegral.integral_finsetSum
    (f := fun j x => (w i : ℂ) * (w j : ℂ) * ex (((ν i : ℝ) - (ν j : ℝ)) * x))
    (fun j _ => (continuous_const.mul (continuous_ex _)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl; intro j _
  rw [intervalIntegral.integral_const_mul]
  have := integral_ex_int (ν i - ν j)
  push_cast at this
  rw [this]
  split_ifs with h1 h2 h2
  · simp
  · exact absurd (by exact_mod_cast sub_eq_zero.1 h1) h2
  · exact absurd (by rw [h2]; ring) h1
  · simp

lemma ex_sum {ι : Type*} (t : Finset ι) (x : ι → ℝ) : ex (∑ i ∈ t, x i) = ∏ i ∈ t, ex (x i) := by
  unfold ex; push_cast; rw [Finset.mul_sum, Complex.exp_sum]

/-! ## The sums `S`, `G` and the family behind `S·G^k` -/

/-- The primes `𝒫 = {p ≤ X : X^{1-ε₀} < p}`. -/
noncomputable def PP (ε₀ X : ℝ) : Finset ℕ :=
  (upTo X).filter fun p => p.Prime ∧ X ^ (1 - ε₀) < (p : ℝ)

/-- `S(α) = Σ_{p ∈ 𝒫} log p · e(pα)`. -/
noncomputable def SS (ε₀ X α : ℝ) : ℂ := ∑ p ∈ PP ε₀ X, (Real.log p : ℂ) * ex (p * α)

/-- `G(α) = Σ_{1 ≤ a ≤ L} e(2^a α)`. -/
noncomputable def GG (X α : ℝ) : ℂ := ∑ j : Fin (LL X), ex (((2 ^ ((j : ℕ) + 1) : ℕ) : ℝ) * α)

/-- `f_k(α) = |S(α)|² |G(α)|^{2k}`. -/
noncomputable def fk (k : ℕ) (ε₀ X α : ℝ) : ℝ := ‖SS ε₀ X α‖ ^ 2 * ‖GG X α‖ ^ (2 * k)

/-- `s(a) = Σ_i 2^{a_i + 1}`. -/
def sa {k L : ℕ} (a : Fin k → Fin L) : ℕ := ∑ i, 2 ^ ((a i : ℕ) + 1)

lemma GG_pow (k : ℕ) (X α : ℝ) :
    GG X α ^ k = ∑ a : Fin k → Fin (LL X), ex ((sa a : ℝ) * α) := by
  unfold GG sa
  rw [← Fin.prod_const, Finset.prod_univ_sum]
  rw [Fintype.piFinset_univ]
  apply Finset.sum_congr rfl; intro a _
  rw [← ex_sum]; congr 1; push_cast; rw [Finset.sum_mul]

/-- `S(α) G(α)^k = Σ_{(p, a)} log p · e((p + s(a)) α)`. -/
lemma SS_mul_GG_pow (k : ℕ) (ε₀ X α : ℝ) :
    SS ε₀ X α * GG X α ^ k = ∑ i ∈ PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X))),
      (Real.log i.1 : ℂ) * ex ((((i.1 + sa i.2 : ℕ) : ℤ) : ℝ) * α) := by
  rw [GG_pow, SS, Finset.sum_mul_sum, Finset.sum_product]
  apply Finset.sum_congr rfl; intro p _
  apply Finset.sum_congr rfl; intro a _
  rw [mul_assoc, ← ex_add]; congr 2; push_cast; ring

lemma fk_eq (k : ℕ) (ε₀ X α : ℝ) : fk k ε₀ X α = ‖SS ε₀ X α * GG X α ^ k‖ ^ 2 := by
  unfold fk; rw [norm_mul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2]

lemma continuous_SS (ε₀ X : ℝ) : Continuous (SS ε₀ X) := by
  unfold SS; exact continuous_finsetSum _ (fun p _ => continuous_const.mul (continuous_ex _))

lemma continuous_GG (X : ℝ) : Continuous (GG X) := by
  unfold GG; exact continuous_finsetSum _ (fun j _ => continuous_ex _)

lemma continuous_fk (k : ℕ) (ε₀ X : ℝ) : Continuous (fk k ε₀ X) := by
  unfold fk; exact ((continuous_SS ε₀ X).norm.pow 2).mul ((continuous_GG X).norm.pow _)

lemma fk_nonneg (k : ℕ) (ε₀ X α : ℝ) : 0 ≤ fk k ε₀ X α := by unfold fk; positivity

lemma norm_GG_le (X α : ℝ) : ‖GG X α‖ ≤ LL X := by
  unfold GG
  refine (norm_sum_le _ _).trans ?_
  simp [norm_ex]

/-- `∫_0^1 f_k = Σ_{(p,a),(p',a')} log p log p' [p + s(a) = p' + s(a')]`. -/
lemma integral_fk_eq (k : ℕ) (ε₀ X : ℝ) :
    ∫ α in (0 : ℝ)..1, fk k ε₀ X α = ∑ i ∈ PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X))),
      ∑ j ∈ PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X))),
        if ((i.1 + sa i.2 : ℕ) : ℤ) = ((j.1 + sa j.2 : ℕ) : ℤ) then Real.log i.1 * Real.log j.1 else 0 := by
  have h := parseval (PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X)))) (fun i => Real.log i.1)
    (fun i => ((i.1 + sa i.2 : ℕ) : ℤ))
  rw [← h]
  apply intervalIntegral.integral_congr
  intro α _
  simp only
  rw [fk_eq, SS_mul_GG_pow]

lemma rp_eq_sum (k : ℕ) (ε₀ X : ℝ) (n : ℕ) :
    rp k ε₀ X n = ∑ a : Fin k → Fin (LL X),
      if (n - sa a).Prime ∧ X ^ (1 - ε₀) < ((n - sa a : ℕ) : ℝ) then Real.log (n - sa a : ℕ) else 0 := by
  unfold rp shiftsU
  rw [List.map_map, Finset.sum_map_toList]
  rfl

/-- For `n ≤ X`: `r'_k(n) = Σ_{(p,a)} [p + s(a) = n] log p`. -/
lemma rp_eq_family (k : ℕ) (ε₀ X : ℝ) (hX : 0 ≤ X) (n : ℕ) (hn : n ∈ upTo X) :
    rp k ε₀ X n = ∑ i ∈ PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X))),
      if ((i.1 + sa i.2 : ℕ) : ℤ) = (n : ℤ) then Real.log i.1 else 0 := by
  rw [rp_eq_sum, Finset.sum_product_right]
  apply Finset.sum_congr rfl; intro a _
  have hn' := mem_Icc.1 hn
  by_cases hle : sa a ≤ n
  · have hiff : n - sa a ∈ PP ε₀ X ↔ ((n - sa a).Prime ∧ X ^ (1 - ε₀) < ((n - sa a : ℕ) : ℝ)) := by
      simp only [PP, upTo, mem_filter, mem_Icc]
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨⟨h.1.one_lt.le, by omega⟩, h⟩
    by_cases hmem : n - sa a ∈ PP ε₀ X
    · rw [if_pos (hiff.1 hmem), Finset.sum_eq_single_of_mem (n - sa a) hmem]
      · rw [if_pos (by dsimp only; congr 1; omega)]
      · intro p _ hne
        rw [if_neg]; intro h; apply hne; push_cast at h; omega
    · rw [if_neg (fun h => hmem (hiff.2 h))]
      symm; apply Finset.sum_eq_zero; intro p hp
      rw [if_neg]; intro h; push_cast at h
      apply hmem; rw [show n - sa a = p by omega]; exact hp
  · have hz : n - sa a = 0 := by omega
    rw [if_neg (by rw [hz]; exact fun h => Nat.not_prime_zero h.1)]
    symm; apply Finset.sum_eq_zero; intro p _
    rw [if_neg]; intro h; push_cast at h; omega

/-- **Parseval bound for the second moment**: `Σ_{n ≤ X} r'_k(n)² ≤ ∫_0^1 f_k`. -/
theorem rp_sq_le_integral (k : ℕ) (ε₀ X : ℝ) (hX : 0 ≤ X) :
    ∑ n ∈ upTo X, rp k ε₀ X n ^ 2 ≤ ∫ α in (0 : ℝ)..1, fk k ε₀ X α := by
  rw [integral_fk_eq]
  set F := PP ε₀ X ×ˢ (univ : Finset (Fin k → Fin (LL X)))
  set m : (ℕ × (Fin k → Fin (LL X))) → ℕ := fun i => i.1 + sa i.2
  set w : (ℕ × (Fin k → Fin (LL X))) → ℝ := fun i => Real.log i.1
  have hw : ∀ i, 0 ≤ w i := fun i => Real.log_natCast_nonneg _
  have h1 : ∀ n ∈ upTo X, rp k ε₀ X n ^ 2 =
      ∑ i ∈ F, ∑ j ∈ F, if m i = n ∧ m j = n then w i * w j else 0 := by
    intro n hn
    rw [rp_eq_family k ε₀ X hX n hn, sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    simp only [Nat.cast_inj]
    split_ifs <;> simp_all [m, w]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  apply Finset.sum_le_sum; intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum; intro j _
  simp only [Nat.cast_inj]
  by_cases hij : m i = m j
  · have e : ∀ n ∈ upTo X, (if m i = n ∧ m j = n then w i * w j else 0) =
        if m i = n then w i * w j else 0 := by
      intro n _; congr 1; apply propext; constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, hij ▸ h⟩
    rw [Finset.sum_congr rfl e, Finset.sum_ite_eq]
    change _ ≤ if m i = m j then w i * w j else 0
    rw [if_pos hij]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hw i) (hw j)
  · change _ ≤ if m i = m j then w i * w j else 0
    rw [if_neg hij]
    apply le_of_eq; apply Finset.sum_eq_zero; intro n _
    rw [if_neg]; rintro ⟨h1, h2⟩; exact hij (h1.trans h2.symm)

/-- `Σ_{p, p' ∈ 𝒫, p' - p = h} log p log p'`. -/
noncomputable def pairSum (ε₀ X : ℝ) (h : ℤ) : ℝ :=
  ∑ p ∈ PP ε₀ X, ∑ p' ∈ PP ε₀ X, if (p' : ℤ) - p = h then Real.log p * Real.log p' else 0

/-- `h(j, j') = 2^{j+1} - 2^{j'+1}`. -/
def hh (j j' : ℕ) : ℤ := 2 ^ (j + 1) - 2 ^ (j' + 1)

/-- **The one-power total**: `∫_0^1 f_1 = L Σ_{p ∈ 𝒫} log² p + Σ_{j ≠ j'} Σ_{p' - p = 2^{j+1} - 2^{j'+1}} log p log p'`. -/
theorem integral_f1_eq (ε₀ X : ℝ) :
    ∫ α in (0 : ℝ)..1, fk 1 ε₀ X α = (LL X : ℝ) * ∑ p ∈ PP ε₀ X, Real.log p ^ 2 +
      ∑ j : Fin (LL X), ∑ j' ∈ univ.erase j, pairSum ε₀ X (hh j j') := by
  rw [integral_fk_eq]
  set e := Equiv.funUnique (Fin 1) (Fin (LL X))
  have hsa : ∀ a : Fin 1 → Fin (LL X), sa a = 2 ^ ((e a : ℕ) + 1) := by
    intro a; simp [sa, e, Equiv.funUnique]
  -- reorder
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := PP ε₀ X) (t := (univ : Finset (Fin 1 → Fin (LL X))))]
  rw [Finset.sum_comm]
  -- now `Σ_a Σ_a' Σ_p Σ_p'`; reindex by `a ↦ a 0`
  have key : ∀ a a' : Fin 1 → Fin (LL X),
      (∑ p ∈ PP ε₀ X, ∑ p' ∈ PP ε₀ X,
        if (((p, a).1 + sa (p, a).2 : ℕ) : ℤ) = (((p', a').1 + sa (p', a').2 : ℕ) : ℤ) then
          Real.log (p, a).1 * Real.log (p', a').1 else 0) =
      if e a = e a' then ∑ p ∈ PP ε₀ X, Real.log p ^ 2 else pairSum ε₀ X (hh (e a) (e a')) := by
    intro a a'
    simp only [hsa]
    split_ifs with heq
    · rw [heq]
      apply Finset.sum_congr rfl; intro p _
      rw [Finset.sum_eq_single_of_mem p ‹_›]
      · rw [if_pos rfl, sq]
      · intro p' _ hne; rw [if_neg]; intro h; apply hne; push_cast at h; omega
    · unfold pairSum hh
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro p' _
      congr 1; apply propext; push_cast; constructor <;> intro h <;> linarith
  simp_rw [key]
  set F : Fin (LL X) → Fin (LL X) → ℝ := fun j j' =>
    if j = j' then ∑ p ∈ PP ε₀ X, Real.log p ^ 2 else pairSum ε₀ X (hh j j') with hF
  have hre : ∑ a : Fin 1 → Fin (LL X), ∑ a' : Fin 1 → Fin (LL X), F (e a) (e a') =
      ∑ j : Fin (LL X), ∑ j' : Fin (LL X), F j j' := by
    rw [← e.sum_comp (fun j => ∑ j' : Fin (LL X), F j j')]
    apply Finset.sum_congr rfl; intro a _
    exact e.sum_comp (fun j' => F (e a) j')
  have hlhs : ∀ a a' : Fin 1 → Fin (LL X),
      (if e a = e a' then ∑ p ∈ PP ε₀ X, Real.log p ^ 2 else pairSum ε₀ X (hh (e a) (e a'))) =
        F (e a) (e a') := fun a a' => rfl
  simp_rw [hlhs]
  rw [Finset.sum_comm, hre]
  have hsplit : ∀ j : Fin (LL X), ∑ j' : Fin (LL X), F j j' =
      ∑ p ∈ PP ε₀ X, Real.log p ^ 2 + ∑ j' ∈ univ.erase j, pairSum ε₀ X (hh j j') := by
    intro j
    rw [← Finset.add_sum_erase _ _ (mem_univ j)]
    congr 1
    · simp [hF]
    · apply Finset.sum_congr rfl; intro j' hj'
      simp only [hF]; rw [if_neg (Ne.symm (Finset.ne_of_mem_erase hj'))]
  simp_rw [hsplit]
  rw [Finset.sum_add_distrib, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ## Major arcs, the large-value set, and the split -/

/-- The major-arc exponent `θ = 4/9 - 1/1000` (Pintz's explicit formula allows `P₀ ≤ X^{4/9-ε}`). -/
noncomputable def thetaU : ℝ := 4 / 9 - 1 / 1000

/-- The major-arc level `P = X^θ`. -/
noncomputable def Pl (X : ℝ) : ℝ := X ^ thetaU

/-- The major arcs `𝔐 = ⋃_{q ≤ P} ⋃_{0 ≤ a ≤ q} [a/q - P/(qX), a/q + P/(qX)]`. -/
noncomputable def Maj (X : ℝ) : Set ℝ :=
  ⋃ q ∈ Icc 1 ⌊Pl X⌋₊, ⋃ a ∈ range (q + 1),
    Set.Icc ((a : ℝ) / q - Pl X / (q * X)) ((a : ℝ) / q + Pl X / (q * X))

lemma measurableSet_Maj (X : ℝ) : MeasurableSet (Maj X) :=
  Finset.measurableSet_biUnion _ (fun _ _ => Finset.measurableSet_biUnion _ (fun _ _ => measurableSet_Icc))

/-- The large-value set `E = {α : |G(α)| > ρL}`. -/
noncomputable def Ebig (X : ℝ) : Set ℝ := {α | rhoU * LL X < ‖GG X α‖}

lemma measurableSet_Ebig (X : ℝ) : MeasurableSet (Ebig X) :=
  (isOpen_lt continuous_const (continuous_GG X).norm).measurableSet

lemma integrableOn_fk (k : ℕ) (ε₀ X : ℝ) (s : Set ℝ) (hs : s ⊆ Set.Icc 0 1) :
    IntegrableOn (fk k ε₀ X) s :=
  ((continuous_fk k ε₀ X).integrableOn_Icc).mono_set hs

lemma intervalIntegral_eq_Icc (f : ℝ → ℝ) :
    ∫ α in (0 : ℝ)..1, f α = ∫ α in Set.Icc (0 : ℝ) 1, f α := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]

/-- Off `E`, `f_k ≤ (ρL)^{2k-2} f_1`. -/
lemma fk_le_off (k : ℕ) (hk : 1 ≤ k) (ε₀ X α : ℝ) (hα : α ∉ Ebig X) :
    fk k ε₀ X α ≤ (rhoU * LL X) ^ (2 * k - 2) * fk 1 ε₀ X α := by
  have hG : ‖GG X α‖ ≤ rhoU * LL X := not_lt.1 hα
  unfold fk
  have e : ‖GG X α‖ ^ (2 * k) = ‖GG X α‖ ^ (2 * k - 2) * ‖GG X α‖ ^ (2 * 1) := by
    rw [← pow_add]; congr 1; omega
  rw [e]
  have h1 : ‖GG X α‖ ^ (2 * k - 2) ≤ (rhoU * LL X) ^ (2 * k - 2) :=
    pow_le_pow_left₀ (norm_nonneg _) hG _
  have h2 : 0 ≤ ‖SS ε₀ X α‖ ^ 2 * ‖GG X α‖ ^ (2 * 1) := by positivity
  nlinarith

/-- **The split.** If `|S| ≤ M` on the minor arcs, then
`∫_0^1 f_k ≤ ∫_𝔐 f_k + (ρL)^{2k-2} (∫_0^1 f_1 - ∫_𝔐 f_1) + meas(E ∩ [0,1]) · M² L^{2k}`. -/
theorem integral_split (k : ℕ) (hk : 1 ≤ k) (ε₀ X M : ℝ)
    (hM : ∀ α ∈ Set.Icc (0 : ℝ) 1 \ Maj X, ‖SS ε₀ X α‖ ≤ M) :
    ∫ α in Set.Icc (0 : ℝ) 1, fk k ε₀ X α ≤ (∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk k ε₀ X α) +
      (rhoU * LL X) ^ (2 * k - 2) * ((∫ α in Set.Icc (0 : ℝ) 1, fk 1 ε₀ X α) -
        ∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk 1 ε₀ X α) +
      volume.real (Set.Icc (0 : ℝ) 1 ∩ Ebig X) * (M ^ 2 * (LL X : ℝ) ^ (2 * k)) := by
  set I := Set.Icc (0 : ℝ) 1
  set m := I \ Maj X
  have hmI : m ⊆ I := Set.diff_subset
  have hs1 := integral_inter_add_sdiff (measurableSet_Maj X) (integrableOn_fk k ε₀ X I le_rfl)
  have hs2 := integral_inter_add_sdiff (measurableSet_Ebig X) (integrableOn_fk k ε₀ X m hmI)
  have hs3 := integral_inter_add_sdiff (measurableSet_Maj X) (integrableOn_fk 1 ε₀ X I le_rfl)
  have hmeas_m : MeasurableSet m := measurableSet_Icc.diff (measurableSet_Maj X)
  have hr0 : 0 ≤ (rhoU * LL X) ^ (2 * k - 2) := by unfold rhoU; positivity
  -- off `E`
  have hB1 : ∫ α in m \ Ebig X, fk k ε₀ X α ≤
      (rhoU * LL X) ^ (2 * k - 2) * ∫ α in m, fk 1 ε₀ X α := by
    calc ∫ α in m \ Ebig X, fk k ε₀ X α
        ≤ ∫ α in m \ Ebig X, (rhoU * LL X) ^ (2 * k - 2) * fk 1 ε₀ X α := by
          apply setIntegral_mono_on (integrableOn_fk k ε₀ X _ (Set.diff_subset.trans hmI))
            ((integrableOn_fk 1 ε₀ X _ (Set.diff_subset.trans hmI)).const_mul _)
            (hmeas_m.diff (measurableSet_Ebig X))
          intro α hα; exact fk_le_off k hk ε₀ X α hα.2
      _ = (rhoU * LL X) ^ (2 * k - 2) * ∫ α in m \ Ebig X, fk 1 ε₀ X α := integral_const_mul _ _
      _ ≤ (rhoU * LL X) ^ (2 * k - 2) * ∫ α in m, fk 1 ε₀ X α := by
          apply mul_le_mul_of_nonneg_left _ hr0
          apply setIntegral_mono_set (integrableOn_fk 1 ε₀ X m hmI)
            (Eventually.of_forall (fun α => fk_nonneg 1 ε₀ X α))
            (Eventually.of_forall Set.diff_subset)
  -- on `E`
  have hB2 : ∫ α in m ∩ Ebig X, fk k ε₀ X α ≤
      volume.real (I ∩ Ebig X) * (M ^ 2 * (LL X : ℝ) ^ (2 * k)) := by
    have hpt : ∀ α ∈ m ∩ Ebig X, fk k ε₀ X α ≤ M ^ 2 * (LL X : ℝ) ^ (2 * k) := by
      intro α hα
      unfold fk
      have h1 := hM α hα.1
      have h2 : ‖SS ε₀ X α‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have h3 : ‖GG X α‖ ^ (2 * k) ≤ (LL X : ℝ) ^ (2 * k) :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_GG_le X α) _
      exact mul_le_mul h2 h3 (by positivity) (le_trans (by positivity) h2)
    have hfin : volume (m ∩ Ebig X) ≠ ⊤ :=
      ne_top_of_le_ne_top (by simp [I]) (measure_mono ((Set.inter_subset_left).trans hmI))
    calc ∫ α in m ∩ Ebig X, fk k ε₀ X α ≤ ∫ α in m ∩ Ebig X, M ^ 2 * (LL X : ℝ) ^ (2 * k) := by
          apply setIntegral_mono_on (integrableOn_fk k ε₀ X _ ((Set.inter_subset_left).trans hmI))
            (integrableOn_const hfin) (hmeas_m.inter (measurableSet_Ebig X)) hpt
      _ = volume.real (m ∩ Ebig X) * (M ^ 2 * (LL X : ℝ) ^ (2 * k)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real (I ∩ Ebig X) * (M ^ 2 * (LL X : ℝ) ^ (2 * k)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply measureReal_mono (Set.inter_subset_inter_left _ hmI)
            ((measure_mono Set.inter_subset_left).trans_lt measure_Icc_lt_top).ne
  have hs3' : ∫ α in m, fk 1 ε₀ X α = (∫ α in I, fk 1 ε₀ X α) - ∫ α in I ∩ Maj X, fk 1 ε₀ X α := by
    have : ∫ α in m, fk 1 ε₀ X α = ∫ α in I \ Maj X, fk 1 ε₀ X α := rfl
    rw [this]; linarith
  have hs1' : ∫ α in m, fk k ε₀ X α = (∫ α in I, fk k ε₀ X α) - ∫ α in I ∩ Maj X, fk k ε₀ X α := by
    have : ∫ α in m, fk k ε₀ X α = ∫ α in I \ Maj X, fk k ε₀ X α := rfl
    rw [this]; linarith
  rw [hs3'] at hB1
  linarith

/-! ## The named inputs of the `c = 3.25` column -/

open Erdos10.Variance

/-- The twin-prime constant `C₂ = ∏_{p > 2} (1 - 1/(p-1)²)`. -/
noncomputable def twinC2 : ℝ := ∏' p : {p : ℕ // p.Prime ∧ 2 < p}, (1 - 1 / ((p : ℝ) - 1) ^ 2)

/-- The singular series `𝔖(h) = 2C₂ ∏_{p | h, p > 2} (p-1)/(p-2)` for even `h ≠ 0`, and `0` otherwise. -/
noncomputable def sing (h : ℤ) : ℝ :=
  if Even h ∧ h ≠ 0 then
    2 * twinC2 * ∏ p ∈ h.natAbs.primeFactors.filter (2 < ·), ((p : ℝ) - 1) / ((p : ℝ) - 2)
  else 0

/-- `Σ_{j ≠ j'} 𝔖(2^{j+1} - 2^{j'+1})` over `j, j' < L`. -/
noncomputable def singSum (X : ℝ) : ℝ :=
  ∑ j : Fin (LL X), ∑ j' ∈ univ.erase j, sing (hh j j')

/-- **Named input (major arcs, `k ≥ 2`).** J. Pintz, *A new explicit formula in the additive theory of
primes with applications, I*, Acta Arith. 210 (2023), 53–94 (explicit formula keeping the zeros of
conductor `≤ P₀ ≤ X^{4/9-ε}`), with the exceptional zeros treated by Pintz–Ruzsa II (Acta Math. Hungar.
161 (2020)), Corollary 1 and Lemma 1, and Romanoff's convergence: on the major arcs of level
`P = X^θ` the singular-series term is `A_k = 2(1 + Δ_k)`,
`∫_{[0,1] ∩ 𝔐} |S|²|G|^{2k} ≤ (2(1 + Δ_k) + o(1)) X L^{2k}`. -/
def MajorArcInput (k : ℕ) (ε₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk k ε₀ X α ≤
    (2 * (1 + DeltaK k) + ε) * X * (LL X : ℝ) ^ (2 * k)

/-- **Named input (major arcs, the one-power seed).** Same sources as `MajorArcInput`: for `k = 1` the
major-arc part has the singular-series term and the diagonal `R_𝔐(0) ≥ (1 - o(1)) X log P`:
`∫_{[0,1] ∩ 𝔐} |S|²|G|² ≥ (1 - o(1)) (X Σ_{j ≠ j'} 𝔖(2^{j+1} - 2^{j'+1}) + L X log P)`. -/
def MajorArcSeedInput (ε₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, (1 - ε) * (X * singSum X + (LL X : ℝ) * X * Real.log (Pl X)) ≤
    ∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk 1 ε₀ X α

/-- **Named input (uniform pair sieve).** J. D. Lichtman, arXiv:2309.08522 (2023), Theorem 1.7 and
Proposition 7.1 (constant `3.3907`, uniform in `0 < |a| < x^{1+ε}`), in the form of Johnston–Trudgian,
*An update on the Linnik–Goldbach problem*, arXiv:2605.17825, Proposition 2:
`Σ_{p, p' ∈ 𝒫, p' - p = h} log p log p' ≤ (3.3907 + o(1)) X 𝔖(h)` uniformly in `0 < |h| ≤ 2X`. -/
def PairSieveInput (ε₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∀ h : ℤ, h ≠ 0 → ((|h| : ℤ) : ℝ) ≤ 2 * X →
    pairSum ε₀ X h ≤ (33907 / 10000 + ε) * X * sing h

/-- **Named input (the singular-series average).** `Σ_{j ≠ j' < L} 𝔖(2^{j+1} - 2^{j'+1}) ≤ (A₁ + o(1)) L²`,
`A₁ = 2C₀R₀` (Pintz–Ruzsa I, Acta Arith. 109 (2003)). The cap used below is `A₁ ≤ 2 · 1.27845`, which
follows from the published bounds `C₀ < 0.6601619` and `R₀ < 1.93656` (Platt–Trudgian 2015):
`C₀R₀ < 1.2784431 < 1.27845`. -/
def SingularAverageInput (A₁ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, singSum X ≤ (A₁ + ε) * (LL X : ℝ) ^ 2

/-- **Named input (prime number theorem, the diagonal).** `Σ_{p ∈ 𝒫} log² p ≤ (1 + o(1)) X log X`. -/
def DiagonalInput (ε₀ : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∑ p ∈ PP ε₀ X, Real.log p ^ 2 ≤ (1 + ε) * X * Real.log X

/-- **Named input (minor arcs).** Vaughan's bound: `|S(α)| ≪ X^{4/5} log⁴ X` off the major arcs of level
`P = X^θ` (`θ > 2/5`). -/
def MinorArcInput (ε₀ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ X in atTop, ∀ α ∈ Set.Icc (0 : ℝ) 1 \ Maj X,
    ‖SS ε₀ X α‖ ≤ C * X ^ (4 / 5 : ℝ) * Real.log X ^ 4

/-- **Named input (large values of `G`).** Pintz–Ruzsa I (Acta Arith. 109 (2003)), §7, Corollary 2:
`meas{α ∈ [0,1] : |G(α)| > ρL} ≪ X^{-3/5} L^{-97}` with `ρ = 0.789401`. -/
def LargeValuesInput : Prop :=
  ∃ C : ℝ, ∀ᶠ X in atTop, volume.real (Set.Icc (0 : ℝ) 1 ∩ Ebig X) ≤
    C * X ^ (-(3 / 5) : ℝ) / (LL X : ℝ) ^ 97

/-- The constant of the `c = 3.25` column at level `θ`: `c = ½(3.3907 - 1) A₁ + ½(1 - θ) log 2`. -/
noncomputable def cU (A₁ : ℝ) : ℝ := 23907 / 20000 * A₁ + (1 - thetaU) / 2 * Real.log 2

/-- `c ≤ 3.25` for `A₁ ≤ 2 · 1.27845` (`c ≤ 3.24928` here, at `θ = 4/9 - 1/1000`; the paper's
`c = 3.2489124` uses `A₁ = 2 · 1.2784421041` at `θ = 4/9`). -/
theorem cU_le {A₁ : ℝ} (h : A₁ ≤ 25569 / 10000) : cU A₁ ≤ 325 / 100 := by
  unfold cU thetaU
  have := Real.log_two_lt_d9
  nlinarith

/-- The exact bound behind `cU_le`: `c ≤ 3.249278` for `A₁ ≤ 2 · 1.27845` (at `A₁ = 2.5569`,
`c = 1.19535 · 2.5569 + (5009/18000) log 2 = 3.2492779…`). -/
theorem cU_le_exact {A₁ : ℝ} (h : A₁ ≤ 25569 / 10000) : cU A₁ ≤ 3249278 / 1000000 := by
  unfold cU thetaU
  have := Real.log_two_lt_d9
  nlinarith

/-! ## The assembly -/

/-- The final arithmetic of the assembly (all quantities real). -/
lemma assemble_arith (X Λ L Δ ρk A₁ θ ε₁ lX Q D : ℝ) (hX : 0 < X) (hL : 1 ≤ L) (hΛ : 0 ≤ Λ)
    (hρ0 : 0 ≤ ρk) (hρ1 : ρk ≤ 1) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (hε0 : 0 < ε₁) (hε1 : ε₁ ≤ 1)
    (hLε : 100 ≤ ε₁ * L) (hA : A₁ ≤ 25569 / 10000)
    (hl0 : 0 ≤ lX) (hl : lX ≤ (L + 1) * Real.log 2)
    (hQ : Q ≤ (2 * (1 + Δ) + ε₁ / 100) * X * (Λ * L ^ 2) + ρk * Λ * D + ε₁ / 100 * X * (Λ * L ^ 2))
    (hD : D ≤ (23907 / 10000 + 2 * (ε₁ / 100)) * (A₁ + ε₁ / 100) * X * L ^ 2 +
      L * X * lX * (1 - θ + 2 * (ε₁ / 100))) :
    Q ≤ 2 * X * (Λ * L ^ 2) * (1 + Δ + (23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) * ρk + ε₁) := by
  set ε := ε₁ / 100 with hε
  have hε0' : 0 < ε := by positivity
  have hl2 := Real.log_two_lt_d9
  have hl2' := Real.log_two_gt_d9
  have hcoef : 0 ≤ L * X * (1 - θ + 2 * ε) := by
    have : 0 ≤ 1 - θ + 2 * ε := by linarith
    positivity
  -- the diagonal term with `log X ≤ (L + 1) log 2`
  have hD2 : D ≤ X * L ^ 2 * ((23907 / 10000 + 2 * ε) * (A₁ + ε) +
      (1 + 1 / L) * (1 - θ + 2 * ε) * Real.log 2) := by
    have h1 : L * X * lX * (1 - θ + 2 * ε) ≤ L * X * ((L + 1) * Real.log 2) * (1 - θ + 2 * ε) := by
      have := mul_le_mul_of_nonneg_left hl hcoef
      nlinarith
    have e : X * L ^ 2 * ((23907 / 10000 + 2 * ε) * (A₁ + ε) + (1 + 1 / L) * (1 - θ + 2 * ε) * Real.log 2) =
        (23907 / 10000 + 2 * ε) * (A₁ + ε) * X * L ^ 2 + L * X * ((L + 1) * Real.log 2) * (1 - θ + 2 * ε) := by
      field_simp
    linarith
  -- the bracket is at most `2c + 11ε`
  have hE : (23907 / 10000 + 2 * ε) * (A₁ + ε) + (1 + 1 / L) * (1 - θ + 2 * ε) * Real.log 2 ≤
      2 * (23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) + 11 * ε := by
    have hinvL : 1 / L ≤ ε := by
      rw [div_le_iff₀ (by linarith)]; rw [hε]; linarith
    have hinvL0 : 0 ≤ 1 / L := by positivity
    have hε01 : ε ≤ 1 / 100 := by rw [hε]; linarith
    have e1 : (23907 / 10000 + 2 * ε) * (A₁ + ε) = 23907 / 10000 * A₁ + ε * (23907 / 10000 + 2 * A₁ + 2 * ε) := by
      ring
    have e2 : (1 + 1 / L) * (1 - θ + 2 * ε) * Real.log 2 =
        (1 - θ) * Real.log 2 + Real.log 2 * ((1 - θ) * (1 / L) + 2 * ε + 2 * ε * (1 / L)) := by ring
    rw [e1, e2]
    have t1 : ε * (23907 / 10000 + 2 * A₁ + 2 * ε) ≤ ε * (76 / 10) := by
      apply mul_le_mul_of_nonneg_left _ hε0'.le; linarith
    have t2 : Real.log 2 * ((1 - θ) * (1 / L) + 2 * ε + 2 * ε * (1 / L)) ≤ 7 / 10 * (4 * ε) := by
      have a1 : (1 - θ) * (1 / L) ≤ ε := by
        calc (1 - θ) * (1 / L) ≤ 1 * (1 / L) := by apply mul_le_mul_of_nonneg_right _ hinvL0; linarith
          _ ≤ ε := by linarith
      have a2 : 2 * ε * (1 / L) ≤ ε := by nlinarith
      have a3 : 0 ≤ (1 - θ) * (1 / L) + 2 * ε + 2 * ε * (1 / L) := by
        have : 0 ≤ (1 - θ) * (1 / L) := mul_nonneg (by linarith) hinvL0
        positivity
      calc Real.log 2 * ((1 - θ) * (1 / L) + 2 * ε + 2 * ε * (1 / L))
          ≤ 7 / 10 * ((1 - θ) * (1 / L) + 2 * ε + 2 * ε * (1 / L)) :=
            mul_le_mul_of_nonneg_right (by linarith) a3
        _ ≤ 7 / 10 * (4 * ε) := by linarith
    linarith
  have hD3 : ρk * Λ * D ≤ ρk * Λ * (X * L ^ 2 * (2 * (23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) + 11 * ε)) := by
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hρ0 hΛ)
    refine hD2.trans ?_
    exact mul_le_mul_of_nonneg_left hE (by positivity)
  have hρ10 : ρk * Λ * (X * L ^ 2 * (11 * ε)) ≤ Λ * (X * L ^ 2 * (11 * ε)) := by
    have : 0 ≤ Λ * (X * L ^ 2 * (11 * ε)) := by positivity
    nlinarith
  have e3 : ρk * Λ * (X * L ^ 2 * (2 * (23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) + 11 * ε)) =
      2 * X * (Λ * L ^ 2) * ((23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) * ρk) +
        ρk * Λ * (X * L ^ 2 * (11 * ε)) := by ring
  have hpos : 0 ≤ X * (Λ * L ^ 2) := by positivity
  have e4 : 2 * X * (Λ * L ^ 2) * (1 + Δ + (23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) * ρk + ε₁) =
      (2 * (1 + Δ)) * X * (Λ * L ^ 2) + 2 * X * (Λ * L ^ 2) * ((23907 / 20000 * A₁ + (1 - θ) / 2 * Real.log 2) * ρk) +
        2 * ε₁ * (X * (Λ * L ^ 2)) := by ring
  rw [e4]
  have e5 : (2 * (1 + Δ) + ε) * X * (Λ * L ^ 2) = (2 * (1 + Δ)) * X * (Λ * L ^ 2) + ε * (X * (Λ * L ^ 2)) := by ring
  have e6 : Λ * (X * L ^ 2 * (11 * ε)) = 11 * ε * (X * (Λ * L ^ 2)) := by ring
  have e7 : ε * X * (Λ * L ^ 2) = ε * (X * (Λ * L ^ 2)) := by ring
  have hεsmall : 13 * ε * (X * (Λ * L ^ 2)) ≤ 2 * ε₁ * (X * (Λ * L ^ 2)) := by
    apply mul_le_mul_of_nonneg_right _ hpos; rw [hε]; linarith
  rw [e5, e7] at hQ
  rw [e3] at hD3
  rw [e6] at hρ10
  nlinarith

lemma hh_ne (j j' : ℕ) (h : j ≠ j') : hh j j' ≠ 0 := by
  unfold hh; intro h0
  have : (2 : ℤ) ^ (j + 1) = 2 ^ (j' + 1) := by linarith
  have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast this : 2 ^ (j + 1) = 2 ^ (j' + 1))
  omega

lemma abs_hh_le (j j' L : ℕ) (hj : j < L) (hj' : j' < L) : ((|hh j j'| : ℤ) : ℝ) ≤ 2 ^ L := by
  unfold hh
  have h1 : (2 : ℤ) ^ (j + 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2 : (2 : ℤ) ^ (j' + 1) ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (0 : ℤ) < 2 ^ (j + 1) := by positivity
  have h4 : (0 : ℤ) < 2 ^ (j' + 1) := by positivity
  have : |(2 : ℤ) ^ (j + 1) - 2 ^ (j' + 1)| ≤ 2 ^ L := by rw [abs_le]; constructor <;> linarith
  exact_mod_cast this

lemma two_pow_LL_le {X : ℝ} (hX : 1 ≤ X) : (2 : ℝ) ^ LL X ≤ X := by
  unfold LL
  have h0 : 0 ≤ Real.logb 2 X := Real.logb_nonneg one_lt_two hX
  calc (2 : ℝ) ^ ⌊Real.logb 2 X⌋₊ = 2 ^ ((⌊Real.logb 2 X⌋₊ : ℕ) : ℝ) := (Real.rpow_natCast 2 _).symm
    _ ≤ 2 ^ (Real.logb 2 X) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le h0)
    _ = X := Real.rpow_logb (by norm_num) (by norm_num) (by linarith)

lemma log_le_LL {X : ℝ} (hX : 1 ≤ X) : Real.log X ≤ ((LL X : ℝ) + 1) * Real.log 2 := by
  unfold LL
  obtain ⟨t, ht⟩ : ∃ t, t = Real.logb 2 X := ⟨_, rfl⟩
  rw [← ht]
  have h := Nat.lt_floor_add_one t
  have hl : 0 < Real.log 2 := Real.log_pos one_lt_two
  have e : Real.log X = t * Real.log 2 := by rw [ht, Real.logb]; field_simp
  rw [e]
  exact (mul_lt_mul_of_pos_right h hl).le

lemma LL_ge {X : ℝ} (N : ℕ) (hX : (2 : ℝ) ^ N ≤ X) : N ≤ LL X := by
  unfold LL
  apply Nat.le_floor
  rw [Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le (by positivity) hX), Real.rpow_natCast]
  exact hX

set_option maxHeartbeats 1000000 in
/-- **The second moment of the `c = 3.25` column, from the circle-method inputs.** For `k ≥ 2`, with
`A₁ ≤ 2 · 1.27845`: `Σ_{n ≤ X} r'_k(n)² ≤ 2XL^{2k}(1 + Δ_k + c ρ^{2k-2} + o(1))`,
`c = ½(3.3907 - 1)A₁ + ½(1 - θ) log 2` (`cU`). -/
theorem secondMoment_of_inputs (k : ℕ) (hk : 2 ≤ k) (ε₀ A₁ : ℝ)
    (hA : A₁ ≤ 25569 / 10000)
    (hMaj : MajorArcInput k ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) : SecondMomentBound k ε₀ (cU A₁) := by
  intro ε' hε'
  obtain ⟨ε₁, hε₁0, hε₁1, hε₁'⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 ∧ e ≤ ε' :=
    ⟨min ε' 1, lt_min hε' one_pos, min_le_right _ _, min_le_left _ _⟩
  obtain ⟨ε, hε⟩ : ∃ e : ℝ, e = ε₁ / 100 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  obtain ⟨C1, hC1⟩ := hMin
  obtain ⟨C2, hC2⟩ := hLarge
  obtain ⟨N0, hN0ge⟩ : ∃ N0 : ℕ, 100 / ε₁ + 256 * C1 ^ 2 * |C2| / ε + 1 ≤ (N0 : ℝ) :=
    ⟨⌈100 / ε₁ + 256 * C1 ^ 2 * |C2| / ε⌉₊ + 1, by
      push_cast; linarith [Nat.le_ceil (100 / ε₁ + 256 * C1 ^ 2 * |C2| / ε)]⟩
  filter_upwards [hMaj ε hε0, hSeed ε hε0, hPair ε hε0, hSing ε hε0, hDiag ε hε0, hC1, hC2,
    eventually_ge_atTop ((2 : ℝ) ^ N0), eventually_ge_atTop (2 : ℝ)] with X hMk hSd hPr hSg hDg hM hV hXN hX2
  have hX0 : 0 < X := by linarith
  have hX1 : 1 ≤ X := by linarith
  have hLN' := LL_ge N0 hXN
  clear hXN
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (LL X : ℝ) := ⟨_, rfl⟩
  have hLN : (N0 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast hLN'
  have hc0 : 0 ≤ 256 * C1 ^ 2 * |C2| / ε := by positivity
  have h100 : 0 ≤ 100 / ε₁ := by positivity
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hLε : 100 ≤ ε₁ * L := by
    have : 100 / ε₁ ≤ L := by linarith
    rw [div_le_iff₀ hε₁0] at this; linarith
  have hlogX := log_le_LL hX1
  rw [← hLdef] at hlogX
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg hX1
  have hl2 := Real.log_two_lt_d9
  have hlogX2 : Real.log X ≤ 2 * L := by
    have := mul_le_mul_of_nonneg_left hl2.le (show 0 ≤ L + 1 by linarith)
    linarith
  rw [← hLdef] at hMk hSd hSg hV
  -- Step 1: Parseval
  have hQ1 := rp_sq_le_integral k ε₀ X hX0.le
  rw [intervalIntegral_eq_Icc] at hQ1
  -- Step 2: the split
  have hsplit := integral_split k (by omega) ε₀ X (C1 * X ^ (4 / 5 : ℝ) * Real.log X ^ 4) hM
  -- Step 3: the one-power total
  have hT1 := integral_f1_eq ε₀ X
  rw [intervalIntegral_eq_Icc] at hT1
  have hpairs : ∑ j : Fin (LL X), ∑ j' ∈ univ.erase j, pairSum ε₀ X (hh j j') ≤
      (33907 / 10000 + ε) * X * singSum X := by
    unfold singSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j' hj'
    apply hPr
    · exact hh_ne j j' (fun h => Finset.ne_of_mem_erase hj' (Fin.ext h).symm)
    · have := abs_hh_le j j' (LL X) j.2 j'.2
      have h2 := two_pow_LL_le hX1
      linarith
  have hT1le : ∫ α in Set.Icc (0 : ℝ) 1, fk 1 ε₀ X α ≤
      L * ((1 + ε) * X * Real.log X) + (33907 / 10000 + ε) * X * singSum X := by
    rw [hT1, ← hLdef]
    have := mul_le_mul_of_nonneg_left hDg (show (0 : ℝ) ≤ L by linarith)
    linarith
  -- Step 4: the seed `D = ∫ f₁ - ∫_𝔐 f₁`
  have hlogP : Real.log (Pl X) = thetaU * Real.log X := by
    unfold Pl; rw [Real.log_rpow hX0]
  rw [hlogP] at hSd
  have hθ0 : 0 ≤ thetaU := by unfold thetaU; norm_num
  have hθ1 : thetaU ≤ 1 := by unfold thetaU; norm_num
  have hD : (∫ α in Set.Icc (0 : ℝ) 1, fk 1 ε₀ X α) - ∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk 1 ε₀ X α ≤
      (23907 / 10000 + 2 * ε) * (A₁ + ε) * X * L ^ 2 + L * X * Real.log X * (1 - thetaU + 2 * ε) := by
    have e2 : L * X * Real.log X * (1 - thetaU + ε * (1 + thetaU)) ≤ L * X * Real.log X * (1 - thetaU + 2 * ε) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have : ε * (1 + thetaU) ≤ ε * 2 := mul_le_mul_of_nonneg_left (by linarith) hε0.le
      linarith
    have e3 : (23907 / 10000 + 2 * ε) * (X * singSum X) ≤ (23907 / 10000 + 2 * ε) * (X * ((A₁ + ε) * L ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hSg hX0.le) (by positivity)
    have hsub := sub_le_sub hT1le hSd
    calc _ ≤ L * ((1 + ε) * X * Real.log X) + (33907 / 10000 + ε) * X * singSum X -
          (1 - ε) * (X * singSum X + L * X * (thetaU * Real.log X)) := hsub
      _ = (23907 / 10000 + 2 * ε) * (X * singSum X) +
          L * X * Real.log X * (1 - thetaU + ε * (1 + thetaU)) := by ring
      _ ≤ (23907 / 10000 + 2 * ε) * (X * ((A₁ + ε) * L ^ 2)) +
          L * X * Real.log X * (1 - thetaU + 2 * ε) := add_le_add e3 e2
      _ = _ := by ring
  -- Step 5: the large-value term
  have hVnn : 0 ≤ volume.real (Set.Icc (0 : ℝ) 1 ∩ Ebig X) := measureReal_nonneg
  have hpow1 : (X ^ (4 / 5 : ℝ)) ^ 2 = X ^ (8 / 5 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  have hpow2 : X ^ (-(3 / 5) : ℝ) * X ^ (8 / 5 : ℝ) = X := by
    rw [← Real.rpow_add hX0]; norm_num
  have hLk : (LL X : ℝ) ^ (2 * k) = L ^ (2 * k - 2) * L ^ 2 := by
    rw [hLdef, ← pow_add]; congr 1; omega
  have hlog8 : Real.log X ^ 8 ≤ 256 * L ^ 8 := by
    calc Real.log X ^ 8 ≤ (2 * L) ^ 8 := pow_le_pow_left₀ hlogX0 hlogX2 8
      _ = 256 * L ^ 8 := by ring
  have hLarge' : volume.real (Set.Icc (0 : ℝ) 1 ∩ Ebig X) *
      ((C1 * X ^ (4 / 5 : ℝ) * Real.log X ^ 4) ^ 2 * (LL X : ℝ) ^ (2 * k)) ≤
      ε * X * (L ^ (2 * k - 2) * L ^ 2) := by
    rw [hLk]
    set Λ2 := L ^ (2 * k - 2) * L ^ 2
    have hΛ2 : 0 ≤ Λ2 := by positivity
    have hC2nn : 0 ≤ C2 * X ^ (-(3 / 5) : ℝ) / L ^ 97 := le_trans hVnn hV
    have e : (C1 * X ^ (4 / 5 : ℝ) * Real.log X ^ 4) ^ 2 = C1 ^ 2 * X ^ (8 / 5 : ℝ) * Real.log X ^ 8 := by
      rw [mul_pow, mul_pow, hpow1, ← pow_mul]
    rw [e]
    have hM2 : 0 ≤ C1 ^ 2 * X ^ (8 / 5 : ℝ) * Real.log X ^ 8 * Λ2 := by positivity
    calc volume.real (Set.Icc (0 : ℝ) 1 ∩ Ebig X) * (C1 ^ 2 * X ^ (8 / 5 : ℝ) * Real.log X ^ 8 * Λ2)
        ≤ C2 * X ^ (-(3 / 5) : ℝ) / L ^ 97 * (C1 ^ 2 * X ^ (8 / 5 : ℝ) * Real.log X ^ 8 * Λ2) :=
          mul_le_mul_of_nonneg_right hV hM2
      _ = C1 ^ 2 * C2 * (X ^ (-(3 / 5) : ℝ) * X ^ (8 / 5 : ℝ)) * Real.log X ^ 8 * Λ2 / L ^ 97 := by ring
      _ = C1 ^ 2 * C2 * X * Real.log X ^ 8 * Λ2 / L ^ 97 := by rw [hpow2]
      _ ≤ C1 ^ 2 * |C2| * X * (256 * L ^ 8) * Λ2 / L ^ 97 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          have hc : C1 ^ 2 * C2 ≤ C1 ^ 2 * |C2| := mul_le_mul_of_nonneg_left (le_abs_self C2) (sq_nonneg _)
          have h8 : 0 ≤ Real.log X ^ 8 := by positivity
          calc C1 ^ 2 * C2 * X * Real.log X ^ 8 * Λ2 = (C1 ^ 2 * C2) * (X * Real.log X ^ 8 * Λ2) := by ring
            _ ≤ (C1 ^ 2 * |C2|) * (X * Real.log X ^ 8 * Λ2) :=
                mul_le_mul_of_nonneg_right hc (by positivity)
            _ = C1 ^ 2 * |C2| * X * Real.log X ^ 8 * Λ2 := by ring
            _ ≤ C1 ^ 2 * |C2| * X * (256 * L ^ 8) * Λ2 := by
                apply mul_le_mul_of_nonneg_right _ hΛ2
                apply mul_le_mul_of_nonneg_left hlog8 (by positivity)
      _ = 256 * C1 ^ 2 * |C2| * X * Λ2 / L ^ 89 := by
          field_simp
      _ ≤ 256 * C1 ^ 2 * |C2| * X * Λ2 / L := by
          apply div_le_div_of_nonneg_left (by positivity) hL0
          calc L = L ^ 1 := (pow_one L).symm
            _ ≤ L ^ 89 := pow_le_pow_right₀ hL1 (by norm_num)
      _ ≤ ε * X * Λ2 := by
          rw [div_le_iff₀ hL0]
          have hLc : 256 * C1 ^ 2 * |C2| ≤ ε * L := by
            have : 256 * C1 ^ 2 * |C2| / ε ≤ L := by linarith
            rw [div_le_iff₀ hε0] at this; linarith
          have := mul_le_mul_of_nonneg_right hLc (show 0 ≤ X * Λ2 by positivity)
          calc 256 * C1 ^ 2 * |C2| * X * Λ2 = (256 * C1 ^ 2 * |C2|) * (X * Λ2) := by ring
            _ ≤ (ε * L) * (X * Λ2) := this
            _ = ε * X * Λ2 * L := by ring
  -- Step 6: assemble
  have hρpow : (rhoU * (LL X : ℝ)) ^ (2 * k - 2) = rhoU ^ (2 * k - 2) * L ^ (2 * k - 2) := by
    rw [mul_pow, hLdef]
  have hρ0 : 0 ≤ rhoU ^ (2 * k - 2) := rhoU_pow_nonneg k
  have hρ1 : rhoU ^ (2 * k - 2) ≤ 1 := pow_le_one₀ (by unfold rhoU; norm_num) (by unfold rhoU; norm_num)
  subst hε
  have hQ : ∑ n ∈ upTo X, rp k ε₀ X n ^ 2 ≤
      (2 * (1 + DeltaK k) + ε₁ / 100) * X * (L ^ (2 * k - 2) * L ^ 2) +
        rhoU ^ (2 * k - 2) * L ^ (2 * k - 2) *
          ((∫ α in Set.Icc (0 : ℝ) 1, fk 1 ε₀ X α) - ∫ α in Set.Icc (0 : ℝ) 1 ∩ Maj X, fk 1 ε₀ X α) +
        ε₁ / 100 * X * (L ^ (2 * k - 2) * L ^ 2) := by
    have hLk' : L ^ (2 * k) = L ^ (2 * k - 2) * L ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [hLk'] at hMk
    rw [← hρpow]
    linarith
  have hfin := assemble_arith X (L ^ (2 * k - 2)) L (DeltaK k) (rhoU ^ (2 * k - 2)) A₁ thetaU ε₁
    (Real.log X) _ _ hX0 hL1 (by positivity) hρ0 hρ1 hθ0 hθ1 hε₁0 hε₁1 hLε hA hlogX0 hlogX hQ hD
  rw [hLk]
  have hmono : 2 * X * (L ^ (2 * k - 2) * L ^ 2) * (1 + DeltaK k +
      (23907 / 20000 * A₁ + (1 - thetaU) / 2 * Real.log 2) * rhoU ^ (2 * k - 2) + ε₁) ≤
      2 * X * (L ^ (2 * k - 2) * L ^ 2) * (1 + DeltaK k + cU A₁ * rhoU ^ (2 * k - 2) + ε') := by
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold cU; linarith
  linarith

/-- **The `c = 3.25` second moment** (`A₁ ≤ 2 · 1.27845`, so `c ≤ 3.25`). -/
theorem secondMoment_325 (k : ℕ) (hk : 2 ≤ k) (ε₀ A₁ : ℝ) (hA : A₁ ≤ 25569 / 10000)
    (hMaj : MajorArcInput k ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) : SecondMomentBound k ε₀ (325 / 100) := by
  intro ε hε
  have hρ0 := rhoU_pow_nonneg k
  have hc := cU_le hA
  filter_upwards [secondMoment_of_inputs k hk ε₀ A₁ hA hMaj hSeed hPair hSing hDiag hMin hLarge ε hε,
    eventually_ge_atTop (0 : ℝ)] with X hX hX0
  refine hX.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith

/-! ## Theorem 8.12, column `c = 3.25` -/

/-- **Theorem 8.12, column `c = 3.25`, modulo the circle-method inputs.** For `k ≥ 2`, the odd
failure density at budget `k` is at most `(Δ_k + 3.25ρ^{2k-2})/(1 + Δ_k + 3.25ρ^{2k-2})`. -/
theorem thm_fixed_uncond_325 (k : ℕ) (hk : 2 ≤ k) (ε₀ : ℝ) (hε₀ : ε₀ < 1) (A₁ : ℝ)
    (hA : A₁ ≤ 25569 / 10000) (h1 : FirstMomentInput k ε₀)
    (hMaj : MajorArcInput k ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep k n).card : ℝ) ≤
      (uncondF (DeltaK k) (325 / 100) k + ε) * (X / 2) :=
  thm_fixed_uncond_of k ε₀ hε₀ _ (by norm_num) h1
    (secondMoment_325 k hk ε₀ A₁ hA hMaj hSeed hPair hSing hDiag hMin hLarge)

/-- **Theorem 8.12 at `k = 10`, `c = 3.25`: odd failure density `≤ 4.4031%`**, modulo the
circle-method inputs and the cap `Δ₁₀ ≤ 7.2522426·10⁻⁶`. -/
theorem thm_fixed_uncond_k10 (ε₀ : ℝ) (hε₀ : ε₀ < 1) (A₁ : ℝ)
    (hA : A₁ ≤ 25569 / 10000) (h1 : FirstMomentInput 10 ε₀)
    (hMaj : MajorArcInput 10 ε₀) (hSeed : MajorArcSeedInput ε₀) (hPair : PairSieveInput ε₀)
    (hSing : SingularAverageInput A₁) (hDiag : DiagonalInput ε₀) (hMin : MinorArcInput ε₀)
    (hLarge : LargeValuesInput) (hcap : DeltaCap 10 (72522426 / 10000000000000)) :
    ∀ ε > 0, ∀ᶠ X in atTop, (((oddUpTo X).filter fun n => ¬ IsRep 10 n).card : ℝ) ≤
      (44031 / 1000000 + ε) * (X / 2) :=
  thm_fixed_uncond_k10_325 ε₀ hε₀ h1
    (secondMoment_325 10 (by norm_num) ε₀ A₁ hA hMaj hSeed hPair hSing hDiag hMin hLarge) hcap

end Erdos10.Uncond
