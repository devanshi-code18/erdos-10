import E6.PRWindowLengthTransfer

/-!
# The prime-window length transfer for every fixed `k ≥ 2`

`prWindow_length_transfer_general`: if `∫ |S|²|z|^{2k} ≤ (A+ε)X` at the trimmed length `bitLength X`,
then the exact prime-only representation count satisfies
`Σ_{n ∈ targets X} R'(n)² ≤ (A+ε) X N²`, `N = (Lx k X)^k`.

The trimmed length is shortened further to `L' = bitLength X − k`, so that `k 2^{L'} ≤ 2^{bitLength X}`
and the short coefficients have exact window support. Positive inclusion `[L']^k ⊆ [bL]^k` and
`(bL/L')^{2k} → 1` compare them with the hypothesis at `bL`. The difference between the lengths `Lx k X`
and `L'` is controlled by Parseval, with `‖u^k − v^k‖² ≤ 2k²δ²(‖v‖² + δ²)`, `δ² ≪ 1/log X`.
The `k`-free lemmas come from `E6.PRWindowLengthTransfer`, unchanged.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Topology Classical

noncomputable section

namespace PRWG

open PRW

/-! ### Coefficients at general `k` -/

/-- `Σ_{a ∈ [L]^k} Σ_{p ∈ A} [p + s(a) = n] log p` -/
def cfk (k : ℕ) (A : Finset ℕ) (L : ℕ) (n : ℕ) : ℝ :=
  ∑ a : Fin k → Fin L, ∑ p ∈ A, if p + sa a = n then Real.log (p : ℝ) else 0

lemma coeff_famk (k : ℕ) (A : Finset ℕ) (L : ℕ) (c : ℝ) (n : ℕ) :
    coeff (A ×ˢ (univ : Finset (Fin k → Fin L))) (fun i => c * Real.log (i.1 : ℝ))
      (fun i => i.1 + sa i.2) n = c * cfk k A L n := by
  unfold coeff cfk
  rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> ring

lemma spec_famk (k : ℕ) (A : Finset ℕ) (L : ℕ) (c : ℝ) (α : ℝ) :
    ∑ i ∈ A ×ˢ (univ : Finset (Fin k → Fin L)), ((c * Real.log (i.1 : ℝ) : ℝ) : ℂ) *
        phase (((i.1 + sa i.2 : ℕ) : ℝ) * α) =
      (c : ℂ) * primeSpectrum A α * ∑ a : Fin k → Fin L, phase ((sa a : ℝ) * α) := by
  unfold primeSpectrum
  rw [Finset.sum_product, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [phase_eq_ex]
  rw [Nat.cast_add, add_mul, ex_add]
  push_cast; ring

lemma spec_fam_dyadick (k : ℕ) (A : Finset ℕ) {L : ℕ} (hL : 0 < L) (α : ℝ) :
    ∑ i ∈ A ×ˢ (univ : Finset (Fin k → Fin L)), ((1 / (L : ℝ) ^ k * Real.log (i.1 : ℝ) : ℝ) : ℂ) *
        phase (((i.1 + sa i.2 : ℕ) : ℝ) * α) = primeSpectrum A α * dyadic L α ^ k := by
  rw [spec_famk, dyadic_pow]
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  push_cast
  field_simp
  simp only [mul_comm α]

/-- **Parseval at one length.** -/
lemma parseval_onek (k : ℕ) (A : Finset ℕ) {L : ℕ} (hL : 0 < L) (T : Finset ℕ) :
    ∑ n ∈ T, (cfk k A L n / (L : ℝ) ^ k) ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α‖ ^ (2 * k) := by
  have h := coeff_parseval_le (A ×ˢ (univ : Finset (Fin k → Fin L)))
    (fun i => 1 / (L : ℝ) ^ k * Real.log (i.1 : ℝ)) (fun i => i.1 + sa i.2) T
  simp only [coeff_famk, spec_fam_dyadick k A hL] at h
  rw [Erdos10.Uncond.intervalIntegral_eq_Icc] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · refine Finset.sum_congr rfl fun n _ => ?_; ring
  · congr 1; funext α; rw [norm_mul, mul_pow, norm_pow, ← pow_mul, mul_comm k 2]

/-- **Parseval for the difference of two lengths.** -/
lemma parseval_diffk (k : ℕ) (A : Finset ℕ) {L L' : ℕ} (hL : 0 < L) (hL' : 0 < L') (T : Finset ℕ) :
    ∑ n ∈ T, (cfk k A L n / (L : ℝ) ^ k - cfk k A L' n / (L' : ℝ) ^ k) ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ k - dyadic L' α ^ k‖ ^ 2 := by
  set I₁ := A ×ˢ (univ : Finset (Fin k → Fin L))
  set I₂ := A ×ˢ (univ : Finset (Fin k → Fin L'))
  set w : (ℕ × (Fin k → Fin L)) ⊕ (ℕ × (Fin k → Fin L')) → ℝ :=
    Sum.elim (fun i => 1 / (L : ℝ) ^ k * Real.log (i.1 : ℝ))
      (fun i => (-(1 / (L' : ℝ) ^ k)) * Real.log (i.1 : ℝ))
  set ν : (ℕ × (Fin k → Fin L)) ⊕ (ℕ × (Fin k → Fin L')) → ℕ :=
    Sum.elim (fun i => i.1 + sa i.2) (fun i => i.1 + sa i.2)
  have h := coeff_parseval_le (I₁.disjSum I₂) w ν T
  have hc : ∀ n, coeff (I₁.disjSum I₂) w ν n = cfk k A L n / (L : ℝ) ^ k - cfk k A L' n / (L' : ℝ) ^ k := by
    intro n
    have e : coeff (I₁.disjSum I₂) w ν n = coeff I₁ (fun i => 1 / (L : ℝ) ^ k * Real.log (i.1 : ℝ))
        (fun i => i.1 + sa i.2) n + coeff I₂ (fun i => (-(1 / (L' : ℝ) ^ k)) * Real.log (i.1 : ℝ))
        (fun i => i.1 + sa i.2) n := by
      unfold coeff; rw [Finset.sum_disjSum]; rfl
    rw [e, coeff_famk, coeff_famk]; ring
  have hs : ∀ α, ∑ i ∈ I₁.disjSum I₂, (w i : ℂ) * phase ((ν i : ℝ) * α) =
      primeSpectrum A α * (dyadic L α ^ k - dyadic L' α ^ k) := by
    intro α
    rw [Finset.sum_disjSum]
    have e2 : ∑ i ∈ I₂, (w (Sum.inr i) : ℂ) * phase ((ν (Sum.inr i) : ℝ) * α) =
        -(primeSpectrum A α * dyadic L' α ^ k) := by
      have := spec_famk k A L' (-(1 / (L' : ℝ) ^ k)) α
      simp only [w, ν, Sum.elim_inr]
      rw [this, dyadic_pow]
      have hL'' : (L' : ℂ) ≠ 0 := by exact_mod_cast hL'.ne'
      push_cast; field_simp
      simp only [mul_comm α]
    have e1 : ∑ i ∈ I₁, (w (Sum.inl i) : ℂ) * phase ((ν (Sum.inl i) : ℝ) * α) =
        primeSpectrum A α * dyadic L α ^ k := by
      simp only [w, ν, Sum.elim_inl]
      exact spec_fam_dyadick k A hL α
    rw [e1, e2]; ring
  simp only [hc, hs] at h
  rw [Erdos10.Uncond.intervalIntegral_eq_Icc] at h
  refine h.trans (le_of_eq ?_)
  congr 1; funext α; rw [norm_mul, mul_pow]

lemma cfk_eq_of (k : ℕ) (A : Finset ℕ) (L n : ℕ)
    (h : ∀ a : Fin k → Fin L, sa a ≤ n ∧ ((n - sa a) ∈ A ↔ (n - sa a).Prime)) :
    cfk k A L n = ∑ a : Fin k → Fin L, if (n - sa a).Prime then Real.log ((n - sa a : ℕ) : ℝ) else 0 := by
  unfold cfk
  refine Finset.sum_congr rfl fun a _ => ?_
  obtain ⟨hle, hiff⟩ := h a
  have e : ∀ p ∈ A, (if p + sa a = n then Real.log (p : ℝ) else 0) =
      (if p = n - sa a then Real.log (p : ℝ) else 0) := by
    intro p _
    congr 1
    exact propext ⟨fun h => by omega, fun h => by omega⟩
  rw [Finset.sum_congr rfl e, Finset.sum_ite_eq']
  by_cases hm : n - sa a ∈ A
  · rw [if_pos hm, if_pos (hiff.1 hm)]
  · rw [if_neg hm, if_neg (fun hp => hm (hiff.2 hp))]

lemma inner_nonneg (A : Finset ℕ) (s n : ℕ) :
    0 ≤ ∑ p ∈ A, if p + s = n then Real.log (p : ℝ) else 0 :=
  Finset.sum_nonneg fun p _ => by split_ifs <;> first | exact Real.log_natCast_nonneg p | exact le_rfl

lemma cfk_nonneg (k : ℕ) (A : Finset ℕ) (L n : ℕ) : 0 ≤ cfk k A L n :=
  Finset.sum_nonneg fun a _ => inner_nonneg A (sa a) n

/-- **Positive inclusion** `[L']^k ⊆ [L]^k`. -/
lemma cfk_mono (k : ℕ) (A : Finset ℕ) {L' L : ℕ} (h : L' ≤ L) (n : ℕ) : cfk k A L' n ≤ cfk k A L n := by
  set g : (Fin k → Fin L') → (Fin k → Fin L) := fun a i => Fin.castLE h (a i) with hg
  have hinj : Function.Injective g := by
    intro a b hab; funext i; exact Fin.castLE_injective h (congrFun hab i)
  have hsa : ∀ a, sa (g a) = sa a := by intro a; simp [g, sa]
  set F : ℕ → ℝ := fun s => ∑ p ∈ A, if p + s = n then Real.log (p : ℝ) else 0 with hF
  unfold cfk
  calc ∑ a : Fin k → Fin L', F (sa a) = ∑ a : Fin k → Fin L', F (sa (g a)) := by simp only [hsa]
    _ = ∑ b ∈ (univ : Finset (Fin k → Fin L')).map ⟨g, hinj⟩, F (sa b) := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ b : Fin k → Fin L, F (sa b) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun b _ _ => inner_nonneg A (sa b) n)

/-! ### Perturbation at general `k` -/

lemma norm_powk_sub_le {k : ℕ} (hk : 2 ≤ k) (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖u ^ k - v ^ k‖ ≤ k * ‖u - v‖ * max ‖u‖ ‖v‖ := by
  have h := (Commute.all u v).geom_sum₂_mul k
  rw [← h, norm_mul, mul_comm]
  set m := max ‖u‖ ‖v‖ with hm
  have hm0 : 0 ≤ m := le_trans (norm_nonneg u) (le_max_left _ _)
  have hm1 : m ≤ 1 := max_le hu hv
  have hsum : ‖∑ i ∈ range k, u ^ i * v ^ (k - 1 - i)‖ ≤ k * m := by
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ range k, ‖u ^ i * v ^ (k - 1 - i)‖ ≤ m := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow]
      have h1 : ‖u‖ ^ i ≤ m ^ i := pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) i
      have h2 : ‖v‖ ^ (k - 1 - i) ≤ m ^ (k - 1 - i) := pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
      have h3 : m ^ i * m ^ (k - 1 - i) = m ^ (k - 1) := by rw [← pow_add]; congr 1; omega
      have h4 : m ^ (k - 1) ≤ m := by
        obtain ⟨j, hj⟩ : ∃ j, k - 1 = j + 1 := ⟨k - 2, by omega⟩
        rw [hj, pow_succ]
        calc m ^ j * m ≤ 1 * m := mul_le_mul_of_nonneg_right (pow_le_one₀ hm0 hm1) hm0
          _ = m := one_mul m
      calc ‖u‖ ^ i * ‖v‖ ^ (k - 1 - i) ≤ m ^ i * m ^ (k - 1 - i) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ ≤ m := by rw [h3]; exact h4
    calc ∑ i ∈ range k, ‖u ^ i * v ^ (k - 1 - i)‖ ≤ ∑ i ∈ range k, m := Finset.sum_le_sum hterm
      _ = k * m := by simp
  calc ‖u - v‖ * ‖∑ i ∈ range k, u ^ i * v ^ (k - 1 - i)‖ ≤ ‖u - v‖ * (k * m) :=
        mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
    _ = k * ‖u - v‖ * m := by ring

lemma powk_sq_le {k : ℕ} (hk : 2 ≤ k) (u v : ℂ) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) {δ : ℝ}
    (hδ : ‖u - v‖ ≤ δ) : ‖u ^ k - v ^ k‖ ^ 2 ≤ 2 * (k : ℝ) ^ 2 * δ ^ 2 * (‖v‖ ^ 2 + δ ^ 2) := by
  have h := norm_powk_sub_le hk u v hu hv
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hmax : max ‖u‖ ‖v‖ ≤ ‖v‖ + δ := by
    apply max_le _ (by linarith)
    have := norm_sub_norm_le u v
    linarith
  have h2 : ‖u ^ k - v ^ k‖ ≤ k * δ * (‖v‖ + δ) := by
    refine h.trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hδ hk0) hmax (le_max_of_le_left (norm_nonneg _))
      (by positivity)
  have h3 : 0 ≤ ‖u ^ k - v ^ k‖ := norm_nonneg _
  calc ‖u ^ k - v ^ k‖ ^ 2 ≤ (k * δ * (‖v‖ + δ)) ^ 2 := pow_le_pow_left₀ h3 h2 2
    _ = (k : ℝ) ^ 2 * δ ^ 2 * (‖v‖ + δ) ^ 2 := by ring
    _ ≤ (k : ℝ) ^ 2 * δ ^ 2 * (2 * (‖v‖ ^ 2 + δ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [sq_nonneg (‖v‖ - δ)]
    _ = 2 * (k : ℝ) ^ 2 * δ ^ 2 * (‖v‖ ^ 2 + δ ^ 2) := by ring

lemma integral_diff_lek {k : ℕ} (hk : 2 ≤ k) (A : Finset ℕ) (L L' : ℕ) {δ : ℝ}
    (hδ : ∀ α, ‖dyadic L α - dyadic L' α‖ ≤ δ) :
    ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ k - dyadic L' α ^ k‖ ^ 2 ≤
      2 * (k : ℝ) ^ 2 * δ ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        2 * (k : ℝ) ^ 2 * δ ^ 4 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2) := by
  have hpt : ∀ α, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ k - dyadic L' α ^ k‖ ^ 2 ≤
      2 * (k : ℝ) ^ 2 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        2 * (k : ℝ) ^ 2 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2 := by
    intro α
    have h := powk_sq_le hk (dyadic L α) (dyadic L' α) (norm_dyadic_le _ _) (norm_dyadic_le _ _) (hδ α)
    have h3 : 0 ≤ ‖primeSpectrum A α‖ ^ 2 := sq_nonneg _
    have := mul_le_mul_of_nonneg_left h h3
    nlinarith
  have hc0 : Continuous fun α => ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ k - dyadic L' α ^ k‖ ^ 2 :=
    ((cont_PS A).norm.pow 2).mul ((((cont_dyadic L).pow k).sub ((cont_dyadic L').pow k)).norm.pow 2)
  have hc1 := cont_SZ A L'
  have hc2 : Continuous fun α => ‖primeSpectrum A α‖ ^ 2 := (cont_PS A).norm.pow 2
  have i1 : IntegrableOn (fun α => 2 * (k : ℝ) ^ 2 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2))
      (Set.Icc (0 : ℝ) 1) := integrable_cont (continuous_const.mul hc1)
  have i2 : IntegrableOn (fun α => 2 * (k : ℝ) ^ 2 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2) (Set.Icc (0 : ℝ) 1) :=
    integrable_cont (continuous_const.mul hc2)
  have hI : ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum A α‖ ^ 2 * ‖dyadic L α ^ k - dyadic L' α ^ k‖ ^ 2 ≤
      ∫ α in Set.Icc (0 : ℝ) 1, (2 * (k : ℝ) ^ 2 * δ ^ 2 * (‖primeSpectrum A α‖ ^ 2 * ‖dyadic L' α‖ ^ 2) +
        2 * (k : ℝ) ^ 2 * δ ^ 4 * ‖primeSpectrum A α‖ ^ 2) :=
    setIntegral_mono (integrable_cont hc0) (i1.add i2) hpt
  rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hI
  exact hI

/-! ### Lengths and supports -/

lemma Lxk_bounds {k : ℕ} (hk : 1 ≤ k) {X : ℝ} (hX : 0 < X) (hℓ : (k : ℝ) + 2 ≤ Real.logb 2 X) :
    Real.logb 2 X - k - 3 ≤ (Lx k X : ℝ) ∧ (Lx k X : ℝ) ≤ Real.logb 2 X := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk4 : (0 : ℝ) < 4 * k := by linarith
  have hc0 : 0 ≤ Real.logb 2 (4 * k) := Real.logb_nonneg (by norm_num) (by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith)
  have hc1 : Real.logb 2 (4 * k) ≤ k + 2 := by
    have h1 : (4 * k : ℝ) ≤ 2 ^ ((k : ℝ) + 2) := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast this.le
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
      norm_num
      linarith
    calc Real.logb 2 (4 * k) ≤ Real.logb 2 (2 ^ ((k : ℝ) + 2)) := Real.logb_le_logb_of_le (by norm_num) hk4 h1
      _ = k + 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have e : Real.logb 2 (X / (4 * ((k : ℕ) : ℝ))) = Real.logb 2 X - Real.logb 2 (4 * k) := by
    rw [Real.logb_div hX.ne' hk4.ne']
  unfold Lx
  rw [e]
  have h0 : 0 ≤ Real.logb 2 X - Real.logb 2 (4 * k) := by linarith
  constructor
  · have := Nat.lt_floor_add_one (Real.logb 2 X - Real.logb 2 (4 * k)); linarith
  · have := Nat.floor_le h0; linarith

lemma RPsum_eq_cfk {k : ℕ} (hk : 0 < k) {X : ℝ} (hX : 4 * (k : ℝ) ≤ X) {n : ℕ} (hn : n ∈ targets X) :
    RPsum (tupleShifts k X) n = cfk k (Bset X) (Lx k X) n := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hX0 : 0 ≤ X := by linarith
  obtain ⟨hn1, hn2, hno⟩ := (mem_prWindow_targets hX0).1 hn
  rw [RPsum_tupleShifts_eq, cfk_eq_of]
  intro a
  have hs := tupleShift_le_quarter hk hX a
  have hle : sa a ≤ n := by
    have : (sa a : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine ⟨hle, ⟨fun h => ((mem_Bset hX0).1 h).1, fun hp => (mem_Bset hX0).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
  · rw [Nat.cast_sub hle]; linarith
  · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
    linarith

lemma cfk_B_eq_W {k : ℕ} {X : ℝ} (hX : 0 ≤ X) {L' : ℕ}
    (hsh : (k : ℝ) * ((2 ^ L' : ℕ) : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ))
    (hsmall : 10 * ((2 ^ bitLength X : ℕ) : ℝ) ≤ X / 2) {n : ℕ} (hn : n ∈ targets X) :
    cfk k (Bset X) L' n = cfk k (inputPrimes .window X) L' n := by
  obtain ⟨hn1, hn2, hno⟩ := (mem_prWindow_targets hX).1 hn
  have h2p : (0 : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ) := by positivity
  have hcond : ∀ a : Fin k → Fin L', sa a ≤ n ∧ (n : ℝ) - sa a > X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) ∧
      (n : ℝ) - sa a > X / 2 := by
    intro a
    have hs0 : (sa a : ℝ) ≤ k * ((2 ^ L' : ℕ) : ℝ) := by
      have := sa_le a; exact_mod_cast this
    have hs : (sa a : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ) := hs0.trans hsh
    have hle : sa a ≤ n := by
      have : (sa a : ℝ) ≤ n := by linarith
      exact_mod_cast this
    exact ⟨hle, by linarith, by linarith⟩
  rw [cfk_eq_of, cfk_eq_of]
  · intro a
    obtain ⟨hle, hgt, _⟩ := hcond a
    refine ⟨hle, ⟨fun h => ((mem_W hX).1 h).1, fun hp => (mem_W hX).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
    · rw [Nat.cast_sub hle]; linarith
    · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
      linarith
  · intro a
    obtain ⟨hle, _, hgt⟩ := hcond a
    refine ⟨hle, ⟨fun h => ((mem_Bset hX).1 h).1, fun hp => (mem_Bset hX).2 ⟨hp, sub_odd hno (sa_even a) hle, ?_, ?_⟩⟩⟩
    · rw [Nat.cast_sub hle]; linarith
    · rw [Nat.cast_sub hle]; have : (0 : ℝ) ≤ sa a := by positivity
      linarith

/-- `(L/(L − k))^{2k} ≤ 1 + η` once `4k² ≤ η L` -/
lemma ratio_pow_le {k L : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (hkL : k < L)
    (hL : 4 * (k : ℝ) ^ 2 ≤ η * L) :
    ((L : ℝ) / ((L - k : ℕ) : ℝ)) ^ (2 * k) ≤ 1 + η := by
  have hLr : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hLk : ((L - k : ℕ) : ℝ) = L - k := by rw [Nat.cast_sub hkL.le]
  have hLk0 : (0 : ℝ) < ((L - k : ℕ) : ℝ) := by exact_mod_cast (show 0 < L - k by omega)
  set a : ℝ := -((k : ℝ) / L) with ha
  have hk0 : (0 : ℝ) ≤ k := by positivity
  have hkL' : (k : ℝ) ≤ L := by exact_mod_cast hkL.le
  have ha2 : -2 ≤ a := by
    rw [ha, neg_le_neg_iff.symm.trans (by rfl)]
    have : (k : ℝ) / L ≤ 1 := (div_le_one hLr).2 hkL'
    linarith
  have hb := one_add_mul_le_pow ha2 (2 * k)
  have hr : 1 + a = ((L - k : ℕ) : ℝ) / L := by rw [hLk, ha]; field_simp; ring
  rw [hr] at hb
  have hsmall : (2 * k : ℕ) * ((k : ℝ) / L) ≤ η / 2 := by
    push_cast
    rw [show 2 * (k : ℝ) * (k / L) = 2 * (k : ℝ) ^ 2 / L by ring, div_le_iff₀ hLr]
    linarith
  have hlow : 1 - η / 2 ≤ (((L - k : ℕ) : ℝ) / L) ^ (2 * k) := by
    have : (1 : ℝ) + ((2 * k : ℕ) : ℝ) * a = 1 - ((2 * k : ℕ) : ℝ) * ((k : ℝ) / L) := by rw [ha]; ring
    rw [this] at hb
    linarith
  have hpos : 0 < 1 - η / 2 := by linarith
  have e : ((L : ℝ) / ((L - k : ℕ) : ℝ)) ^ (2 * k) = 1 / (((L - k : ℕ) : ℝ) / L) ^ (2 * k) := by
    rw [one_div, ← inv_pow, inv_div]
  rw [e, div_le_iff₀ (lt_of_lt_of_le hpos hlow)]
  have : (1 + η) * (1 - η / 2) ≥ 1 := by nlinarith
  nlinarith

/-! ### Arithmetic -/

lemma aux_len {t ℓ : ℝ} (ht : 0 ≤ t) (h : 4 * (t + 3) ^ 2 ≤ ℓ) :
    t + 2 ≤ ℓ ∧ 2 * t + 6 ≤ ℓ ∧ 2 * (t + 3) ≤ Real.sqrt ℓ := by
  have h1 : t + 2 ≤ 4 * (t + 3) ^ 2 := by nlinarith
  have h2 : 2 * t + 6 ≤ 4 * (t + 3) ^ 2 := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [Real.le_sqrt (by positivity) (by nlinarith)]
  nlinarith

lemma aux_Ls {ℓ sq L t : ℝ} (ht : 0 ≤ t) (hss : sq * sq = ℓ) (hsq : 2 * (t + 3) ≤ sq)
    (hb1 : ℓ - sq - 1 < L) : t + 1 ≤ L := by
  have p1 := mul_le_mul_of_nonneg_right hsq (show 0 ≤ sq by linarith)
  have p2 : 0 ≤ (2 * t + 4) * sq := mul_nonneg (by linarith) (by linarith)
  nlinarith

lemma aux_num {η a : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (ha : 0 ≤ a) :
    (1 + η) * ((1 + η) * a) ≤ a + 3 * η * a := by nlinarith [mul_nonneg h0 ha, mul_nonneg (mul_nonneg h0 h0) ha]

lemma aux_sqhalf {ℓ L : ℝ} (hℓ : 0 ≤ ℓ) (h : ℓ / 2 ≤ L) : ℓ ^ 2 / 4 ≤ L ^ 2 := by
  have := pow_le_pow_left₀ (by linarith) h 2
  have e : (ℓ / 2) ^ 2 = ℓ ^ 2 / 4 := by ring
  linarith

lemma aux_logsq {ℓ L lg : ℝ} (hℓ : 1000 ≤ ℓ) (hlg : lg ≤ ℓ) (h : ℓ / 2 ≤ L) : 32 * lg ≤ L ^ 2 := by
  have h1 := aux_sqhalf (by linarith) h
  have h2 : 1000 * ℓ ≤ ℓ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hℓ (by linarith)
  linarith

lemma aux_kk {ℓ L t : ℝ} (hℓ : 0 ≤ ℓ) (ht : 256 * t ^ 2 ≤ ℓ) (h : ℓ / 2 ≤ L) :
    64 * t ^ 2 * ℓ ≤ L ^ 2 := by
  have h1 := aux_sqhalf hℓ h
  have h2 : 256 * t ^ 2 * ℓ ≤ ℓ ^ 2 := by rw [sq ℓ]; exact mul_le_mul_of_nonneg_right ht hℓ
  linarith

lemma aux_d1 {ℓ Lf D sq : ℝ} (hℓ : 0 < ℓ) (hD0 : 0 ≤ D) (hD : D ≤ 2 * sq) (hsq0 : 0 ≤ sq)
    (hLf : ℓ / 2 ≤ Lf) : 2 * D * ℓ ≤ 8 * sq * Lf := by
  have h1 : 2 * D * ℓ ≤ 2 * (2 * sq) * ℓ := mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  have h2 : ℓ ≤ 2 * Lf := by linarith
  have h3 : 4 * sq * ℓ ≤ 4 * sq * (2 * Lf) := mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

end PRWG

open PRW PRWG in
set_option maxHeartbeats 6400000 in
/-- **Prime-only transfer from the trimmed length to the exact length `Lx k X`, every `k ≥ 2`.** -/
theorem prWindow_length_transfer_general {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hA : 0 ≤ A)
    (hAdd : DyadicGRH.SignedAdditiveGRH) (hS : SelbergWindowInput)
    (hshort : ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (∫ α in unitInterval, monomialDensity .window X k α) ≤ (A + ε) * X) :
    ∀ ε > 0, ∀ᶠ X : ℝ in atTop,
      (∑ n ∈ targets X, RPsum (tupleShifts k X) n ^ 2) ≤
        (A + ε) * X * ((tupleShifts k X).length : ℝ) ^ 2 := by
  intro ε hε
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0r : (0 : ℝ) ≤ k := by positivity
  have hk0 : 0 < k := by omega
  have hPNT := primeNumber_of_primeAdditive (primeAdditiveEstimate_of_grh .prefix hAdd)
  have hdiag := normalized_diagonal .window (log_diagonal_of_pnt .window hPNT)
  have hone := onePower_total .window singularAverageConstant singularAverageConstant_nonneg
    eventually_bitLength_pos (pair_bound_window hS) singularAverageInput_exact hdiag
  have hone1 := hone 1 one_pos
  have hhalf : Tendsto (fun X : ℝ => X / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
  have hone2 := hhalf.eventually hone1
  clear hone hdiag hPNT
  set K0 := pairFactor .window * singularAverageConstant + Real.log 2 + 1 with hK0
  have hK0pos : 0 ≤ K0 := by
    have := singularAverageConstant_nonneg
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    rw [hK0]; norm_num [pairFactor]; positivity
  set η := min 1 (ε / (8 * (A + ε + 1))) with hηdef
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (8 * (A + ε + 1)) := min_le_right _ _
  set K1 := 4 * K0 + 1 with hK1
  have hK1pos : 0 ≤ K1 := by positivity
  set η' := ε * η / 8 with hη'def
  have hη'0 : 0 < η' := by positivity
  set Cd : ℝ := 128 * (k : ℝ) ^ 2 * (2 * K1 + 1) + 65536 * (k : ℝ) ^ 2 with hCd
  set M : ℝ := max (max 1000 (4 * ((k : ℝ) + 3) ^ 2))
    (max (256 * (k : ℝ) ^ 2 + 8 * (k : ℝ) ^ 2 / η) (Cd / η')) with hM
  filter_upwards [hshort (ε / 4) (by positivity), hone1, hone2, eventually_big M] with X hsh h1 h2 hbig
  clear hone1 hone2 hshort
  obtain ⟨hX0, hℓM⟩ := hbig
  set ℓ := Real.logb 2 X with hℓdef
  have hℓ1000 : 1000 ≤ ℓ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hℓM
  have hℓk : 4 * ((k : ℝ) + 3) ^ 2 ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hℓM
  have hℓ256' : 256 * (k : ℝ) ^ 2 + 8 * (k : ℝ) ^ 2 / η ≤ ℓ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hℓM
  have hℓK : Cd / η' ≤ ℓ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hℓM
  have hq1 : 0 ≤ 8 * (k : ℝ) ^ 2 / η := by positivity
  have hq2 : 0 ≤ 256 * (k : ℝ) ^ 2 := by positivity
  have hℓ256 : 256 * (k : ℝ) ^ 2 ≤ ℓ := by linarith
  have hℓ8 : 8 * (k : ℝ) ^ 2 / η ≤ ℓ := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  obtain ⟨hk2ℓ, hk6ℓ, hsq⟩ := aux_len hk0r hℓk
  obtain ⟨hbpos, -, -, hbhalf, -, hsmall⟩ := facts hX0 (by linarith)
  set Ls := bitLength X with hLs
  set Lf := Lx k X with hLf
  set Ls2 := bitLength (X / 2) with hLs2
  have hss : Real.sqrt ℓ * Real.sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
  have hsq0 : 0 ≤ Real.sqrt ℓ := Real.sqrt_nonneg _
  have hb1 := bitLength_gt X
  have hb2 := bitLength_le X (by rw [← hℓdef]; linarith)
  rw [← hℓdef, ← hLs] at hb1 hb2
  have hLsk : k + 1 ≤ Ls := by
    have : (k : ℝ) + 1 ≤ Ls := aux_Ls hk0r hss hsq hb1
    exact_mod_cast this
  obtain ⟨hLf1, hLf2⟩ := Lxk_bounds (k := k) (by omega) hX0 (by rw [← hℓdef]; exact hk2ℓ)
  rw [← hℓdef, ← hLf] at hLf1 hLf2
  have hLsLf : Ls ≤ Lf := by
    have : (Ls : ℝ) ≤ Lf := by linarith
    exact_mod_cast this
  set Lp := Ls - k with hLp
  have hLpr : (Lp : ℝ) = Ls - k := by rw [hLp, Nat.cast_sub (by omega)]
  have hLppos : 0 < Lp := by omega
  have hLpLs : Lp ≤ Ls := Nat.sub_le _ _
  have hLpLf : Lp ≤ Lf := hLpLs.trans hLsLf
  have hLfpos : 0 < Lf := lt_of_lt_of_le hbpos hLsLf
  have hLsr : (0 : ℝ) < Ls := by exact_mod_cast hbpos
  have hLfr : (0 : ℝ) < Lf := by exact_mod_cast hLfpos
  have hLpr0 : (0 : ℝ) < Lp := by exact_mod_cast hLppos
  have hLpLf' : (Lp : ℝ) ≤ Lf := by exact_mod_cast hLpLf
  -- `X ≥ 4k`, `X ≥ 4`
  have hX4k : 4 * (k : ℝ) ≤ X := by
    have e1 : (2 : ℝ) ^ ℓ = X := Real.rpow_logb (by norm_num) (by norm_num) hX0
    have e2 : (2 : ℝ) ^ ((k : ℝ) + 2) ≤ (2 : ℝ) ^ ℓ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hk2ℓ
    have e3 : 4 * (k : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) + 2) := by
      have : k < 2 ^ k := Nat.lt_two_pow_self
      have h4 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast this.le
      rw [Real.rpow_add (by norm_num), Real.rpow_natCast]; norm_num; linarith
    linarith
  have hX4 : 4 ≤ X := by linarith
  have hLs2le : Ls2 ≤ Ls := bitLength_half_le hX4
  have hLs2ge : Ls ≤ Ls2 + 1 := bitLength_le_half_succ hX4
  -- logs
  have hlogX : Real.log X = ℓ * Real.log 2 := by
    rw [hℓdef, Real.logb, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
  have hlogX1 : Real.log X ≤ ℓ := by
    rw [hlogX]; exact mul_le_of_le_one_right hℓ0.le (by linarith [Real.log_two_lt_d9])
  have hlogX0 : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  -- the B-energy at the trimmed length
  have hIW : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2) ≤
      K0 * X := h1
  have hIW2 : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2 *
      ‖dyadic Ls2 α‖ ^ 2) ≤ K0 * (X / 2) := h2
  have hsw : ∀ α, ‖dyadic Ls α - dyadic Ls2 α‖ ≤ 2 / (Ls : ℝ) := by
    intro α
    refine (dyadic_sub_le hLs2le hbpos α).trans ?_
    rw [div_le_div_iff_of_pos_right hLsr]
    have : (Ls : ℝ) ≤ Ls2 + 1 := by exact_mod_cast hLs2ge
    linarith
  have hSW2 : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2) ≤
      2 * X * Real.log X := by
    rw [integral_PS_sq]; exact sum_log_sq_le (by linarith) (W_sub X)
  have hIB : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Ls α‖ ^ 2) ≤ K1 * X := by
    have a1 := integral_mono_set (B_sub hX0) Ls
    have a2 := integral_union_le (inputPrimes .window X) (inputPrimes .window (X / 2)) Ls
    have a3 := integral_switch (inputPrimes .window (X / 2)) Ls Ls2 hsw
    have a4 : 32 * Real.log X ≤ (Ls : ℝ) ^ 2 := aux_logsq hℓ1000 hlogX1 hbhalf
    have a5 : 2 * (2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X)) ≤ X := by
      have e : 2 * (2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X)) = 32 * Real.log X * X / (Ls : ℝ) ^ 2 := by
        field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left a4 hX0.le
      linarith
    have a6 : 2 * (2 / (Ls : ℝ)) ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1,
        ‖primeSpectrum (inputPrimes .window (X / 2)) α‖ ^ 2) ≤ 2 * (2 / (Ls : ℝ)) ^ 2 * (2 * X * Real.log X) :=
      mul_le_mul_of_nonneg_left hSW2 (by positivity)
    rw [hK1]; linarith
  have hSB : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2) ≤ 8 * X * ℓ := by
    rw [integral_PS_sq]
    refine (sum_log_sq_le (by linarith) (Bset_sub X)).trans ?_
    have hl2 : Real.log (2 * X) ≤ 2 * ℓ := by
      rw [Real.log_mul (by norm_num) hX0.ne']; have := Real.log_two_lt_d9; linarith
    have := mul_le_mul_of_nonneg_left hl2 (show 0 ≤ 2 * (2 * X) by positivity)
    linarith
  have hSB0 : 0 ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun α _ => by positivity)
  -- the B-energy at the shortened length `Lp`
  have hswp : ∀ α, ‖dyadic Lp α - dyadic Ls α‖ ≤ 2 * (k : ℝ) / (Ls : ℝ) := by
    intro α
    rw [norm_sub_rev]
    refine (dyadic_sub_le hLpLs hbpos α).trans (le_of_eq ?_)
    rw [hLpr]; ring
  have hIBp : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Lp α‖ ^ 2) ≤
      (2 * K1 + 1) * X := by
    have a1 := integral_switch (Bset X) Lp Ls hswp
    have b1 : 2 * (2 * (k : ℝ) / (Ls : ℝ)) ^ 2 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2) ≤
        2 * (2 * (k : ℝ) / (Ls : ℝ)) ^ 2 * (8 * X * ℓ) := mul_le_mul_of_nonneg_left hSB (by positivity)
    have b2 : 2 * (2 * (k : ℝ) / (Ls : ℝ)) ^ 2 * (8 * X * ℓ) = 64 * (k : ℝ) ^ 2 * ℓ * X / (Ls : ℝ) ^ 2 := by
      field_simp; ring
    have b3 : 64 * (k : ℝ) ^ 2 * ℓ * X / (Ls : ℝ) ^ 2 ≤ X := by
      rw [div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_left (aux_kk hℓ0.le hℓ256 hbhalf) hX0.le
      linarith
    linarith
  have hIBp0 : 0 ≤ ∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Lp α‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Icc (fun α _ => by positivity)
  -- the perturbation integral
  set dk : ℝ := 2 * ((Lf : ℝ) - Lp) / Lf with hdk
  have hdy : ∀ α, ‖dyadic Lf α - dyadic Lp α‖ ≤ dk := fun α => dyadic_sub_le hLpLf hLfpos α
  have hdk0 : 0 ≤ dk := by rw [hdk]; apply div_nonneg _ hLfr.le; linarith
  have hdk2 : dk ^ 2 ≤ 64 / ℓ := by
    have hdiff : (Lf : ℝ) - Lp ≤ 2 * Real.sqrt ℓ := by rw [hLpr]; linarith
    have hLfh : ℓ / 2 ≤ (Lf : ℝ) := by linarith
    have hd1 : dk ≤ 8 * Real.sqrt ℓ / ℓ := by
      rw [hdk, div_le_div_iff₀ hLfr hℓ0]
      exact aux_d1 hℓ0 (by linarith) hdiff hsq0 hLfh
    calc dk ^ 2 ≤ (8 * Real.sqrt ℓ / ℓ) ^ 2 := pow_le_pow_left₀ hdk0 hd1 2
      _ = 64 * (Real.sqrt ℓ * Real.sqrt ℓ) / (ℓ * ℓ) := by ring
      _ = 64 / ℓ := by rw [hss]; field_simp
  have hD : (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 *
      ‖dyadic Lf α ^ k - dyadic Lp α ^ k‖ ^ 2) ≤ η' * X := by
    refine (integral_diff_lek hk (Bset X) Lf Lp hdy).trans ?_
    have hd4 : dk ^ 4 ≤ (64 / ℓ) ^ 2 := by
      rw [show dk ^ 4 = (dk ^ 2) ^ 2 by ring]; exact pow_le_pow_left₀ (sq_nonneg _) hdk2 2
    have t1 : 2 * (k : ℝ) ^ 2 * dk ^ 2 *
        (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2 * ‖dyadic Lp α‖ ^ 2) ≤
        2 * (k : ℝ) ^ 2 * (64 / ℓ) * ((2 * K1 + 1) * X) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hdk2 (by positivity)) hIBp hIBp0 (by positivity)
    have t2 : 2 * (k : ℝ) ^ 2 * dk ^ 4 * (∫ α in Set.Icc (0 : ℝ) 1, ‖primeSpectrum (Bset X) α‖ ^ 2) ≤
        2 * (k : ℝ) ^ 2 * (64 / ℓ) ^ 2 * (8 * X * ℓ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hd4 (by positivity)) hSB hSB0 (by positivity)
    have t3 : 2 * (k : ℝ) ^ 2 * (64 / ℓ) * ((2 * K1 + 1) * X) + 2 * (k : ℝ) ^ 2 * (64 / ℓ) ^ 2 * (8 * X * ℓ) =
        Cd / ℓ * X := by rw [hCd]; field_simp; ring
    have t4 : Cd / ℓ ≤ η' := by
      rw [div_le_iff₀ hℓ0]; rw [div_le_iff₀ hη'0] at hℓK; linarith
    have t5 : Cd / ℓ * X ≤ η' * X := mul_le_mul_of_nonneg_right t4 hX0.le
    linarith
  -- coefficients
  have hT1 : ∑ n ∈ targets X, (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k - cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2 ≤
      η' * X := (parseval_diffk k (Bset X) hLfpos hLppos (targets X)).trans hD
  have hshift : (k : ℝ) * ((2 ^ Lp : ℕ) : ℝ) ≤ ((2 ^ Ls : ℕ) : ℝ) := by
    have h1' : k * 2 ^ Lp ≤ 2 ^ Ls := by
      have h2' : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
      have h3' : 2 ^ Ls = 2 ^ Lp * 2 ^ k := by rw [← pow_add]; congr 1; omega
      rw [h3', mul_comm (2 ^ Lp)]; exact Nat.mul_le_mul_right _ h2'
    have : ((k * 2 ^ Lp : ℕ) : ℝ) ≤ ((2 ^ Ls : ℕ) : ℝ) := by exact_mod_cast h1'
    rwa [Nat.cast_mul] at this
  have hratio : ((Ls : ℝ) / ((Ls - k : ℕ) : ℝ)) ^ (2 * k) ≤ 1 + η := by
    refine ratio_pow_le (k := k) (L := Ls) hη0 hη1 (by omega) ?_
    have e1 := (div_le_iff₀ hη0).1 hℓ8
    have e2 := mul_le_mul_of_nonneg_left hbhalf hη0.le
    linarith
  have hT2 : ∑ n ∈ targets X, (cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2 ≤ (1 + η) * ((A + ε / 4) * X) := by
    have hpt : ∀ n ∈ targets X, (cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2 ≤
        ((Ls : ℝ) / (Lp : ℝ)) ^ (2 * k) * (cfk k (inputPrimes .window X) Ls n / (Ls : ℝ) ^ k) ^ 2 := by
      intro n hn
      rw [cfk_B_eq_W hX0.le hshift hsmall hn]
      have hm := cfk_mono k (inputPrimes .window X) hLpLs n
      have h0 := cfk_nonneg k (inputPrimes .window X) Lp n
      have e : ((Ls : ℝ) / (Lp : ℝ)) ^ (2 * k) * (cfk k (inputPrimes .window X) Ls n / (Ls : ℝ) ^ k) ^ 2 =
          (cfk k (inputPrimes .window X) Ls n / (Lp : ℝ) ^ k) ^ 2 := by
        rw [mul_comm 2 k, pow_mul, div_pow (Ls : ℝ) (Lp : ℝ) k, ← mul_pow]
        congr 1
        field_simp
      rw [e]
      apply pow_le_pow_left₀ (div_nonneg h0 (by positivity))
      exact div_le_div_of_nonneg_right hm (by positivity)
    have hP := (parseval_onek k (inputPrimes .window X) hbpos (targets X)).trans hsh
    have hS0 : 0 ≤ ∑ n ∈ targets X, (cfk k (inputPrimes .window X) Ls n / (Ls : ℝ) ^ k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ n ∈ targets X, (cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2
        ≤ ∑ n ∈ targets X, ((Ls : ℝ) / (Lp : ℝ)) ^ (2 * k) *
            (cfk k (inputPrimes .window X) Ls n / (Ls : ℝ) ^ k) ^ 2 := Finset.sum_le_sum hpt
      _ = ((Ls : ℝ) / (Lp : ℝ)) ^ (2 * k) *
            ∑ n ∈ targets X, (cfk k (inputPrimes .window X) Ls n / (Ls : ℝ) ^ k) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ (1 + η) * ((A + ε / 4) * X) := mul_le_mul hratio hP hS0 (by linarith)
  have hmix : ∑ n ∈ targets X, (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k) ^ 2 ≤
      (1 + η) * ∑ n ∈ targets X, (cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2 +
        (1 + 1 / η) * ∑ n ∈ targets X,
          (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k - cfk k (Bset X) Lp n / (Lp : ℝ) ^ k) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun n _ => sq_mix _ _ η hη0
  have hnum : (1 + η) * ((1 + η) * ((A + ε / 4) * X)) + (1 + 1 / η) * (η' * X) ≤ (A + ε) * X := by
    have hpos : 0 < A + ε + 1 := by linarith
    have c0 : η * (A + ε / 4) ≤ ε / 8 := by
      have e : ε / (8 * (A + ε + 1)) * (A + ε + 1) = ε / 8 := by field_simp
      calc η * (A + ε / 4) ≤ η * (A + ε + 1) := mul_le_mul_of_nonneg_left (by linarith) hη0.le
        _ ≤ ε / (8 * (A + ε + 1)) * (A + ε + 1) := mul_le_mul_of_nonneg_right hη2 hpos.le
        _ = ε / 8 := e
    have c2 : (1 + 1 / η) * η' ≤ ε / 4 := by
      have e : (1 + 1 / η) * η' = ε * η / 8 + ε / 8 := by rw [hη'def]; field_simp
      rw [e]
      have : ε * η ≤ ε := mul_le_of_le_one_right hε.le hη1
      linarith
    have c3 := aux_num hη0.le hη1 (show 0 ≤ A + ε / 4 by linarith)
    have : (1 + η) * ((1 + η) * (A + ε / 4)) + (1 + 1 / η) * η' ≤ A + ε := by linarith
    have e : (1 + η) * ((1 + η) * ((A + ε / 4) * X)) + (1 + 1 / η) * (η' * X) =
        ((1 + η) * ((1 + η) * (A + ε / 4)) + (1 + 1 / η) * η') * X := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right this hX0.le
  have hfinal : ∑ n ∈ targets X, (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k) ^ 2 ≤ (A + ε) * X := by
    have := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 1 + η by linarith)
    have := mul_le_mul_of_nonneg_left hT1 (show 0 ≤ 1 + 1 / η by positivity)
    linarith
  -- back to the exact count
  have hRP : ∀ n ∈ targets X, RPsum (tupleShifts k X) n ^ 2 =
      (Lf : ℝ) ^ (k * 2) * (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k) ^ 2 := by
    intro n hn
    rw [RPsum_eq_cfk hk0 hX4k hn, ← hLf, pow_mul, div_pow]
    field_simp
  rw [Finset.sum_congr rfl hRP, ← Finset.mul_sum, tupleShifts_length]
  push_cast
  rw [← pow_mul]
  calc (Lf : ℝ) ^ (k * 2) * ∑ n ∈ targets X, (cfk k (Bset X) Lf n / (Lf : ℝ) ^ k) ^ 2 ≤
      (Lf : ℝ) ^ (k * 2) * ((A + ε) * X) := mul_le_mul_of_nonneg_left hfinal (by positivity)
    _ = (A + ε) * X * (Lf : ℝ) ^ (k * 2) := by ring

end

end Erdos10.Explicit.Signed
