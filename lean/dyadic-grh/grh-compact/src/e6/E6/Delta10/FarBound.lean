import E6.Delta10.BinBound

/-!
# A uniform bound for the equal-sum count

The number of ordered representations of `n` as a sum of `K` powers of two is at most
`c_K = ∏_{k ≤ K} k (⌊log₂ k⌋ + 1)`, uniformly in `n` and in the range of exponents: the largest summand
`2^j` satisfies `n/K ≤ 2^j ≤ n`, which leaves at most `⌊log₂ K⌋ + 1` values of `j`, at one of `K`
positions. Hence `D_K(b) ≤ c_K b^K`.
-/

open Finset

namespace Erdos10.Delta10

/-- `c_K = ∏_{k ≤ K} k (⌊log₂ k⌋ + 1)`. -/
def cmax : ℕ → ℕ
  | 0 => 1
  | K + 1 => (K + 1) * (Nat.log 2 (K + 1) + 1) * cmax K

lemma cnt_zero_le (b n : ℕ) : cnt 0 b n ≤ 1 := by
  unfold cnt
  calc (univ.filter _).card ≤ (univ : Finset (Fin 0 → Fin b)).card := card_filter_le _ _
    _ = 1 := by simp

/-- The exponent of a largest summand lies in `[log₂ n - log₂ K', log₂ n]`. -/
lemma top_exp_mem {K' n j : ℕ} (hK' : 0 < K') (h1 : 2 ^ j ≤ n) (h2 : n ≤ K' * 2 ^ j) :
    j ∈ Icc (Nat.log 2 n - Nat.log 2 K') (Nat.log 2 n) := by
  have hn : n ≠ 0 := by have := Nat.one_le_two_pow (n := j); omega
  rw [mem_Icc]
  constructor
  · -- `2^{log n} ≤ n ≤ K' 2^j < 2^{log K' + 1} 2^j`
    have a1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn
    have a2 : K' < 2 ^ (Nat.log 2 K' + 1) := Nat.lt_pow_succ_log_self (by norm_num) K'
    have a3 : 2 ^ Nat.log 2 n < 2 ^ (Nat.log 2 K' + 1 + j) := by
      rw [pow_add]
      calc 2 ^ Nat.log 2 n ≤ n := a1
        _ ≤ K' * 2 ^ j := h2
        _ < 2 ^ (Nat.log 2 K' + 1) * 2 ^ j :=
            Nat.mul_lt_mul_of_pos_right a2 (Nat.two_pow_pos j)
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp a3
    omega
  · exact Nat.le_log_of_pow_le (by norm_num) h1

theorem cnt_le_cmax (K b n : ℕ) : cnt K b n ≤ cmax K := by
  induction K generalizing n with
  | zero => simpa [cmax] using cnt_zero_le b n
  | succ K ih =>
    classical
    set L := Nat.log 2 (K + 1)
    -- index of a largest entry
    have hmax : ∀ a : Fin (K + 1) → Fin b, ∃ i, ∀ j, a j ≤ a i := fun a => by
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image univ a univ_nonempty
      exact ⟨i, fun j => hi j (mem_univ j)⟩
    let im : (Fin (K + 1) → Fin b) → Fin (K + 1) := fun a => Classical.choose (hmax a)
    have him : ∀ (a : Fin (K + 1) → Fin b) (j : Fin (K + 1)), a j ≤ a (im a) :=
      fun a => Classical.choose_spec (hmax a)
    set S := univ.filter (fun a : Fin (K + 1) → Fin b => ∑ i, 2 ^ (a i : ℕ) = n)
    set J := Icc (Nat.log 2 n - L) (Nat.log 2 n)
    set T := (univ ×ˢ J).sigma (fun p : Fin (K + 1) × ℕ =>
      univ.filter (fun r : Fin K → Fin b => ∑ i, 2 ^ (r i : ℕ) = n - 2 ^ p.2))
    let φ : (Fin (K + 1) → Fin b) → Σ _ : Fin (K + 1) × ℕ, Fin K → Fin b :=
      fun a => ⟨(im a, (a (im a) : ℕ)), Fin.removeNth (im a) a⟩
    have hsplit : ∀ a : Fin (K + 1) → Fin b, ∑ i, 2 ^ (a i : ℕ)
        = 2 ^ (a (im a) : ℕ) + ∑ i, 2 ^ (Fin.removeNth (im a) a i : ℕ) := fun a =>
      Fin.sum_univ_succAbove (fun i => 2 ^ (a i : ℕ)) (im a)
    have hmaps : ∀ a ∈ S, φ a ∈ T := by
      intro a ha
      simp only [S, mem_filter, mem_univ, true_and] at ha
      simp only [T, φ, mem_sigma, mem_product, mem_univ, true_and, mem_filter]
      have hs := hsplit a
      refine ⟨?_, by omega⟩
      apply top_exp_mem (K' := K + 1) (Nat.succ_pos K)
      · rw [← ha, hs]; omega
      · rw [← ha]
        calc ∑ i, 2 ^ (a i : ℕ) ≤ ∑ _i : Fin (K + 1), 2 ^ (a (im a) : ℕ) :=
              sum_le_sum (fun i _ => Nat.pow_le_pow_right (by norm_num) (him a i))
          _ = (K + 1) * 2 ^ (a (im a) : ℕ) := by simp
    have hinj : Set.InjOn φ S := by
      intro a _ a' _ h
      simp only [φ, Sigma.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      have h3' : Fin.removeNth (im a) a = Fin.removeNth (im a') a' := eq_of_heq h3
      have hv : a (im a) = a' (im a') := Fin.ext h2
      rw [← Fin.insertNth_self_removeNth (im a) a, ← Fin.insertNth_self_removeNth (im a') a', h1,
        ← h1, hv, h3', h1]
    have hcard := card_le_card_of_injOn φ hmaps hinj
    have hT : T.card ≤ (K + 1) * (L + 1) * cmax K := by
      simp only [T, card_sigma]
      calc ∑ p ∈ univ ×ˢ J, (univ.filter (fun r : Fin K → Fin b =>
              ∑ i, 2 ^ (r i : ℕ) = n - 2 ^ p.2)).card
          ≤ ∑ _p ∈ univ ×ˢ J, cmax K := sum_le_sum (fun p _ => ih (n - 2 ^ p.2))
        _ ≤ (K + 1) * (L + 1) * cmax K := by
          rw [sum_const, card_product, card_univ, Fintype.card_fin, smul_eq_mul]
          apply Nat.mul_le_mul_right
          apply Nat.mul_le_mul_left
          simp only [J, Nat.card_Icc]
          omega
    unfold cnt
    calc S.card ≤ T.card := hcard
      _ ≤ (K + 1) * (L + 1) * cmax K := hT
      _ = cmax (K + 1) := rfl

/-- `∑_n cnt(n) = b^K`. -/
lemma sum_cnt (K b : ℕ) : ∑ n ∈ range (K * 2 ^ (b - 1) + 1), cnt K b n = b ^ K := by
  unfold cnt
  rw [← card_eq_sum_card_fiberwise (f := fun a : Fin K → Fin b => ∑ i, 2 ^ (a i : ℕ))
    (fun a _ => mem_range.mpr (Nat.lt_succ_of_le (sum_two_pow_le K b a)))]
  simp

/-- `D_K(b) ≤ c_K b^K`. -/
theorem DK_le (K b : ℕ) : DK K b ≤ cmax K * b ^ K := by
  have h : (DK K b : ℕ) = ∑ n ∈ range (K * 2 ^ (b - 1) + 1), cnt K b n ^ 2 := by
    unfold DK cnt
    rw [Finset.card_eq_sum_ones]
    rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter _) (t := range (K * 2 ^ (b - 1) + 1))
      (g := fun p : (Fin K → Fin b) × (Fin K → Fin b) => ∑ i, 2 ^ (p.1 i : ℕ))
      (fun p _ => mem_range.mpr (Nat.lt_succ_of_le (sum_two_pow_le K b p.1)))]
    refine sum_congr rfl (fun n _ => ?_)
    rw [← Finset.card_eq_sum_ones, filter_filter, sq, ← Finset.card_product]
    congr 1
    ext p
    simp only [mem_filter, mem_univ, true_and, mem_product]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1 ▸ h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1.trans h2.symm, h1⟩
  rw [h, ← sum_cnt K b, mul_sum]
  refine sum_le_sum (fun n _ => ?_)
  rw [sq]
  exact Nat.mul_le_mul_right _ (cnt_le_cmax K b n)

end Erdos10.Delta10
