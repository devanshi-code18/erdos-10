import Mathlib

/-!
# Paper v22, Proposition 10.24 `prop:barriers-correlation` (ii): the bounded-order barrier with
# genuine (integer-valued) laws, `k = 2, 4, 6, 8`, `N = 60`, `μ = (k+1)/2`

Construction (paper and G1 phase 4, milestone 2): draw the number `X` of occurring events from a
law `p` on `{0, …, N}`, then let a uniformly random `X`-subset of the `N` events occur. The law on
subsets of `Fin N` is `eventLaw N p S = p |S| / C(N, |S|)`. General facts (kernel proofs):
* it is a probability law when `p` is one (`sum_eventLaw`), and exchangeable (`eventLaw_perm`);
* every `j`-fold intersection has probability `E[(X)_j] / (N)_j` (`joint_prob`);
* `Pr(no event occurs) = p 0` (`prob_none`).
The four certificate laws are checked by kernel `decide` on natural numbers (denominators cleared).
-/
namespace Erdos10.E2.Barrier

open Finset Nat

/-- The exchangeable law on occurring sets of events: `p |S| / C(N, |S|)`. -/
def eventLaw (N : ℕ) (p : ℕ → ℚ) (S : Finset (Fin N)) : ℚ := p S.card / (N.choose S.card)

theorem eventLaw_perm (N : ℕ) (p : ℕ → ℚ) (σ : Equiv.Perm (Fin N)) (S : Finset (Fin N)) :
    eventLaw N p (S.map σ.toEmbedding) = eventLaw N p S := by
  simp [eventLaw]

theorem eventLaw_nonneg (N : ℕ) (p : ℕ → ℚ) (hp : ∀ x ≤ N, 0 ≤ p x) (S : Finset (Fin N)) :
    0 ≤ eventLaw N p S := by
  unfold eventLaw
  have hS : S.card ≤ N := by simpa using Finset.card_le_univ S
  exact div_nonneg (hp _ hS) (by positivity)

theorem sum_eventLaw (N : ℕ) (p : ℕ → ℚ) :
    ∑ S : Finset (Fin N), eventLaw N p S = ∑ x ∈ range (N + 1), p x := by
  have h := Finset.sum_powerset_apply_card (fun m => p m / (N.choose m : ℚ))
    (x := (Finset.univ : Finset (Fin N)))
  simp only [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  unfold eventLaw
  rw [h]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hc : (N.choose m : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm').ne'
  rw [nsmul_eq_mul]
  field_simp

/-- Sum over the supersets of `I`, grouped by size. -/
theorem sum_superset (N : ℕ) (f : ℕ → ℚ) (I : Finset (Fin N)) :
    ∑ S ∈ univ.filter (fun S => I ⊆ S), f S.card =
      ∑ m ∈ range (N - I.card + 1), ((N - I.card).choose m : ℚ) * f (I.card + m) := by
  have h1 : ∑ S ∈ univ.filter (fun S => I ⊆ S), f S.card =
      ∑ T ∈ (Iᶜ).powerset, f (I.card + T.card) := by
    apply Finset.sum_nbij' (fun S => S \ I) (fun T => I ∪ T)
    · intro S _
      simp only [Finset.mem_powerset]
      intro x hx
      simp only [Finset.mem_sdiff] at hx
      simpa using hx.2
    · intro T _
      simp
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      exact Finset.union_sdiff_of_subset hS
    · intro T hT
      simp only [Finset.mem_powerset] at hT
      rw [Finset.union_sdiff_left]
      exact Finset.sdiff_eq_self_of_disjoint (Finset.disjoint_of_subset_left hT disjoint_compl_left)
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      congr 1
      have := Finset.card_sdiff_add_card_eq_card hS
      omega
  rw [h1, Finset.sum_powerset_apply_card (fun m => f (I.card + m))]
  simp [Finset.card_compl, nsmul_eq_mul]

/-- `C(N−j, m) · (N)_j = C(N, j+m) · (j+m)_j`. -/
theorem choose_desc (N j m : ℕ) :
    (N - j).choose m * N.descFactorial j = N.choose (j + m) * (j + m).descFactorial j := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h := Nat.choose_mul (n := N) (k := j + m) (s := j) (by omega)
  rw [Nat.add_sub_cancel_left] at h
  calc (N - j).choose m * (j ! * N.choose j) = j ! * (N.choose j * (N - j).choose m) := by ring
    _ = j ! * (N.choose (j + m) * (j + m).choose j) := by rw [h]
    _ = N.choose (j + m) * (j ! * (j + m).choose j) := by ring

/-- Every `j`-fold intersection of events has probability `E[(X)_j] / (N)_j`. -/
theorem joint_prob (N : ℕ) (p : ℕ → ℚ) (I : Finset (Fin N)) :
    ∑ S ∈ univ.filter (fun S => I ⊆ S), eventLaw N p S =
      (∑ x ∈ range (N + 1), p x * (x.descFactorial I.card)) / N.descFactorial I.card := by
  set j := I.card with hj
  have hjN : j ≤ N := by
    have := Finset.card_le_univ I
    simpa using this
  have hD : (N.descFactorial j : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hjN).ne'
  have hL := sum_superset N (fun x => p x / (N.choose x : ℚ)) I
  unfold eventLaw
  rw [hL, ← hj]
  rw [← Finset.sum_range_add_sum_Ico _ (show j ≤ N + 1 by omega)]
  have hz : ∑ x ∈ range j, p x * (x.descFactorial j : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Finset.mem_range.mp hx)]
    simp
  rw [hz, zero_add, Finset.sum_Ico_eq_sum_range, Finset.sum_div]
  rw [show N + 1 - j = N - j + 1 by omega]
  apply Finset.sum_congr rfl
  intro m hm
  have hm' : j + m ≤ N := by have := Finset.mem_range.mp hm; omega
  have hc : (N.choose (j + m) : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm').ne'
  have key : ((N - j).choose m : ℚ) * N.descFactorial j =
      N.choose (j + m) * (j + m).descFactorial j := by exact_mod_cast choose_desc N j m
  field_simp
  linear_combination p (j + m) * key

theorem prob_none (N : ℕ) (P : Finset (Fin N) → ℚ) :
    ∑ S ∈ univ.filter (fun S : Finset (Fin N) => ∀ i, i ∉ S), P S = P ∅ := by
  have : univ.filter (fun S : Finset (Fin N) => ∀ i, i ∉ S) = {∅} := by
    ext S
    simp [Finset.eq_empty_iff_forall_notMem]
  rw [this, Finset.sum_singleton]

/-- Integer weights of the four certificate laws (G1 phase 4, milestone 2): the law for budget `k`
gives `X = x` with probability `wt k x / den k`. -/
def wt : ℕ → ℕ → ℕ
  | 2, x => match x with
    | 1 => 817 | 4 => 92 | 5 => 51 | _ => 0
  | 4, x => match x with
    | 1 => 3687685 | 3 => 966308 | 4 => 2990204 | 8 => 69012 | 9 => 28231 | _ => 0
  | 6, x => match x with
    | 1 => 218283157143975 | 3 => 215659165615803 | 4 => 400194780575590
    | 7 => 118695610015125 | 8 => 7428786138774 | 13 => 452038660073 | 14 => 26813850660
    | _ => 0
  | 8, x => match x with
    | 1 => 952421303099728448 | 3 => 2075341067918478225 | 4 => 3160557491221144080
    | 6 => 1318048389374946624 | 7 => 1849092078337471800 | 10 => 175052729441846720
    | 11 => 71303629989168378 | 19 => 17135395355645 | 20 => 29036021860080 | _ => 0
  | _, _ => 0

/-- Common denominators. -/
def den : ℕ → ℕ
  | 2 => 960
  | 4 => 7741440
  | 6 => 960740352000000
  | 8 => 9601862860800000000
  | _ => 1

/-- The certificate law for budget `k`. -/
def law (k x : ℕ) : ℚ := (wt k x : ℚ) / den k

/-- Exact integer checks of a certificate (kernel `decide` on natural numbers):
total weight `den k`, no mass at `0`, and `E[(X)_j] = (N)_j (μ/N)^j` for `j ≤ k` with
`μ = (k+1)/2`, cleared of denominators. -/
def certOK (k N : ℕ) : Bool :=
  decide (0 < N) && decide (0 < den k) &&
  decide (∑ x ∈ range (N + 1), wt k x = den k) &&
  decide (wt k 0 = 0) &&
  (List.range (k + 1)).all (fun j =>
    decide (∑ x ∈ range (N + 1), wt k x * x.descFactorial j * (2 * N) ^ j =
      den k * N.descFactorial j * (k + 1) ^ j))

theorem cert2 : certOK 2 60 = true := by decide
theorem cert4 : certOK 4 60 = true := by decide
theorem cert6 : certOK 6 60 = true := by decide
theorem cert8 : certOK 8 60 = true := by decide

theorem certOK_spec {k N : ℕ} (h : certOK k N = true) :
    ∑ x ∈ range (N + 1), law k x = 1 ∧ law k 0 = 0 ∧ (∀ x, 0 ≤ law k x) ∧
    ∀ j ≤ k, ∑ x ∈ range (N + 1), law k x * (x.descFactorial j : ℚ) =
      N.descFactorial j * (((k + 1 : ℚ) / 2) / N) ^ j := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨hNpos, hpos⟩, hsum⟩, h0⟩, hmom⟩ := h
  have hD : (den k : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold law
    rw [← Finset.sum_div, div_eq_one_iff_eq hD]
    exact_mod_cast hsum
  · simp [law, h0]
  · intro x
    unfold law
    positivity
  · intro j hj
    have hm := hmom j (Nat.lt_succ_of_le hj)
    have hN : (N : ℚ) ≠ 0 := by exact_mod_cast hNpos.ne'
    have hm' : (∑ x ∈ range (N + 1), (wt k x : ℚ) * (x.descFactorial j : ℚ)) * (2 * N) ^ j =
        den k * N.descFactorial j * (k + 1) ^ j := by
      rw [Finset.sum_mul]
      exact_mod_cast hm
    have hl : ∑ x ∈ range (N + 1), law k x * (x.descFactorial j : ℚ) =
        (∑ x ∈ range (N + 1), (wt k x : ℚ) * (x.descFactorial j : ℚ)) / den k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro x _
      unfold law
      ring
    rw [hl, div_pow, div_pow, div_eq_iff hD]
    have h2N : ((2 : ℚ) * N) ^ j ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hN)
    field_simp
    linear_combination hm'

/-- A certificate law gives `N` exchangeable events, each of probability `μ/N`, every `k` of
them independent, and `Pr(no event occurs) = 0`. -/
theorem barrier_of_cert {k N : ℕ} (h : certOK k N = true) (hkN : k ≤ N) :
    let P := eventLaw N (law k)
    (∀ S, 0 ≤ P S) ∧ ∑ S, P S = 1 ∧
    (∀ (σ : Equiv.Perm (Fin N)) S, P (S.map σ.toEmbedding) = P S) ∧
    (∀ I : Finset (Fin N), I.card ≤ k →
      ∑ S ∈ univ.filter (fun S => I ⊆ S), P S = (((k + 1 : ℚ) / 2) / N) ^ I.card) ∧
    ∑ S ∈ univ.filter (fun S : Finset (Fin N) => ∀ i, i ∉ S), P S = 0 := by
  obtain ⟨hsum, h0, hnn, hmom⟩ := certOK_spec h
  refine ⟨eventLaw_nonneg N _ (fun x _ => hnn x), ?_, eventLaw_perm N _, ?_, ?_⟩
  · rw [sum_eventLaw, hsum]
  · intro I hI
    rw [joint_prob, hmom I.card hI]
    have hD : (N.descFactorial I.card : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega)).ne'
    field_simp
  · rw [prob_none]
    simp [eventLaw, h0]

/-- **Proposition 10.24 (ii), integer laws.** For `k = 2, 4, 6, 8`, `N = 60` and `μ = (k+1)/2`
there are `N` exchangeable events, each of probability `μ/N`, every `k` of them independent (all
joint probabilities of at most `k` events equal the product), with `Pr(none occurs) = 0`. -/
theorem bounded_order_barrier (k : ℕ) (hk : k = 2 ∨ k = 4 ∨ k = 6 ∨ k = 8) :
    ∃ P : Finset (Fin 60) → ℚ,
      (∀ S, 0 ≤ P S) ∧ ∑ S, P S = 1 ∧
      (∀ (σ : Equiv.Perm (Fin 60)) S, P (S.map σ.toEmbedding) = P S) ∧
      (∀ I : Finset (Fin 60), I.card ≤ k →
        ∑ S ∈ univ.filter (fun S => I ⊆ S), P S = (((k + 1 : ℚ) / 2) / 60) ^ I.card) ∧
      ∑ S ∈ univ.filter (fun S : Finset (Fin 60) => ∀ i, i ∉ S), P S = 0 := by
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨_, barrier_of_cert cert2 (by norm_num)⟩
  · exact ⟨_, barrier_of_cert cert4 (by norm_num)⟩
  · exact ⟨_, barrier_of_cert cert6 (by norm_num)⟩
  · exact ⟨_, barrier_of_cert cert8 (by norm_num)⟩

/-- The `k = 2` law stated in the paper: `X = 1, 4, 5` with probabilities `817/960, 23/240,
17/320` (and no other value). -/
theorem law_two :
    law 2 1 = 817 / 960 ∧ law 2 4 = 23 / 240 ∧ law 2 5 = 17 / 320 ∧
    ∀ x, x ≠ 1 → x ≠ 4 → x ≠ 5 → law 2 x = 0 := by
  refine ⟨by norm_num [law, wt, den], by norm_num [law, wt, den], by norm_num [law, wt, den], ?_⟩
  intro x h1 h4 h5
  simp only [law, wt]
  simp

end Erdos10.E2.Barrier
