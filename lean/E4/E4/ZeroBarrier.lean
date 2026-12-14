import E4.ZeroInvariance
import E4.Optim
import E4.Entropy

/-!
# Corollaries 10.33 and 10.34: zero information cannot decide the problem

* `sparse_of_weight`: a set of positive integers each of which has at most a fraction `c` of zeros
  among its binary digits has at most `A N^{H₂(c')}` elements up to `N`, for every `c' ∈ (c, 1/2]`.
* `deletion`: delete from the primes every `p ≤ n_j = 2^{2^j} - 1` with `wt(n_j - p) ≤ c 2^j`.
  The deleted set has density exponent `H₂(c')` for every `c' ∈ (c, 1/2]`, and every remaining
  prime `q ≤ n_j` has `wt(n_j - q) > c 2^j`.
* `LEquiv β Q P`: the restricted Euler products of `Q` and `P` agree, for all local data, up to
  factors holomorphic and zero-free on `Re s > β`, bounded above and below with bounded logarithmic
  derivative on each `Re s ≥ σ₀ > β`, uniformly in the degree. `LDetermined β Φ`: `Φ` is invariant.
* `cor_10_33`, `cor_10_34`.
-/

namespace E4

open Real Finset

noncomputable section

lemma floor_lt_iff_lt (x : ℝ) (hx : 0 ≤ x) (j : ℕ) : ⌊x⌋₊ < j ↔ x < j := Nat.floor_lt hx

/-- the count of `b`-bit strings with weight `> (1 - c') b` -/
lemma card_heavy_le (b : ℕ) (c' : ℝ) (hc'0 : 0 < c') (hc'2 : c' ≤ 1 / 2) :
    (((range (2 ^ b)).filter (fun r => (1 - c') * b < wt r)).card : ℝ) ≤
      Real.exp (b * binEntropy c') := by
  have hα0 : 0 ≤ (1 - c') * b := by
    have : (0 : ℝ) ≤ b := b.cast_nonneg
    nlinarith
  have e1 : (range (2 ^ b)).filter (fun r => (1 - c') * b < wt r) =
      (range (2 ^ b)).filter (fun r => ⌊(1 - c') * b⌋₊ < wt r) := by
    apply Finset.filter_congr; intro r _; rw [floor_lt_iff_lt _ hα0]
  rw [e1, card_wt_gt]
  have e2 : (range (b + 1)).filter (fun j => ⌊(1 - c') * b⌋₊ < j) =
      (range (b + 1)).filter (fun j : ℕ => (1 - c') * b < j) := by
    apply Finset.filter_congr; intro j _; rw [floor_lt_iff_lt _ hα0]
  rw [e2]
  push_cast
  have := sum_choose_gt_le b (1 - c') (by linarith) (by linarith)
  rwa [binEntropy_one_sub] at this

open Classical in
/-- **counting low-zero integers**: if every `m ∈ D` has `wt m ≥ (1 - c)·(bit length of m)`, then
`#(D ∩ [0, N]) ≪ N^{H₂(c')}` for every `c' ∈ (c, 1/2]`. -/
theorem sparse_of_weight (D : Set ℕ) (c c' : ℝ) (hc : 0 ≤ c) (hcc : c < c') (hc'2 : c' ≤ 1 / 2)
    (hD : ∀ m ∈ D, 1 ≤ m ∧ (1 - c) * ((Nat.log 2 m : ℝ) + 1) ≤ wt m) :
    ∃ A : ℝ, SparseCount D A (H2 c') := by
  have hc'0 : 0 < c' := by linarith
  set h := binEntropy c' with hh
  have hpos : 0 < h := Real.binEntropy_pos hc'0 (by linarith)
  set r := Real.exp h with hr
  have hr1 : 1 < r := by rw [hr]; exact Real.one_lt_exp_iff.2 hpos
  refine ⟨r * r / (r - 1), fun N hN => ?_⟩
  set B := Nat.log 2 N + 1
  set S : ℕ → Finset ℕ := fun b => (range (2 ^ b)).filter (fun m => (1 - c') * b < wt m)
  have hsub : (range (N + 1)).filter (· ∈ D) ⊆ (range (B + 1)).biUnion S := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_range] at hm
    obtain ⟨hm1, hmw⟩ := hD m hm.2
    simp only [Finset.mem_biUnion, Finset.mem_range]
    refine ⟨Nat.log 2 m + 1, ?_, ?_⟩
    · have := Nat.log_mono_right (b := 2) (show m ≤ N by omega); omega
    · simp only [S, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_pow_succ_log_self (by norm_num) m, ?_⟩
      push_cast
      have : (0 : ℝ) < (Nat.log 2 m : ℝ) + 1 := by positivity
      nlinarith
  have hcard : (((range (N + 1)).filter (· ∈ D)).card : ℝ) ≤ ∑ b ∈ range (B + 1), r ^ b := by
    calc (((range (N + 1)).filter (· ∈ D)).card : ℝ) ≤ (((range (B + 1)).biUnion S).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
      _ ≤ ∑ b ∈ range (B + 1), ((S b).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ b ∈ range (B + 1), r ^ b := by
          apply Finset.sum_le_sum; intro b _
          refine (card_heavy_le b c' hc'0 hc'2).trans (le_of_eq ?_)
          rw [hr, ← Real.exp_nat_mul]
  have hgeom : ∑ b ∈ range (B + 1), r ^ b ≤ r ^ (B + 1) / (r - 1) := by
    rw [geom_sum_eq hr1.ne', div_le_div_iff_of_pos_right (by linarith)]
    linarith
  -- `r^B ≤ r N^{H₂(c')}`
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hlog : (Nat.log 2 N : ℝ) ≤ Real.logb 2 N := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    rw [Real.le_logb_iff_rpow_le (by norm_num) hN0]; exact_mod_cast h1
  have hrB : r ^ (Nat.log 2 N) ≤ (N : ℝ) ^ (H2 c') := by
    rw [hr, ← Real.exp_nat_mul, H2, ← hh]
    rw [Real.rpow_def_of_pos hN0]
    apply Real.exp_le_exp.2
    have : Real.logb 2 N = Real.log N / Real.log 2 := rfl
    rw [this] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc (Nat.log 2 N : ℝ) * h ≤ Real.log N / Real.log 2 * h := by gcongr
      _ = Real.log N * (h / Real.log 2) := by ring
  calc (((range (N + 1)).filter (· ∈ D)).card : ℝ) ≤ r ^ (B + 1) / (r - 1) := hcard.trans hgeom
    _ = r * r / (r - 1) * r ^ (Nat.log 2 N) := by
        simp only [B]; rw [pow_succ, pow_succ]; field_simp
    _ ≤ r * r / (r - 1) * (N : ℝ) ^ (H2 c') := by
        have : 0 < r - 1 := by linarith
        have : 0 < r := by linarith
        exact mul_le_mul_of_nonneg_left hrB (by positivity)

/-- the deleted set: primes `p ≤ n_j = 2^{2^j} - 1` with `wt(n_j - p) ≤ c 2^j`, for some `j` -/
def delSet (c : ℝ) : Set ℕ :=
  {p | p.Prime ∧ ∃ j : ℕ, p ≤ 2 ^ (2 ^ j) - 1 ∧ (wt (2 ^ (2 ^ j) - 1 - p) : ℝ) ≤ c * 2 ^ j}

lemma delSet_weight (c : ℝ) (hc1 : c ≤ 1) :
    ∀ m ∈ delSet c, 1 ≤ m ∧ (1 - c) * ((Nat.log 2 m : ℝ) + 1) ≤ wt m := by
  rintro m ⟨hm, j, hmj, hw⟩
  have hm1 : 1 < m := hm.one_lt
  refine ⟨hm1.le, ?_⟩
  set L := 2 ^ j
  have hpos : 0 < 2 ^ L := pow_pos (by norm_num) _
  have hmL : m < 2 ^ L := by omega
  have hc := wt_compl L m hmL
  have hlog : Nat.log 2 m + 1 ≤ L := by
    have := Nat.log_lt_of_lt_pow (b := 2) (by omega : m ≠ 0) hmL; omega
  have h1 : ((Nat.log 2 m : ℝ) + 1) ≤ L := by exact_mod_cast hlog
  have h2 : (wt m : ℝ) = L - wt (2 ^ L - 1 - m) := by
    have : (wt (2 ^ L - 1 - m) : ℝ) + wt m = L := by exact_mod_cast hc
    linarith
  have hL : (L : ℝ) = 2 ^ j := by simp [L]
  rw [h2]
  rw [hL] at h1 ⊢
  nlinarith

lemma delSet_fail (c : ℝ) (j q : ℕ) (hq : q.Prime) (hqD : q ∉ delSet c) (hqn : q ≤ 2 ^ (2 ^ j) - 1) :
    c * 2 ^ j < wt (2 ^ (2 ^ j) - 1 - q) := by
  by_contra h
  push Not at h
  exact hqD ⟨hq, j, hqn, h⟩

/-- `Q` and `P` have `β`-equivalent `L`-data: for every degree `d` and every `σ₀ > β` there are
`0 < c₀ ≤ C₀` such that for all local data `τ` of degree `≤ d`, `L_Q(τ) = L_P(τ) · E` on `Re s > 1`
with `E` holomorphic and zero-free on `Re s > β`, `c₀ ≤ |E| ≤ C₀` and `|E'/E| ≤ C₀` on
`Re s ≥ σ₀`. -/
def LEquiv (β : ℝ) (Q P : Set ℕ) : Prop :=
  ∀ d : ℕ, ∀ σ0 : ℝ, β < σ0 → ∃ c0 C0 : ℝ, 0 < c0 ∧ c0 ≤ C0 ∧ ∀ τ : LocalData d, ∃ E : ℂ → ℂ,
    DifferentiableOn ℂ E {s : ℂ | β < s.re} ∧ (∀ s : ℂ, E s ≠ 0) ∧
    (∀ s : ℂ, 1 < s.re → τ.LQ Q s = τ.LQ P s * E s) ∧
    ∀ s : ℂ, σ0 ≤ s.re → c0 ≤ ‖E s‖ ∧ ‖E s‖ ≤ C0 ∧ ‖logDeriv E s‖ ≤ C0

/-- `Φ` is `β`-`L`-determined: it transfers along `β`-equivalence of `L`-data. (The paper's notion,
"`Φ(Q)` depends only on the `L`-data up to such factors", implies this.) -/
def LDetermined (β : ℝ) (Φ : Set ℕ → Prop) : Prop :=
  ∀ Q P : Set ℕ, LEquiv β Q P → Φ P → Φ Q

/-- deleting a sparse set gives `β`-equivalent `L`-data (Theorem 10.32) -/
lemma lequiv_of_sparse (D : Set ℕ) (hDP : D ⊆ {p | p.Prime}) (A β' : ℝ) (hA : SparseCount D A β')
    (hβ' : 0 ≤ β') (β : ℝ) (hββ' : β' ≤ β) : LEquiv β ({p | p.Prime} \ D) {p | p.Prime} := by
  intro d σ0 hσ0
  obtain ⟨h1, h2, h3, -⟩ := LocalData.zero_invariance (d := d) D hDP A β' hA hβ'
  obtain ⟨c0, C0, hc0, hcC, hb⟩ := h3 σ0 (by linarith)
  refine ⟨c0, C0, hc0, hcC, fun τ => ⟨τ.ED D, ?_, (h2 τ).2, h1 τ, hb τ⟩⟩
  exact (h2 τ).1.mono (fun s hs => by simp only [Set.mem_ofPred_eq] at hs ⊢; linarith)

lemma exists_H2_lt (c β : ℝ) (hc2 : c < 1 / 2) (hH : H2 c < β) :
    ∃ c' : ℝ, c < c' ∧ c' < 1 / 2 ∧ H2 c' < β := by
  have hcont : Continuous H2 := Real.binEntropy_continuous.div_const _
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    ((hcont.continuousAt (x := c)).eventually (gt_mem_nhds hH))
  refine ⟨min (c + ε / 2) ((c + 1 / 2) / 2), lt_min (by linarith) (by linarith),
    lt_of_le_of_lt (min_le_right _ _) (by linarith), hball ?_⟩
  rw [Real.dist_eq, abs_lt]
  constructor
  · have := lt_min (show c < c + ε / 2 by linarith) (show c < (c + 1 / 2) / 2 by linarith)
    linarith
  · have := min_le_left (c + ε / 2) ((c + 1 / 2) / 2); linarith

/-- the common construction behind Corollaries 10.33 and 10.34 -/
theorem deletion_construction (β : ℝ) (Φ : Set ℕ → Prop) (hΦ : LDetermined β Φ)
    (hP : Φ {p | p.Prime}) (c : ℝ) (hc0 : 0 ≤ c) (hc : c < 1 / 2) (hH : H2 c < β) :
    ∃ Q : Set ℕ, Q ⊆ {p | p.Prime} ∧ Φ Q ∧
      ∀ j q : ℕ, q ∈ Q → q ≤ 2 ^ (2 ^ j) - 1 → c * 2 ^ j < wt (2 ^ (2 ^ j) - 1 - q) := by
  obtain ⟨c', hcc, hc'2, hH'⟩ := exists_H2_lt c β hc hH
  obtain ⟨A, hA⟩ := sparse_of_weight (delSet c) c c' hc0 hcc hc'2.le (delSet_weight c (by linarith))
  have hDP : delSet c ⊆ {p | p.Prime} := fun p hp => hp.1
  have hH0 : 0 ≤ H2 c' := div_nonneg (Real.binEntropy_nonneg (by linarith) (by linarith))
    (Real.log_pos (by norm_num)).le
  refine ⟨{p | p.Prime} \ delSet c, fun p hp => hp.1, ?_, ?_⟩
  · exact hΦ _ _ (lequiv_of_sparse (delSet c) hDP A (H2 c') hA hH0 β hH'.le) hP
  · rintro j q ⟨hq, hqD⟩ hqn
    exact delSet_fail c j q hq hqD hqn

lemma le_two_pow_two_pow (j : ℕ) : j ≤ 2 ^ (2 ^ j) - 1 := by
  have h1 := Nat.lt_two_pow_self (n := j)
  have h2 := Nat.lt_two_pow_self (n := 2 ^ j)
  omega

/-- **Corollary 10.33 (`cor:barriers-zeros-yes`)**: if `Φ` is `β`-`L`-determined for some
`β > 0` and holds for the primes, then some set `Q` of primes satisfies `Φ`, yet for every
budget `K` infinitely many `n` have no `q ∈ Q`, `q ≤ n`, with `wt(n - q) ≤ K`. -/
theorem cor_10_33 (β : ℝ) (hβ : 0 < β) (Φ : Set ℕ → Prop) (hΦ : LDetermined β Φ)
    (hP : Φ {p | p.Prime}) :
    ∃ Q : Set ℕ, Q ⊆ {p | p.Prime} ∧ Φ Q ∧
      ∀ K n0 : ℕ, ∃ n ≥ n0, ¬∃ q ∈ Q, q ≤ n ∧ wt (n - q) ≤ K := by
  -- a small `c > 0` with `H₂(c) < β`
  obtain ⟨c, hc0, hc2, hcH⟩ := exists_H2_lt 0 β (by norm_num) (by simp [H2]; exact hβ)
  obtain ⟨Q, hQP, hΦQ, hfail⟩ := deletion_construction β Φ hΦ hP c hc0.le hc2 hcH
  refine ⟨Q, hQP, hΦQ, fun K n0 => ?_⟩
  obtain ⟨j0, hj0⟩ := pow_unbounded_of_one_lt ((K : ℝ) / c) (by norm_num : (1 : ℝ) < 2)
  set j := max j0 n0
  refine ⟨2 ^ (2 ^ j) - 1, (le_max_right j0 n0).trans (le_two_pow_two_pow j), ?_⟩
  rintro ⟨q, hq, hqn, hw⟩
  have h1 := hfail j q hq hqn
  have h2 : (K : ℝ) / c < 2 ^ j :=
    lt_of_lt_of_le hj0 (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  rw [div_lt_iff₀ hc0] at h2
  have : (wt (2 ^ (2 ^ j) - 1 - q) : ℝ) ≤ K := by exact_mod_cast hw
  linarith

/-- **Corollary 10.34 (`cor:barriers-zeros-c`)**: if `Φ` is `β`-`L`-determined, `0 < β ≤ 1/2`,
`Φ` holds for the primes, `0 < c < 1/2` and `H₂(c) < β`, then `Φ` does not imply
"`f_Q(n) ≤ c log₂ n` for all large `n`": some `Q` with `Φ(Q)` has, for every `n₀`, an `n ≥ n₀`
with `wt(n - q) > c log₂ n` for every `q ∈ Q`, `q ≤ n`. -/
theorem cor_10_34 (β : ℝ) (Φ : Set ℕ → Prop) (hΦ : LDetermined β Φ) (hP : Φ {p | p.Prime})
    (c : ℝ) (hc0 : 0 < c) (hc : c < 1 / 2) (hH : H2 c < β) :
    ∃ Q : Set ℕ, Q ⊆ {p | p.Prime} ∧ Φ Q ∧
      ∀ n0 : ℕ, ∃ n ≥ n0, ∀ q ∈ Q, q ≤ n → c * Real.logb 2 n < wt (n - q) := by
  obtain ⟨Q, hQP, hΦQ, hfail⟩ := deletion_construction β Φ hΦ hP c hc0.le hc hH
  refine ⟨Q, hQP, hΦQ, fun n0 => ⟨2 ^ (2 ^ n0) - 1, le_two_pow_two_pow n0, fun q hq hqn => ?_⟩⟩
  have h1 := hfail n0 q hq hqn
  have hpos : 0 < 2 ^ (2 ^ n0) := pow_pos (by norm_num) _
  have hlog : Real.logb 2 ((2 ^ (2 ^ n0) - 1 : ℕ) : ℝ) ≤ 2 ^ n0 := by
    rcases Nat.eq_zero_or_pos (2 ^ (2 ^ n0) - 1) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero]; positivity
    · have hlt : ((2 ^ (2 ^ n0) - 1 : ℕ) : ℝ) < 2 ^ ((2 ^ n0 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast (by omega : 2 ^ (2 ^ n0) - 1 < 2 ^ (2 ^ n0))
      have := (Real.logb_lt_iff_lt_rpow (by norm_num) (by exact_mod_cast h0)).2 hlt
      push_cast at this; linarith
  calc c * Real.logb 2 ((2 ^ (2 ^ n0) - 1 : ℕ) : ℝ) ≤ c * 2 ^ n0 := by gcongr
    _ < _ := h1

/-- `H₂(1/10) < 1/2` -/
lemma H2_tenth_lt : H2 (1 / 10) < 1 / 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [H2, div_lt_iff₀ hl2]
  have e : binEntropy (1 / 10) = 1 / 10 * Real.log 10 + 9 / 10 * Real.log (10 / 9) := by
    rw [Real.binEntropy]; norm_num
  rw [e]
  have h1 : Real.log (10 / 9) ≤ 1 / 9 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 / 9 by norm_num); linarith
  have h2 : 1 < Real.log (32 / 10) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9; linarith
  have h3 : Real.log (32 / 10) = 5 * Real.log 2 - Real.log 10 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    push_cast; ring
  nlinarith

/-- **Corollary 10.34, the GRH instance**: no `1/2`-`L`-determined property true for the primes
(GRH for Dirichlet `L`-functions, every zero-density estimate in `Re s > 1/2`, ...) implies
`f_Q(n) ≤ (1/10) log₂ n` for all large `n`. -/
theorem cor_10_34_tenth (Φ : Set ℕ → Prop) (hΦ : LDetermined (1 / 2) Φ) (hP : Φ {p | p.Prime}) :
    ∃ Q : Set ℕ, Q ⊆ {p | p.Prime} ∧ Φ Q ∧
      ∀ n0 : ℕ, ∃ n ≥ n0, ∀ q ∈ Q, q ≤ n → (1 / 10) * Real.logb 2 n < wt (n - q) :=
  cor_10_34 (1 / 2) Φ hΦ hP (1 / 10) (by norm_num) (by norm_num) H2_tenth_lt

end

end E4
