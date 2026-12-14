import E6.Delta10.TailFar
import E6.Delta10.Head

/-!
# The certificate for general `K`

Generic forms of the tail and head lemmas: for a budget `K ≥ 3`, a head bound up to `2^m`, `J`
dyadic blocks with explicit data (block lengths and primorial indices, using the first 60 odd primes),
and the far tail from `2^{m+J}` by telescoping,
`Δ_K ≤ head + near + c_K' / (2(K-2)(2S-6)^{K-2})`, `S = m + J`.
-/

open Real Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-! ## The first 60 odd primes -/

def opL2 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79,
  83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191,
  193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283]

def opQ2 (j : ℕ) : ℕ := opL2.getD j 0

set_option maxRecDepth 100000 in
lemma opL2_check : ∀ j < 60, IsOddPrime (opQ2 j) ∧ Nat.count IsOddPrime (opQ2 j) = j := by
  decide +kernel

lemma op_eq_opQ2 {j : ℕ} (hj : j < 60) : op j = opQ2 j := by
  obtain ⟨h1, h2⟩ := opL2_check j hj
  conv_lhs => rw [← h2]
  exact Nat.nth_count h1

def RkQ2 (k : ℕ) : ℚ := ∏ j ∈ range k, ((opQ2 j : ℚ) / ((opQ2 j : ℚ) - 1)) ^ 2

lemma Rk_eq2 {k : ℕ} (hk : k ≤ 60) : Rk k = (RkQ2 k : ℝ) := by
  unfold Rk RkQ2
  push_cast
  refine prod_congr rfl (fun j hj => ?_)
  rw [op_eq_opQ2 (by have := mem_range.mp hj; omega)]

lemma prod_op_eq2 {k : ℕ} (hk : k ≤ 60) : ∏ j ∈ range k, op j = ∏ j ∈ range k, opQ2 j :=
  prod_congr rfl (fun j hj => op_eq_opQ2 (by have := mem_range.mp hj; omega))

/-- The rational block bound (with `π < 3.1416`), given the value `D` of `D_K(b)`. -/
def binQv2 (K s b k D : ℕ) : ℚ :=
  RkQ2 k / (4 : ℚ) ^ s * ((4 * (4 : ℚ) ^ s + 31416 / 10000 * ((K * 2 ^ (b - 1) : ℕ) : ℚ)) *
    ((D : ℚ) / (b : ℚ) ^ (2 * K)))

theorem bin_le_binQv2 (K b s k : ℕ) (hb : 1 ≤ b) (hk60 : k + 1 ≤ 60)
    (hk : 2 ^ (s + 1) < ∏ j ∈ range (k + 1), opQ2 j) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e ≤ (binQv2 K s b k (DKv K b) : ℝ) := by
  have hk' : 2 ^ (s + 1) < ∏ j ∈ range (k + 1), op j := by rwa [prod_op_eq2 hk60]
  refine (bin_deltaTerm K b s k (by omega) hk').trans ?_
  unfold binQv2
  rw [Rk_eq2 (by omega), DK_eq_DKv K b hb]
  push_cast
  have e4 : ((2 : ℝ) ^ s) ^ 2 = (4 : ℝ) ^ s := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [e4]
  have hR : (0 : ℝ) ≤ (RkQ2 k : ℝ) / (4 : ℝ) ^ s := by
    have := Rk_nonneg k; rw [Rk_eq2 (by omega)] at this; positivity
  have hD : (0 : ℝ) ≤ (DKv K b : ℝ) / (b : ℝ) ^ (2 * K) := by positivity
  apply mul_le_mul_of_nonneg_left _ hR
  apply mul_le_mul_of_nonneg_right _ hD
  have hpi : π ≤ 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have hN : (0 : ℝ) ≤ (K : ℝ) * 2 ^ (b - 1) := by positivity
  nlinarith

/-! ## The near tail -/

/-- Checks on the block data: `1 ≤ b_j ≤ B`, `k_j + 1 ≤ 60`, `2^{m+j+1} < ∏_{i ≤ k_j} p_i`. -/
def nearDataOKg (m J B : ℕ) (bs ks : List ℕ) : Bool :=
  (List.range J).all (fun j =>
    decide (1 ≤ bs.getD j 0) && decide (bs.getD j 0 ≤ B) && decide (ks.getD j 0 + 1 ≤ 60) &&
    decide (2 ^ (m + j + 1) < ∏ i ∈ range (ks.getD j 0 + 1), opQ2 i))

/-- The near-tail total (all `D_K(b)`, `b ≤ B`, from one pass of the carry table). -/
def nearQg (K m J B : ℕ) (bs ks : List ℕ) : ℚ :=
  let L := DKlist K B
  ∑ j ∈ range J, binQv2 K (m + j) (bs.getD j 0) (ks.getD j 0) (L.getD (bs.getD j 0 - 1) 0)

theorem near_tail_gen (K m J B : ℕ) (bs ks : List ℕ) (q : ℚ)
    (hdata : nearDataOKg m J B bs ks = true) (hq : nearQg K m J B bs ks ≤ q) :
    ∑ j ∈ range J, ∑ e ∈ Ioc (2 ^ (m + j)) (2 ^ (m + j + 1)), deltaTerm K e ≤ (q : ℝ) := by
  unfold nearDataOKg at hdata
  rw [List.all_eq_true] at hdata
  have hj : ∀ j < J, (1 ≤ bs.getD j 0 ∧ bs.getD j 0 ≤ B) ∧ ks.getD j 0 + 1 ≤ 60 ∧
      2 ^ (m + j + 1) < ∏ i ∈ range (ks.getD j 0 + 1), opQ2 i := by
    intro j hj
    have h := hdata j (List.mem_range.mpr hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, h.1.2, h.2⟩
  calc ∑ j ∈ range J, ∑ e ∈ Ioc (2 ^ (m + j)) (2 ^ (m + j + 1)), deltaTerm K e
      ≤ ∑ j ∈ range J, (binQv2 K (m + j) (bs.getD j 0) (ks.getD j 0) (DKv K (bs.getD j 0)) : ℝ) :=
        sum_le_sum (fun j hjm => by
          obtain ⟨⟨h1, _⟩, h2, h3⟩ := hj j (mem_range.mp hjm)
          exact bin_le_binQv2 K _ _ _ h1 h2 h3)
    _ = (nearQg K m J B bs ks : ℝ) := by
        unfold nearQg
        push_cast
        refine sum_congr rfl (fun j hjm => ?_)
        obtain ⟨⟨h1, h1'⟩, _, _⟩ := hj j (mem_range.mp hjm)
        rw [DKlist_get K B _ h1 h1']
    _ ≤ (q : ℝ) := by exact_mod_cast hq

/-! ## The far tail for general `K` -/

/-- `c_K' = (11/10)(4 + 3.1416 K/32) c_K`. -/
def farCg (K : ℕ) : ℚ := 11 / 10 * (4 + 31416 / 10000 * K / 32) * cmax K

theorem far_block_gen (K s : ℕ) (hK : 1 ≤ K) (hs : 37 ≤ s) :
    ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e ≤ (farCg K : ℝ) / ((2 * s - 4 : ℕ) : ℝ) ^ (K - 1) := by
  set b := 2 * s - 4 with hbdef
  have hb : 0 < b := by omega
  have hk : 2 ^ (s + 1) < ∏ j ∈ range (s + 1 + 1), op j := by
    calc 2 ^ (s + 1) < 3 ^ (s + 1 + 1) := by
          calc 2 ^ (s + 1) < 3 ^ (s + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
            _ ≤ 3 ^ (s + 1 + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ _ := prod_op_ge _
  refine (bin_deltaTerm K b s (s + 1) hb hk).trans ?_
  have hR := Rk_le (s + 1)
  have hD : (DK K b : ℝ) ≤ cmax K * (b : ℝ) ^ K := by exact_mod_cast DK_le K b
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hN : ((K * 2 ^ (b - 1) : ℕ) : ℝ) = (2 : ℝ) ^ (2 * s) / 32 * K := by
    have : b - 1 + 5 = 2 * s := by omega
    have h2 : (2 : ℝ) ^ (2 * s) = 2 ^ (b - 1) * 32 := by
      rw [← this, pow_add]; norm_num
    push_cast; rw [h2]; ring
  have h4 : ((2 : ℝ) ^ s) ^ 2 = (2 : ℝ) ^ (2 * s) := by rw [← pow_mul, mul_comm]
  rw [hN, h4]
  have hpi : π ≤ 31416 / 10000 := by have := Real.pi_lt_d4; norm_num at this ⊢; linarith
  have h2s : (0 : ℝ) < (2 : ℝ) ^ (2 * s) := by positivity
  have hmid : (4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * K)) / (2 : ℝ) ^ (2 * s)
      = 4 + π * K / 32 := by field_simp
  have hDb : (DK K b : ℝ) / (b : ℝ) ^ (2 * K) ≤ cmax K / (b : ℝ) ^ K := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc (DK K b : ℝ) * (b : ℝ) ^ K ≤ cmax K * (b : ℝ) ^ K * (b : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hD (by positivity)
      _ = cmax K * (b : ℝ) ^ (2 * K) := by ring
  have hRs : Rk (s + 1) ≤ 2 * s + 3 := by push_cast at hR; linarith
  have hR0 := Rk_nonneg (s + 1)
  have hc0 : (0 : ℝ) ≤ cmax K := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have hstep : Rk (s + 1) / (2 : ℝ) ^ (2 * s) *
        ((4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * K)) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K)))
      ≤ (2 * s + 3) * (4 + 31416 / 10000 * K / 32) * (cmax K / (b : ℝ) ^ K) := by
    calc Rk (s + 1) / (2 : ℝ) ^ (2 * s) *
          ((4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * K)) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K)))
        = Rk (s + 1) * ((4 * (2 : ℝ) ^ (2 * s) + π * ((2 : ℝ) ^ (2 * s) / 32 * K)) / (2 : ℝ) ^ (2 * s)) *
            ((DK K b : ℝ) / (b : ℝ) ^ (2 * K)) := by ring
      _ = Rk (s + 1) * (4 + π * K / 32) * ((DK K b : ℝ) / (b : ℝ) ^ (2 * K)) := by rw [hmid]
      _ ≤ (2 * s + 3) * (4 + 31416 / 10000 * K / 32) * (cmax K / (b : ℝ) ^ K) := by
          apply mul_le_mul (mul_le_mul hRs (by nlinarith) (by positivity) (by positivity)) hDb
            (by positivity) (by positivity)
  refine hstep.trans ?_
  -- `(2s + 3) ≤ (11/10) b` and `b^K = b · b^{K-1}`
  have hbx : (b : ℝ) = 2 * s - 4 := by rw [hbdef, Nat.cast_sub (by omega)]; push_cast; ring
  have hs' : (37 : ℝ) ≤ s := by exact_mod_cast hs
  have h1 : (2 * (s : ℝ) + 3) ≤ 11 / 10 * b := by rw [hbx]; linarith
  have hbK : (b : ℝ) ^ K = b * (b : ℝ) ^ (K - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold farCg
  push_cast
  rw [hbK]
  have hb1 : (0 : ℝ) < (b : ℝ) ^ (K - 1) := by positivity
  have hk : (0 : ℝ) ≤ (4 + 31416 / 10000 * K / 32) * (cmax K : ℝ) := by positivity
  rw [show (2 * (s : ℝ) + 3) * (4 + 31416 / 10000 * K / 32) * ((cmax K : ℝ) / (b * (b : ℝ) ^ (K - 1)))
      = ((2 * (s : ℝ) + 3) / b) * ((4 + 31416 / 10000 * K / 32) * (cmax K : ℝ)) / (b : ℝ) ^ (K - 1) by
        field_simp]
  rw [show (11 / 10 * (4 + 31416 / 10000 * (K : ℝ) / 32) * (cmax K : ℝ)) / (b : ℝ) ^ (K - 1)
      = (11 / 10) * ((4 + 31416 / 10000 * K / 32) * (cmax K : ℝ)) / (b : ℝ) ^ (K - 1) by ring]
  apply div_le_div_of_nonneg_right _ hb1.le
  apply mul_le_mul_of_nonneg_right _ hk
  rw [div_le_iff₀ hbR]; linarith

/-- `2n/x^{n+1} ≤ 1/(x-2)^n - 1/x^n` for `x ≥ 3`, `n ≥ 1` (Bernoulli). -/
lemma telescope_gen (x : ℝ) (hx : 3 ≤ x) (n : ℕ) :
    2 * n / x ^ (n + 1) ≤ 1 / (x - 2) ^ n - 1 / x ^ n := by
  have hx2 : 0 < x - 2 := by linarith
  have hx0 : 0 < x := by linarith
  -- `(x/(x-2))^n ≥ 1 + 2n/(x-2)`
  have hB : 1 + n * (2 / (x - 2)) ≤ (1 + 2 / (x - 2)) ^ n :=
    one_add_mul_le_pow (by have : 0 ≤ 2 / (x - 2) := by positivity
                           linarith) n
  have e1 : 1 + 2 / (x - 2) = x / (x - 2) := by field_simp; ring
  rw [e1, div_pow] at hB
  have hxn : 0 < x ^ n := by positivity
  have hx2n : 0 < (x - 2) ^ n := by positivity
  -- `1/(x-2)^n - 1/x^n = ((x/(x-2))^n - 1)/x^n`
  have e2 : 1 / (x - 2) ^ n - 1 / x ^ n = (x ^ n / (x - 2) ^ n - 1) / x ^ n := by
    field_simp
  rw [e2, le_div_iff₀ hxn]
  have h3 : 2 * (n : ℝ) / x ^ (n + 1) * x ^ n = 2 * n / x := by
    rw [pow_succ]; field_simp
  rw [h3]
  have h4 : 2 * (n : ℝ) / x ≤ n * (2 / (x - 2)) := by
    rw [mul_div_assoc', div_le_div_iff₀ hx0 hx2]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  linarith

theorem far_tail_gen (K S : ℕ) (hK : 3 ≤ K) (hS : 37 ≤ S) (n : ℕ) :
    ∑ i ∈ range n, ∑ e ∈ Ioc (2 ^ (S + i)) (2 ^ (S + i + 1)), deltaTerm K e
      ≤ (farCg K : ℝ) / (2 * (K - 2 : ℕ) * ((2 * S - 6 : ℕ) : ℝ) ^ (K - 2)) := by
  have hC : (0 : ℝ) ≤ farCg K := by unfold farCg; positivity
  set c : ℝ := (farCg K : ℝ) / (2 * (K - 2 : ℕ)) with hc
  set g : ℕ → ℝ := fun i => c / ((2 * (S + i) - 6 : ℕ) : ℝ) ^ (K - 2) with hg
  have hK2 : (0 : ℝ) < ((K - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < K - 2 by omega)
  have hstep : ∀ i, ∑ e ∈ Ioc (2 ^ (S + i)) (2 ^ (S + i + 1)), deltaTerm K e ≤ g i - g (i + 1) := by
    intro i
    refine (far_block_gen K (S + i) (by omega) (by omega)).trans ?_
    set x : ℝ := ((2 * (S + i) - 4 : ℕ) : ℝ) with hxdef
    have hx : x = 2 * (S + i) - 4 := by rw [hxdef, Nat.cast_sub (by omega)]; push_cast; ring
    have hS' : (37 : ℝ) ≤ S := by exact_mod_cast hS
    have hx3 : 3 ≤ x := by rw [hx]; have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
    have ht := telescope_gen x hx3 (K - 2)
    have ex1 : ((2 * (S + i) - 6 : ℕ) : ℝ) = x - 2 := by
      rw [hx, Nat.cast_sub (by omega)]; push_cast; ring
    have ex2 : ((2 * (S + (i + 1)) - 6 : ℕ) : ℝ) = x := by
      rw [hx, Nat.cast_sub (by omega)]; push_cast; ring
    simp only [hg]
    rw [ex1, ex2]
    have hKe : K - 1 = (K - 2) + 1 := by omega
    rw [hKe]
    have hcast : (((K - 2 : ℕ) : ℝ)) = ((K - 2 : ℕ) : ℝ) := rfl
    calc (farCg K : ℝ) / x ^ (K - 2 + 1)
        = c * (2 * ((K - 2 : ℕ) : ℝ) / x ^ (K - 2 + 1)) := by
          rw [hc]; field_simp
      _ ≤ c * (1 / (x - 2) ^ (K - 2) - 1 / x ^ (K - 2)) :=
          mul_le_mul_of_nonneg_left ht (by rw [hc]; positivity)
      _ = c / (x - 2) ^ (K - 2) - c / x ^ (K - 2) := by ring
  calc ∑ i ∈ range n, ∑ e ∈ Ioc (2 ^ (S + i)) (2 ^ (S + i + 1)), deltaTerm K e
      ≤ ∑ i ∈ range n, (g i - g (i + 1)) := sum_le_sum (fun i _ => hstep i)
    _ = g 0 - g n := sum_range_sub' g n
    _ ≤ g 0 := by
        have : 0 ≤ g n := by simp only [hg]; rw [hc]; positivity
        linarith
    _ = _ := by simp only [hg]; rw [hc, add_zero]; field_simp

/-! ## Assembly -/

lemma sum_Ioc_pow_split' (f : ℕ → ℝ) (a : ℕ) : ∀ N,
    ∑ e ∈ Ioc (2 ^ a) (2 ^ (a + N)), f e = ∑ i ∈ range N, ∑ e ∈ Ioc (2 ^ (a + i)) (2 ^ (a + i + 1)), f e :=
  sum_Ioc_pow_split f a

/-- **`Δ_K` from a head bound, a near-tail bound and the far tail.** -/
theorem DeltaK_le_gen (K m J : ℕ) (hK : 3 ≤ K) (hS : 37 ≤ m + J) {H qn : ℝ}
    (hH : ∑ e ∈ range (2 ^ m + 1), deltaTerm K e ≤ H)
    (hn : ∑ j ∈ range J, ∑ e ∈ Ioc (2 ^ (m + j)) (2 ^ (m + j + 1)), deltaTerm K e ≤ qn) :
    DeltaK K ≤ H + qn + (farCg K : ℝ) / (2 * (K - 2 : ℕ) * ((2 * (m + J) - 6 : ℕ) : ℝ) ^ (K - 2)) := by
  set qf := (farCg K : ℝ) / (2 * (K - 2 : ℕ) * ((2 * (m + J) - 6 : ℕ) : ℝ) ^ (K - 2))
  have hblock : ∀ s, 0 ≤ ∑ e ∈ Ioc (2 ^ s) (2 ^ (s + 1)), deltaTerm K e :=
    fun s => sum_nonneg (fun e _ => deltaTerm_nonneg K e)
  have hqf : 0 ≤ qf := by
    have := far_tail_gen K (m + J) hK hS 0
    simpa using this
  have htail : ∀ N, ∑ e ∈ Ioc (2 ^ m) (2 ^ (m + N)), deltaTerm K e ≤ qn + qf := by
    intro N
    rw [sum_Ioc_pow_split _ m N]
    rcases le_or_gt N J with hN | hN
    · calc ∑ i ∈ range N, ∑ e ∈ Ioc (2 ^ (m + i)) (2 ^ (m + i + 1)), deltaTerm K e
          ≤ ∑ i ∈ range J, ∑ e ∈ Ioc (2 ^ (m + i)) (2 ^ (m + i + 1)), deltaTerm K e :=
            sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hN) (fun i _ _ => hblock _)
        _ ≤ qn := hn
        _ ≤ qn + qf := by linarith
    · obtain ⟨n, rfl⟩ : ∃ n, N = J + n := ⟨N - J, by omega⟩
      rw [sum_range_add]
      have hfar := far_tail_gen K (m + J) hK hS n
      have e : ∀ i, m + (J + i) = m + J + i := fun i => by omega
      simp only [e]
      linarith
  unfold DeltaK
  refine Real.tsum_le_of_sum_range_le (fun e => deltaTerm_nonneg K e) (fun M => ?_)
  have hM : M ≤ 2 ^ (m + M) + 1 := by
    have := Nat.lt_two_pow_self (n := M)
    have : 2 ^ M ≤ 2 ^ (m + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  calc ∑ e ∈ range M, deltaTerm K e ≤ ∑ e ∈ range (2 ^ (m + M) + 1), deltaTerm K e :=
        sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hM) (fun e _ _ => deltaTerm_nonneg K e)
    _ = ∑ e ∈ range (2 ^ m + 1), deltaTerm K e + ∑ e ∈ Ioc (2 ^ m) (2 ^ (m + M)), deltaTerm K e := by
        rw [range_eq_Ico, range_eq_Ico, ← Finset.Ico_add_one_add_one_eq_Ioc,
          sum_Ico_consecutive _ (Nat.zero_le _) (by
            have : 2 ^ m ≤ 2 ^ (m + M) := Nat.pow_le_pow_right (by norm_num) (by omega)
            omega)]
    _ ≤ H + (qn + qf) := add_le_add hH (htail M)
    _ = _ := by ring

/-- **The head from eight shard bounds, any `K`.** -/
theorem head_le_of_shards_gen (K N0 N1 N2 N3 N4 N5 N6 N7 : ℕ)
    (h0 : headShard K 1 23170 ≤ N0) (h1 : headShard K 23171 32768 ≤ N1)
    (h2 : headShard K 32769 40132 ≤ N2) (h3 : headShard K 40133 46341 ≤ N3)
    (h4 : headShard K 46342 51811 ≤ N4) (h5 : headShard K 51812 56756 ≤ N5)
    (h6 : headShard K 56757 61303 ≤ N6) (h7 : headShard K 61304 65536 ≤ N7) :
    ∑ e ∈ range (2 ^ 16 + 1), deltaTerm K e
      ≤ ((N0 + N1 + N2 + N3 + N4 + N5 + N6 + N7 : ℕ) : ℝ) / 10 ^ 22 := by
  rw [sum_range_succ_eq_Ioc, deltaTerm_zero, zero_add]
  have c : ∀ a b c : ℕ, a ≤ b → b ≤ c → ∑ e ∈ Ioc a c, deltaTerm K e
      = ∑ e ∈ Ioc a b, deltaTerm K e + ∑ e ∈ Ioc b c, deltaTerm K e :=
    fun a b c hab hbc => (sum_Ioc_consecutive _ hab hbc).symm
  rw [show (2 : ℕ) ^ 16 = 65536 by norm_num,
    c 0 61303 65536 (by norm_num) (by norm_num), c 0 56756 61303 (by norm_num) (by norm_num),
    c 0 51811 56756 (by norm_num) (by norm_num), c 0 46341 51811 (by norm_num) (by norm_num),
    c 0 40132 46341 (by norm_num) (by norm_num), c 0 32768 40132 (by norm_num) (by norm_num),
    c 0 23170 32768 (by norm_num) (by norm_num)]
  have s0 := shard_le K 0 23170 N0 h0
  have s1 := shard_le K 23170 32768 N1 h1
  have s2 := shard_le K 32768 40132 N2 h2
  have s3 := shard_le K 40132 46341 N3 h3
  have s4 := shard_le K 46341 51811 N4 h4
  have s5 := shard_le K 51811 56756 N5 h5
  have s6 := shard_le K 56756 61303 N6 h6
  have s7 := shard_le K 61303 65536 N7 h7
  push_cast
  rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div]
  linarith

end Erdos10.Delta10
