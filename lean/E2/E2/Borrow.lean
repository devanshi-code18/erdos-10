import Mathlib
import E2.Weight

/-!
# Paper v22, Lemma 10.35 `lem:barriers-borrow` (borrows and cylinders)

For `n, p < 2^L` let `r = (n − p) mod 2^L` and `b_i` the borrow into bit `i`
(`b_0 = 0`, `b_{i+1} = b_i` if `n_i = p_i`, else `p_i`). Then
* `bit_r`: `r_i = n_i ⊕ p_i ⊕ b_i` for `i < L`;
* `wt_sub`: for `p ≤ n`, `wt(n − p) = wt n − wt p + Σ_{i=1}^{L−1} b_i`;
* `cyl_injective`: on a digit cylinder `C` (bits outside `F` fixed) the map
  `p ↦ (r_i)_{i ∈ F}` is injective, and `card_cyl` (`|C| = 2^{|F|}`) makes it a bijection
  (`cyl_bijective`);
* `cyl_count`: `#{p ∈ C : p ≤ n, wt(n − p) ≤ k} ≤ Σ_{j ≤ k} C(d, j)`, `d = |F|`;
* `cyl_count_sharp`: equality for `n = 2^L − 1`, `F = {1, …, L−1}`, bit `0` fixed to `1`.
Kernel proofs.
-/
namespace Erdos10.E2.Borrow

open Erdos10.E2.Weight Finset

/-- Bit `i` of `x` as an integer `0/1`. -/
def bt (x i : ℕ) : ℤ := if x.testBit i then 1 else 0

/-- The borrow into bit `i` when subtracting `p` from `n`. -/
def borrow (n p : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => if n.testBit i = p.testBit i then borrow n p i else p.testBit i

theorem mod_two_pow_succ (x i : ℕ) : x % 2 ^ (i + 1) = x % 2 ^ i + (if x.testBit i then 2 ^ i else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ i) with h | h <;> simp [h]

theorem mod_two_pow_succ_int (x i : ℕ) :
    ((x % 2 ^ (i + 1) : ℕ) : ℤ) = ((x % 2 ^ i : ℕ) : ℤ) + bt x i * 2 ^ i := by
  rw [mod_two_pow_succ]; unfold bt; split_ifs <;> push_cast <;> ring

/-- The subtraction algorithm: `(n mod 2^i) − (p mod 2^i) = ((n − p) mod 2^i) − b_i 2^i`, and
the bits of `(n − p) mod 2^i` are `n_j ⊕ p_j ⊕ b_j`. -/
theorem invariant (n p : ℕ) : ∀ i : ℕ,
    ((n % 2 ^ i : ℕ) : ℤ) - ((p % 2 ^ i : ℕ) : ℤ) =
      ((n : ℤ) - p) % 2 ^ i - (if borrow n p i then 2 ^ i else 0) := by
  intro i
  induction i with
  | zero => simp [borrow]
  | succ i ih =>
    rw [mod_two_pow_succ_int n i, mod_two_pow_succ_int p i]
    set D : ℤ := (n : ℤ) - p
    have hcong : ((n % 2 ^ (i + 1) : ℕ) : ℤ) - ((p % 2 ^ (i + 1) : ℕ) : ℤ) ≡ D [ZMOD 2 ^ (i + 1)] := by
      have h1 : ((n % 2 ^ (i + 1) : ℕ) : ℤ) ≡ n [ZMOD 2 ^ (i + 1)] := by
        rw [Int.ModEq]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
      have h2 : ((p % 2 ^ (i + 1) : ℕ) : ℤ) ≡ p [ZMOD 2 ^ (i + 1)] := by
        rw [Int.ModEq]; push_cast; exact Int.emod_emod_of_dvd _ (dvd_refl _)
      exact h1.sub h2
    rw [mod_two_pow_succ_int n i, mod_two_pow_succ_int p i] at hcong
    have hlo : 0 ≤ D % 2 ^ i := Int.emod_nonneg _ (by positivity)
    have hhi : D % 2 ^ i < 2 ^ i := Int.emod_lt_of_pos _ (by positivity)
    have hDi : D % 2 ^ (i + 1) % 2 ^ i = D % 2 ^ i := Int.emod_emod_of_dvd _ (pow_dvd_pow 2 (by omega))
    have hpow : (2 : ℤ) ^ (i + 1) = 2 * 2 ^ i := by ring
    -- the new low part
    set x : ℤ := bt n i - bt p i - (if borrow n p i then 1 else 0)
    have hval : ((n % 2 ^ i : ℕ) : ℤ) + bt n i * 2 ^ i - (((p % 2 ^ i : ℕ) : ℤ) + bt p i * 2 ^ i) =
        D % 2 ^ i + x * 2 ^ i := by
      rw [show ((n % 2 ^ i : ℕ) : ℤ) + bt n i * 2 ^ i - (((p % 2 ^ i : ℕ) : ℤ) + bt p i * 2 ^ i) =
        (((n % 2 ^ i : ℕ) : ℤ) - ((p % 2 ^ i : ℕ) : ℤ)) + (bt n i - bt p i) * 2 ^ i by ring, ih]
      simp only [x]; split_ifs <;> ring
    rw [hval]
    rw [hval] at hcong
    have hbor : (if borrow n p (i + 1) then (1 : ℤ) else 0) = if x < 0 then 1 else 0 := by
      simp only [borrow, x, bt]
      by_cases hn : n.testBit i <;> by_cases hp : p.testBit i <;> by_cases hb : borrow n p i <;>
        simp [hn, hp, hb]
    have hx : -2 ≤ x ∧ x ≤ 1 := by
      simp only [x, bt]; constructor <;> split_ifs <;> norm_num
    -- y = x + 2 b_{i+1} ∈ {0,1}
    set y : ℤ := x + 2 * (if x < 0 then 1 else 0)
    have hy : 0 ≤ y ∧ y ≤ 1 := by
      simp only [y]; split_ifs with h <;> constructor <;> omega
    have hfin : D % 2 ^ (i + 1) = D % 2 ^ i + y * 2 ^ i := by
      have hc := hcong.symm
      rw [Int.ModEq] at hc
      have hrange0 : 0 ≤ D % 2 ^ i + y * 2 ^ i := by nlinarith [hy.1]
      have hrange1 : D % 2 ^ i + y * 2 ^ i < 2 ^ (i + 1) := by rw [hpow]; nlinarith [hy.2]
      have hmod : (D % 2 ^ i + x * 2 ^ i) % 2 ^ (i + 1) = D % 2 ^ i + y * 2 ^ i := by
        have : D % 2 ^ i + x * 2 ^ i = (D % 2 ^ i + y * 2 ^ i) +
            (-(if x < 0 then 1 else 0)) * 2 ^ (i + 1) := by
          simp only [y]; rw [hpow]; ring
        rw [this, Int.add_mul_emod_self_right, Int.emod_eq_of_lt hrange0 hrange1]
      rw [← hmod, hc]
    rw [hfin]
    have : (if borrow n p (i + 1) then (2 : ℤ) ^ (i + 1) else 0) =
        (if borrow n p (i + 1) then (1 : ℤ) else 0) * 2 ^ (i + 1) := by split_ifs <;> ring
    rw [this, hbor, hpow]
    simp only [y]
    ring

/-- The result `r = (n − p) mod 2^L` as a natural number. -/
def res (n p L : ℕ) : ℕ := (((n : ℤ) - p) % 2 ^ L).toNat

theorem res_cast (n p L : ℕ) : ((res n p L : ℕ) : ℤ) = ((n : ℤ) - p) % 2 ^ L :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))

/-- `B_i` as an integer. -/
def bb (n p i : ℕ) : ℤ := if borrow n p i then 1 else 0

/-- The bit identity `r_i = n_i − p_i − b_i + 2 b_{i+1}` (`i < L`). -/
theorem bit_identity (n p L i : ℕ) (hi : i < L) :
    bt (res n p L) i = bt n i - bt p i - bb n p i + 2 * bb n p (i + 1) := by
  set D : ℤ := (n : ℤ) - p
  have hR : ((res n p L % 2 ^ (i + 1) : ℕ) : ℤ) = D % 2 ^ (i + 1) := by
    push_cast; rw [res_cast]; exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have hR' : ((res n p L % 2 ^ i : ℕ) : ℤ) = D % 2 ^ i := by
    push_cast; rw [res_cast]; exact Int.emod_emod_of_dvd _ (pow_dvd_pow 2 (by omega))
  have h1 := mod_two_pow_succ_int (res n p L) i
  have hi1 := invariant n p (i + 1)
  have hi0 := invariant n p i
  rw [mod_two_pow_succ_int n i, mod_two_pow_succ_int p i] at hi1
  have hpos : (0 : ℤ) < 2 ^ i := by positivity
  have key : bt (res n p L) i * 2 ^ i =
      (bt n i - bt p i - bb n p i + 2 * bb n p (i + 1)) * 2 ^ i := by
    have e1 : bt (res n p L) i * 2 ^ i = D % 2 ^ (i + 1) - D % 2 ^ i := by
      rw [← hR, ← hR', h1]; ring
    rw [e1]
    have hb1 : (if borrow n p (i + 1) then (2 : ℤ) ^ (i + 1) else 0) = bb n p (i + 1) * 2 ^ (i + 1) := by
      unfold bb; split_ifs <;> ring
    have hb0 : (if borrow n p i then (2 : ℤ) ^ i else 0) = bb n p i * 2 ^ i := by
      unfold bb; split_ifs <;> ring
    rw [hb1] at hi1; rw [hb0] at hi0
    rw [pow_succ] at hi1 ⊢
    linear_combination hi0 - hi1
  exact mul_right_cancel₀ hpos.ne' key

/-- `r_i = n_i ⊕ p_i ⊕ b_i` for `i < L`. -/
theorem bit_r (n p L i : ℕ) (hi : i < L) :
    (res n p L).testBit i = xor (xor (n.testBit i) (p.testBit i)) (borrow n p i) := by
  have h := bit_identity n p L i hi
  unfold bt bb at h
  simp only [borrow] at h
  by_cases hr : (res n p L).testBit i <;> by_cases hn : n.testBit i <;>
    by_cases hp : p.testBit i <;> by_cases hb : borrow n p i <;> simp_all

/-- Binary weight as a sum of bits. -/
theorem wt_eq_sum_bits (L x : ℕ) (hx : x < 2 ^ L) : (wt x : ℤ) = ∑ i ∈ range L, bt x i := by
  induction L generalizing x with
  | zero => have : x = 0 := by simpa using hx
            subst this; simp
  | succ L ih =>
    rw [Finset.sum_range_succ']
    have hx2 : x / 2 < 2 ^ L := by rw [pow_succ] at hx; omega
    have h := ih (x / 2) hx2
    have hbits : ∀ i ∈ range L, bt x (i + 1) = bt (x / 2) i := by
      intro i _; unfold bt; rw [Nat.testBit_succ]
    rw [Finset.sum_congr rfl hbits, ← h, wt_eq x]
    unfold bt
    rw [Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
    · simp [h0]
    · simp [h1]; ring

theorem res_of_le (n p L : ℕ) (hn : n < 2 ^ L) (hpn : p ≤ n) : res n p L = n - p := by
  have : ((n : ℤ) - p) % 2 ^ L = n - p := by
    apply Int.emod_eq_of_lt (by omega)
    have : (n : ℤ) < 2 ^ L := by exact_mod_cast hn
    omega
  unfold res; rw [this]; omega

theorem borrow_last (n p L : ℕ) (hn : n < 2 ^ L) (hpn : p ≤ n) : borrow n p L = false := by
  have h := invariant n p L
  have hn' : n % 2 ^ L = n := Nat.mod_eq_of_lt hn
  have hp' : p % 2 ^ L = p := Nat.mod_eq_of_lt (by omega)
  rw [hn', hp'] at h
  have : ((n : ℤ) - p) % 2 ^ L = n - p := by
    apply Int.emod_eq_of_lt (by omega)
    have : (n : ℤ) < 2 ^ L := by exact_mod_cast hn
    omega
  rw [this] at h
  by_contra hb
  rw [Bool.not_eq_false] at hb
  simp only [hb, ite_true] at h
  have : (0 : ℤ) < 2 ^ L := by positivity
  linarith

/-- **Lemma 10.35, weight identity.** For `p ≤ n < 2^L`:
`wt(n − p) = wt n − wt p + Σ_{i=1}^{L−1} b_i`. -/
theorem wt_sub (n p L : ℕ) (hn : n < 2 ^ L) (hpn : p ≤ n) :
    (wt (n - p) : ℤ) = wt n - wt p + ∑ i ∈ Ioo 0 L, bb n p i := by
  have hp : p < 2 ^ L := by omega
  rw [← res_of_le n p L hn hpn, wt_eq_sum_bits L _ (by rw [res_of_le n p L hn hpn]; omega),
    wt_eq_sum_bits L n hn, wt_eq_sum_bits L p hp]
  rw [Finset.sum_congr rfl (fun i hi => bit_identity n p L i (Finset.mem_range.mp hi))]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  have hIoo : ∑ i ∈ Ioo 0 L, bb n p i = ∑ k ∈ range (L - 1), bb n p (k + 1) := by
    rw [show Ioo 0 L = Ico 1 L by ext x; simp; omega, Finset.sum_Ico_eq_sum_range]
    apply Finset.sum_congr rfl; intro k _; rw [add_comm]
  have hA : ∑ i ∈ range L, bb n p i = ∑ i ∈ Ioo 0 L, bb n p i := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Finset.sum_range_succ', hIoo]
    simp [bb, borrow]
  have hB : ∑ i ∈ range L, bb n p (i + 1) = ∑ i ∈ Ioo 0 L, bb n p i + bb n p L := by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    rw [Finset.sum_range_succ, hIoo]
    simp
  have hL0 : bb n p L = 0 := by simp [bb, borrow_last n p L hn hpn]
  rw [hA, hB, hL0]
  ring

/-! ## Cylinders -/

theorem sum_pow_lt_of_lt (s : Finset ℕ) (a : ℕ) (h : ∀ i ∈ s, i < a) : ∑ i ∈ s, 2 ^ i < 2 ^ a := by
  calc ∑ i ∈ s, 2 ^ i ≤ ∑ i ∈ range a, 2 ^ i :=
        Finset.sum_le_sum_of_subset (fun i hi => Finset.mem_range.mpr (h i hi))
    _ < 2 ^ a := by rw [Nat.geomSum_eq (le_refl 2) a]; simp

theorem testBit_sum_pow (S : Finset ℕ) (j : ℕ) :
    (∑ i ∈ S, 2 ^ i).testBit j = decide (j ∈ S) := by
  induction S using Finset.induction_on_max generalizing j with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha]
    have hx : ∑ i ∈ s, 2 ^ i < 2 ^ a := sum_pow_lt_of_lt s a hlt
    rcases lt_trichotomy j a with hj | rfl | hj
    · rw [Nat.testBit_two_pow_add_gt hj, ih]
      simp [Finset.mem_insert, hj.ne]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]
      simp
    · have hlt' : 2 ^ a + ∑ i ∈ s, 2 ^ i < 2 ^ j := by
        have : 2 ^ (a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
        rw [pow_succ] at this; omega
      rw [Nat.testBit_lt_two_pow hlt']
      have : j ∉ insert a s := by
        rw [Finset.mem_insert]; push Not
        exact ⟨hj.ne', fun h => absurd (hlt j h) (by omega)⟩
      simp [this]

/-- The digit cylinder: `L`-bit words whose bits outside `F` are the fixed `c i`. -/
def cyl (L : ℕ) (F : Finset ℕ) (c : ℕ → Bool) : Finset ℕ :=
  (range (2 ^ L)).filter (fun p => ∀ i ∈ range L, i ∉ F → p.testBit i = c i)

/-- The map `p ↦ (r_i)_{i ∈ F}`, encoded as the set of positions `i ∈ F` with `r_i = 1`. -/
def Φ (n L : ℕ) (F : Finset ℕ) (p : ℕ) : Finset ℕ := F.filter (fun i => (res n p L).testBit i)

theorem eq_of_bits {L p p' : ℕ} (hp : p < 2 ^ L) (hp' : p' < 2 ^ L)
    (h : ∀ j < L, p.testBit j = p'.testBit j) : p = p' := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < L
  · exact h j hj
  · have h1 : p < 2 ^ j := lt_of_lt_of_le hp (Nat.pow_le_pow_right (by norm_num) (by omega))
    have h2 : p' < 2 ^ j := lt_of_lt_of_le hp' (Nat.pow_le_pow_right (by norm_num) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- **Lemma 10.35, injectivity.** On a cylinder, `p ↦ (r_i)_{i ∈ F}` is injective. -/
theorem cyl_injective (n L : ℕ) (F : Finset ℕ) (c : ℕ → Bool) :
    Set.InjOn (Φ n L F) (cyl L F c) := by
  intro p hp p' hp' hΦ
  simp only [cyl, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hp hp'
  have key : ∀ i ≤ L, (∀ j < i, p.testBit j = p'.testBit j) ∧ borrow n p i = borrow n p' i := by
    intro i
    induction i with
    | zero => intro _; exact ⟨fun j hj => absurd hj (Nat.not_lt_zero _), rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨hbits, hb⟩ := ih (by omega)
      have hpi : p.testBit i = p'.testBit i := by
        by_cases hiF : i ∈ F
        · have h1 : i ∈ Φ n L F p ↔ i ∈ Φ n L F p' := by rw [hΦ]
          simp only [Φ, Finset.mem_filter, hiF, true_and] at h1
          rw [bit_r n p L i (show i < L by omega), bit_r n p' L i (show i < L by omega), hb] at h1
          cases h2 : p.testBit i <;> cases h3 : p'.testBit i <;>
            cases n.testBit i <;> cases borrow n p' i <;> simp_all
        · rw [hp.2 i (show i < L by omega) hiF,
            hp'.2 i (show i < L by omega) hiF]
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
        · exact hbits j hj
        · exact hpi
      · simp only [borrow, hpi, hb]
  exact eq_of_bits hp.1 hp'.1 (fun j hj => (key L le_rfl).1 j hj)

/-- `|C| = 2^{|F|}` for `F ⊆ {0, …, L−1}`. -/
theorem card_cyl (L : ℕ) (F : Finset ℕ) (c : ℕ → Bool) (hF : F ⊆ range L) :
    (cyl L F c).card = 2 ^ F.card := by
  set G := ((range L) \ F).filter (fun i => c i = true) with hG
  have hdisj : ∀ T ⊆ F, Disjoint T G := by
    intro T hT
    rw [Finset.disjoint_left]
    intro x hxT hxG
    simp only [hG, Finset.mem_filter, Finset.mem_sdiff] at hxG
    exact hxG.1.2 (hT hxT)
  rw [← Finset.card_powerset]
  symm
  apply Finset.card_bij (fun T _ => ∑ i ∈ T ∪ G, 2 ^ i)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    simp only [cyl, Finset.mem_filter, Finset.mem_range]
    refine ⟨sum_pow_lt_of_lt _ L ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_range.mp (hF (hT h))
      · simp only [hG, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at h; exact h.1.1
    · intro i hi hiF
      rw [testBit_sum_pow]
      have : i ∉ T := fun h => hiF (hT h)
      by_cases hc : c i = true
      · have : i ∈ G := by simp [hG, hi, hiF, hc]
        simp [this, hc]
      · have : i ∉ G := by simp [hG, hc]
        simp_all
  · intro T hT T' hT' heq
    rw [Finset.mem_powerset] at hT hT'
    have h : T ∪ G = T' ∪ G := by
      ext x
      have := congrArg (fun m => m.testBit x) heq
      simp only [testBit_sum_pow, decide_eq_decide] at this
      exact this
    ext x
    constructor
    · intro hx
      have : x ∈ T' ∪ G := h ▸ Finset.mem_union_left G hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact h1
      · exact absurd h1 (Finset.disjoint_left.mp (hdisj T hT) hx)
    · intro hx
      have : x ∈ T ∪ G := h.symm ▸ Finset.mem_union_left G hx
      rcases Finset.mem_union.mp this with h1 | h1
      · exact h1
      · exact absurd h1 (Finset.disjoint_left.mp (hdisj T' hT') hx)
  · intro p hp
    simp only [cyl, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨F.filter (fun i => p.testBit i), Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hlt : ∑ i ∈ F.filter (fun i => p.testBit i) ∪ G, 2 ^ i < 2 ^ L := by
      apply sum_pow_lt_of_lt
      intro i hi
      rcases Finset.mem_union.mp hi with h | h
      · exact Finset.mem_range.mp (hF (Finset.mem_of_mem_filter i h))
      · simp only [hG, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_range] at h; exact h.1.1
    apply eq_of_bits hlt hp.1
    intro j hj
    rw [testBit_sum_pow]
    by_cases hjF : j ∈ F
    · have : j ∉ G := by simp [hG, hjF]
      simp [hjF, this]
    · have hc := hp.2 j hj hjF
      by_cases hcj : c j = true
      · have : j ∈ G := by simp [hG, hj, hjF, hcj]
        simp [this, hc, hcj]
      · have : j ∉ G := by simp [hG, hcj]
        simp [this, hjF, hc, hcj]

/-- **Lemma 10.35, bijection.** `p ↦ (r_i)_{i ∈ F}` maps the cylinder bijectively onto all
subsets of `F` (i.e. onto `{0,1}^F`). -/
theorem cyl_bijective (n L : ℕ) (F : Finset ℕ) (c : ℕ → Bool) (hF : F ⊆ range L) :
    Set.InjOn (Φ n L F) (cyl L F c) ∧ ∀ T ⊆ F, ∃ p ∈ cyl L F c, Φ n L F p = T := by
  refine ⟨cyl_injective n L F c, ?_⟩
  intro T hT
  have hmaps : ∀ p ∈ cyl L F c, Φ n L F p ∈ F.powerset := fun p _ =>
    Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hcard : (F.powerset).card ≤ (cyl L F c).card := by
    rw [card_cyl L F c hF, Finset.card_powerset]
  obtain ⟨p, hp, hpT⟩ := Finset.surj_on_of_inj_on_of_card_le (fun p hp => Φ n L F p) hmaps
    (fun p p' hp hp' h => cyl_injective n L F c hp hp' h) hcard T (Finset.mem_powerset.mpr hT)
  exact ⟨p, hp, hpT.symm⟩

theorem card_filter_le_wt (n p L : ℕ) (F : Finset ℕ) (hF : F ⊆ range L) :
    ((Φ n L F p).card : ℤ) ≤ ∑ i ∈ range L, bt (res n p L) i := by
  have h1 : ((Φ n L F p).card : ℤ) = ∑ i ∈ F, bt (res n p L) i := by
    unfold Φ bt
    rw [Finset.card_filter]
    push_cast
    rfl
  rw [h1]
  apply Finset.sum_le_sum_of_subset_of_nonneg hF
  intro i _ _; unfold bt; split_ifs <;> norm_num

theorem card_small_subsets (F : Finset ℕ) (k : ℕ) :
    (F.powerset.filter (fun T => T.card ≤ k)).card = ∑ j ∈ range (k + 1), F.card.choose j := by
  rw [Finset.card_filter]
  rw [Finset.sum_powerset_apply_card (fun m => if m ≤ k then 1 else 0)]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  apply Finset.sum_subset
  · intro x hx; simp only [Finset.mem_filter, Finset.mem_range] at hx ⊢; omega
  · intro x hx hx'
    simp only [Finset.mem_filter, Finset.mem_range, not_and] at hx hx'
    exact Nat.choose_eq_zero_of_lt (by by_contra h; exact absurd (hx' (by omega)) (by omega))

/-- **Lemma 10.35, count.** `#{p ∈ C : p ≤ n, wt(n − p) ≤ k} ≤ Σ_{j ≤ k} C(d, j)`, `d = |F|`. -/
theorem cyl_count (n L k : ℕ) (F : Finset ℕ) (c : ℕ → Bool) (hF : F ⊆ range L) (hn : n < 2 ^ L) :
    ((cyl L F c).filter (fun p => p ≤ n ∧ wt (n - p) ≤ k)).card ≤
      ∑ j ∈ range (k + 1), F.card.choose j := by
  rw [← card_small_subsets F k]
  apply Finset.card_le_card_of_injOn (Φ n L F)
  · intro p hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have h1 := card_filter_le_wt n p L F hF
    have h2 := wt_eq_sum_bits L (res n p L) (by rw [res_of_le n p L hn hp.2.1]; omega)
    rw [res_of_le n p L hn hp.2.1] at h2
    rw [res_of_le n p L hn hp.2.1] at h1
    have : ((Φ n L F p).card : ℤ) ≤ k := by
      have h3 : (wt (n - p) : ℤ) ≤ k := by exact_mod_cast hp.2.2
      linarith
    exact_mod_cast this
  · intro p hp p' hp' h
    exact cyl_injective n L F c (Finset.mem_of_mem_filter p hp) (Finset.mem_of_mem_filter p' hp') h

/-- **Lemma 10.35, sharpness.** For `n = 2^L − 1`, `F = {1, …, L−1}` and bit `0` fixed to `1`, the
count equals `Σ_{j ≤ k} C(L−1, j)`. -/
theorem cyl_count_sharp (L k : ℕ) (hL : 1 ≤ L) :
    ((cyl L (Ioo 0 L) (fun _ => true)).filter
      (fun p => p ≤ 2 ^ L - 1 ∧ wt (2 ^ L - 1 - p) ≤ k)).card =
      ∑ j ∈ range (k + 1), (L - 1).choose j := by
  set F := Ioo 0 L with hFdef
  set c : ℕ → Bool := fun _ => true
  set n := 2 ^ L - 1 with hn
  have hFL : F ⊆ range L := by intro x hx; simp [hFdef] at hx; simp; omega
  have hnL : n < 2 ^ L := by have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
  have hcardF : F.card = L - 1 := by rw [hFdef, Nat.card_Ioo]; omega
  -- on the cylinder, `wt(n − p) = |Φ p|`
  have hwt : ∀ p ∈ cyl L F c, p ≤ n ∧ (wt (n - p) : ℤ) = (Φ n L F p).card := by
    intro p hp
    simp only [cyl, Finset.mem_filter, Finset.mem_range] at hp
    have hpn : p ≤ n := by omega
    refine ⟨hpn, ?_⟩
    have h2 := wt_eq_sum_bits L (res n p L) (by rw [res_of_le n p L hnL hpn]; omega)
    rw [res_of_le n p L hnL hpn] at h2
    rw [h2]
    have hsplit : ∑ i ∈ range L, bt (n - p) i = bt (n - p) 0 + ∑ i ∈ F, bt (n - p) i := by
      obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
      rw [Finset.sum_range_succ', hFdef, show Ioo 0 (L' + 1) = Ico 1 (L' + 1) by ext x; simp; omega,
        Finset.sum_Ico_eq_sum_range, show L' + 1 - 1 = L' by omega, add_comm]
      congr 1
      apply Finset.sum_congr rfl; intro k _; rw [add_comm]
    have h0 : bt (n - p) 0 = 0 := by
      have hb := bit_r n p L 0 (by omega)
      rw [res_of_le n p L hnL hpn] at hb
      have hn0 : n.testBit 0 = true := by
        rw [Nat.testBit_zero, hn]
        have : 2 ^ L % 2 = 0 := by
          obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
          rw [pow_succ]; simp
        have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
        simp; omega
      have hp0 : p.testBit 0 = true := hp.2 0 (by omega) (by simp [hFdef])
      rw [hn0, hp0] at hb
      unfold bt; simp [hb, borrow]
    have hF' : ((Φ n L F p).card : ℤ) = ∑ i ∈ F, bt (n - p) i := by
      unfold Φ bt
      rw [Finset.card_filter, res_of_le n p L hnL hpn]
      push_cast; rfl
    rw [hsplit, h0, hF', zero_add]
  rw [hcardF.symm, ← card_small_subsets F k]
  apply Finset.card_bij (fun p _ => Φ n L F p)
  · intro p hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨hpn, hw⟩ := hwt p hp.1
    simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    have : ((Φ n L F p).card : ℤ) ≤ k := by
      have h3 : (wt (n - p) : ℤ) ≤ k := by exact_mod_cast hp.2.2
      linarith
    exact_mod_cast this
  · intro p hp p' hp' h
    exact cyl_injective n L F c (Finset.mem_of_mem_filter p hp) (Finset.mem_of_mem_filter p' hp') h
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_powerset] at hT
    obtain ⟨p, hp, hpT⟩ := (cyl_bijective n L F c hFL).2 T hT.1
    refine ⟨p, ?_, hpT⟩
    obtain ⟨hpn, hw⟩ := hwt p hp
    simp only [Finset.mem_filter]
    refine ⟨hp, hpn, ?_⟩
    have : (wt (n - p) : ℤ) ≤ k := by rw [hw, hpT]; exact_mod_cast hT.2
    exact_mod_cast this

end Erdos10.E2.Borrow
