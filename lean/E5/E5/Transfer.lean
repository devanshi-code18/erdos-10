import E5.Neutral

/-!
# Theorem 6.10 (transfer of prescribed-digit theorems to `n − p`)

The borrow rule (Lemma barriers-borrow, the part used here), the cylinder of `p` that forces
prescribed digits of `n − p`, and the count of its primes from a prescribed-digit theorem
(Bourgain, Swaenepoel) taken as a named input.
-/

namespace E5.Transfer

open Finset

/-- the borrow into bit `i` of `n − p` -/
def bor (n p i : ℕ) : Bool := decide (n % 2 ^ i < p % 2 ^ i)

lemma sub_div_parity (N Qn Rn Qp Rp : ℕ) (hN : 0 < N) (hRn : Rn < N) (hRp : Rp < N)
    (h : N * Qp + Rp ≤ N * Qn + Rn) :
    (N * Qn + Rn - (N * Qp + Rp)) / N % 2 =
      if Rn < Rp then (Qn + Qp + 1) % 2 else (Qn + Qp) % 2 := by
  by_cases hR : Rn < Rp
  · rw [if_pos hR]
    have hQ : Qp < Qn := by
      by_contra hc; push Not at hc
      have : N * Qn ≤ N * Qp := Nat.mul_le_mul_left N hc
      omega
    obtain ⟨D, rfl⟩ : ∃ D, Qn = Qp + 1 + D := ⟨Qn - Qp - 1, by omega⟩
    have e : N * (Qp + 1 + D) + Rn - (N * Qp + Rp) = (N + Rn - Rp) + N * D := by
      have : N * (Qp + 1 + D) = N * Qp + N + N * D := by ring
      rw [this]; omega
    rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
    omega
  · rw [if_neg hR]
    push Not at hR
    have hQ : Qp ≤ Qn := by
      by_contra hc; push Not at hc
      have : N * (Qn + 1) ≤ N * Qp := Nat.mul_le_mul_left N hc
      have : N * (Qn + 1) = N * Qn + N := by ring
      omega
    obtain ⟨D, rfl⟩ : ∃ D, Qn = Qp + D := ⟨Qn - Qp, by omega⟩
    have e : N * (Qp + D) + Rn - (N * Qp + Rp) = (Rn - Rp) + N * D := by
      have : N * (Qp + D) = N * Qp + N * D := by ring
      rw [this]; omega
    rw [e, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (by omega), zero_add]
    omega

/-- **Borrow rule, output bit.** For `p ≤ n`: `(n − p)_i = n_i ⊕ p_i ⊕ b_i`. -/
theorem testBit_sub (n p i : ℕ) (h : p ≤ n) :
    (n - p).testBit i = xor (xor (n.testBit i) (p.testBit i)) (bor n p i) := by
  have hq : 0 < 2 ^ i := by positivity
  have key := sub_div_parity (2 ^ i) (n / 2 ^ i) (n % 2 ^ i) (p / 2 ^ i) (p % 2 ^ i) hq
    (Nat.mod_lt n hq) (Nat.mod_lt p hq) (by rw [Nat.div_add_mod, Nat.div_add_mod]; exact h)
  rw [Nat.div_add_mod, Nat.div_add_mod] at key
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, key]
  unfold bor
  have h3 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : p / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  by_cases hR : n % 2 ^ i < p % 2 ^ i
  · rw [if_pos hR, decide_eq_true hR]
    rcases (by omega : n / 2 ^ i % 2 = 0 ∨ n / 2 ^ i % 2 = 1) with a | a <;>
    rcases (by omega : p / 2 ^ i % 2 = 0 ∨ p / 2 ^ i % 2 = 1) with b | b <;>
    · have : (n / 2 ^ i + p / 2 ^ i + 1) % 2 = (n / 2 ^ i % 2 + p / 2 ^ i % 2 + 1) % 2 := by omega
      rw [this, a, b]; simp
  · rw [if_neg hR, decide_eq_false hR]
    rcases (by omega : n / 2 ^ i % 2 = 0 ∨ n / 2 ^ i % 2 = 1) with a | a <;>
    rcases (by omega : p / 2 ^ i % 2 = 0 ∨ p / 2 ^ i % 2 = 1) with b | b <;>
    · have : (n / 2 ^ i + p / 2 ^ i) % 2 = (n / 2 ^ i % 2 + p / 2 ^ i % 2) % 2 := by omega
      rw [this, a, b]; simp

/-- **Borrow rule, recursion.** `b_{i+1} = b_i` if `n_i = p_i`, and `b_{i+1} = p_i` otherwise. -/
theorem bor_succ (n p i : ℕ) :
    bor n p (i + 1) = if n.testBit i = p.testBit i then bor n p i else p.testBit i := by
  unfold bor
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hq : 0 < 2 ^ i := by positivity
  have h1 := Nat.mod_lt n hq
  have h2 := Nat.mod_lt p hq
  have h3 : n / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  have h4 : p / 2 ^ i % 2 < 2 := Nat.mod_lt _ (by norm_num)
  set N := 2 ^ i
  set a := n / N % 2
  set b := p / N % 2
  set Rn := n % N
  set Rp := p % N
  interval_cases a <;> interval_cases b
  · simp
  · simp only [mul_zero, add_zero, mul_one]
    rw [decide_eq_true (by omega)]; simp
  · simp only [mul_zero, add_zero, mul_one]
    rw [decide_eq_false (by omega)]; simp
  · simp

lemma bor_zero (n p : ℕ) : bor n p 0 = false := by simp [bor, Nat.mod_one]

/-! ## The cylinder forcing the digits of `n − p` on `T` -/

variable (n : ℕ) (T : Finset ℕ) (v : ℕ → Bool)

/-- the predicted borrow into bit `i` (meaningful for `i ∈ T`) -/
def cb : ℕ → Bool
  | 0 => false
  | i + 1 => if i ∈ T then
      (if n.testBit i = xor (xor (n.testBit i) (v i)) (cb i) then cb i else xor (xor (n.testBit i) (v i)) (cb i))
      else !(n.testBit i)

/-- the prescribed bit of `p` at `i ∈ T` -/
def pT (i : ℕ) : Bool := xor (xor (n.testBit i) (v i)) (cb n T v i)

/-- the run starts of `T` at positions `≥ 2` give the helper positions `s − 1` -/
def helpers : Finset ℕ := (T.filter (fun s => 2 ≤ s ∧ s - 1 ∉ T)).image (· - 1)

/-- membership in the cylinder -/
def InCyl (L p : ℕ) : Prop :=
  p.testBit 0 = true ∧ p.testBit (L - 2) = true ∧ (∀ i ∈ T, p.testBit i = pT n T v i) ∧
    ∀ h ∈ helpers T, p.testBit h = !(n.testBit h)

/-- **In the cylinder the borrows are predicted.** -/
theorem bor_eq_cb (L p : ℕ) (hT : ∀ i ∈ T, 1 ≤ i) (hp : InCyl n T v L p) :
    ∀ i ∈ T, bor n p i = cb n T v i := by
  obtain ⟨h0, -, hTp, hH⟩ := hp
  intro i hi
  induction i with
  | zero => exact absurd (hT 0 hi) (by norm_num)
  | succ i ih =>
    rw [bor_succ]
    simp only [cb]
    by_cases hiT : i ∈ T
    · rw [if_pos hiT, ih hiT, hTp i hiT]; rfl
    · rw [if_neg hiT]
      rcases Nat.eq_zero_or_pos i with rfl | hipos
      · -- `i + 1 = 1`: `p_0 = 1`, `b_0 = 0`
        rw [h0, bor_zero]
        cases n.testBit 0 <;> simp
      · -- a run start `≥ 2`: helper bit `p_i = ¬ n_i`
        have hh : i ∈ helpers T := by
          simp only [helpers, mem_image, mem_filter]
          exact ⟨i + 1, ⟨hi, by omega, by simpa using hiT⟩, by simp⟩
        rw [hH i hh]
        cases n.testBit i <;> simp

/-- **The digits of `n − p` on `T` are the prescribed ones**, for every `p ≤ n` in the cylinder. -/
theorem digits_forced (L p : ℕ) (hT : ∀ i ∈ T, 1 ≤ i) (hp : InCyl n T v L p) (hpn : p ≤ n) :
    ∀ i ∈ T, (n - p).testBit i = v i := by
  intro i hi
  rw [testBit_sub n p i hpn, bor_eq_cb n T v L p hT hp i hi, hp.2.2.1 i hi]
  unfold pT
  cases n.testBit i <;> cases v i <;> cases cb n T v i <;> rfl

end E5.Transfer

namespace E5.Transfer

open Finset

/-- the cylinder of `M`-bit integers with prescribed bits `val` on `P` -/
def cyl (M : ℕ) (P : Finset ℕ) (val : ℕ → Bool) : Finset ℕ :=
  (range (2 ^ M)).filter (fun x => ∀ i ∈ P, x.testBit i = val i)

lemma testBit_two_pow_add_self (x j : ℕ) (h : x < 2 ^ j) : Nat.testBit (2 ^ j + x) j = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ j + x = x + 2 ^ j * 1 by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h]
  rfl

theorem card_cyl (M : ℕ) (P : Finset ℕ) (val : ℕ → Bool) (hP : P ⊆ range M) :
    (cyl M P val).card = 2 ^ (M - P.card) := by
  classical
  induction M generalizing P with
  | zero =>
    have : P = ∅ := by
      rw [← subset_empty]; simpa using hP
    subst this; simp [cyl]
  | succ M ih =>
    have hE : P.erase M ⊆ range M := by
      intro i hi
      have h1 := mem_range.1 (hP (mem_of_mem_erase hi))
      have h2 := ne_of_mem_erase hi
      exact mem_range.2 (by omega)
    have ihE := ih (P.erase M) hE
    unfold cyl at ihE ⊢
    have hsplit : ((range (2 ^ (M + 1))).filter (fun x => ∀ i ∈ P, x.testBit i = val i)).card =
        ((range (2 ^ M)).filter (fun x => ∀ i ∈ P, x.testBit i = val i)).card +
        ((range (2 ^ M)).filter (fun x => ∀ i ∈ P, (2 ^ M + x).testBit i = val i)).card := by
      rw [card_filter, card_filter, card_filter, pow_succ, mul_two, sum_range_add]
    rw [hsplit]
    -- the two halves
    have hlow : ∀ x ∈ range (2 ^ M), (∀ i ∈ P, x.testBit i = val i) ↔
        ((∀ i ∈ P.erase M, x.testBit i = val i) ∧ (M ∈ P → val M = false)) := by
      intro x hx
      have hxM := Nat.testBit_lt_two_pow (mem_range.1 hx)
      constructor
      · intro h; refine ⟨fun i hi => h i (mem_of_mem_erase hi), fun hM => ?_⟩
        rw [← h M hM, hxM]
      · rintro ⟨h1, h2⟩ i hi
        by_cases hiM : i = M
        · subst hiM; rw [hxM, h2 hi]
        · exact h1 i (mem_erase.2 ⟨hiM, hi⟩)
    have hhigh : ∀ x ∈ range (2 ^ M), (∀ i ∈ P, (2 ^ M + x).testBit i = val i) ↔
        ((∀ i ∈ P.erase M, x.testBit i = val i) ∧ (M ∈ P → val M = true)) := by
      intro x hx
      have hxM := testBit_two_pow_add_self x M (mem_range.1 hx)
      have hlt : ∀ i ∈ P.erase M, (2 ^ M + x).testBit i = x.testBit i := by
        intro i hi
        have h1 := mem_range.1 (hP (mem_of_mem_erase hi))
        have h2 := ne_of_mem_erase hi
        exact Nat.testBit_two_pow_add_gt (by omega) x
      constructor
      · intro h; refine ⟨fun i hi => (hlt i hi) ▸ h i (mem_of_mem_erase hi), fun hM => ?_⟩
        rw [← h M hM, hxM]
      · rintro ⟨h1, h2⟩ i hi
        by_cases hiM : i = M
        · subst hiM; rw [hxM, h2 hi]
        · rw [hlt i (mem_erase.2 ⟨hiM, hi⟩)]; exact h1 i (mem_erase.2 ⟨hiM, hi⟩)
    have e1 : ((range (2 ^ M)).filter (fun x => ∀ i ∈ P, x.testBit i = val i)).card =
        if M ∈ P ∧ val M = true then 0 else ((range (2 ^ M)).filter (fun x => ∀ i ∈ P.erase M, x.testBit i = val i)).card := by
      split_ifs with hc
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx h
        have := ((hlow x hx).1 h).2 hc.1
        rw [hc.2] at this; exact absurd this (by decide)
      · congr 1; apply filter_congr; intro x hx
        rw [hlow x hx]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, fun hM => ?_⟩
          cases hv : val M
          · rfl
          · exact absurd ⟨hM, hv⟩ hc
    have e2 : ((range (2 ^ M)).filter (fun x => ∀ i ∈ P, (2 ^ M + x).testBit i = val i)).card =
        if M ∈ P ∧ val M = false then 0 else ((range (2 ^ M)).filter (fun x => ∀ i ∈ P.erase M, x.testBit i = val i)).card := by
      split_ifs with hc
      · rw [card_eq_zero, filter_eq_empty_iff]
        intro x hx h
        have := ((hhigh x hx).1 h).2 hc.1
        rw [hc.2] at this; exact absurd this (by decide)
      · congr 1; apply filter_congr; intro x hx
        rw [hhigh x hx]
        constructor
        · exact fun h => h.1
        · intro h; refine ⟨h, fun hM => ?_⟩
          cases hv : val M
          · exact absurd ⟨hM, hv⟩ hc
          · rfl
    rw [e1, e2, ihE]
    by_cases hM : M ∈ P
    · have hc : 1 ≤ P.card := card_pos.2 ⟨M, hM⟩
      rw [card_erase_of_mem hM]
      cases hv : val M
      · simp only [hM, true_and, Bool.false_eq_true, if_false, if_true]
        rw [show M + 1 - P.card = M - (P.card - 1) by omega]; simp
      · simp only [hM, true_and, if_true, Bool.true_eq_false, if_false]
        rw [show M + 1 - P.card = M - (P.card - 1) by omega]; simp
    · rw [erase_eq_of_notMem hM]
      have hc : P.card ≤ M := by
        have : P ⊆ range M := by
          intro i hi; have := mem_range.1 (hP hi)
          have : i ≠ M := fun h => hM (h ▸ hi)
          exact mem_range.2 (by omega)
        simpa using card_le_card this
      simp only [hM, false_and, if_false]
      rw [show M + 1 - P.card = (M - P.card) + 1 by omega, pow_succ]; ring

end E5.Transfer

namespace E5.Transfer

open Finset

/-- **Named input (prescribed binary digits; Bourgain 2015, Swaenepoel 2020):** `c` is an admissible
proportion: uniformly over `M`-bit cylinders `C` with digit `0` and the top digit `M − 1` prescribed equal
to `1` and at most `cM` prescribed digits in all, `C` contains `(1 + o(1))·2|C|/log 2^M` primes. -/
def PrescribedDigits (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ (P : Finset ℕ) (val : ℕ → Bool),
    P ⊆ range M → 0 ∈ P → M - 1 ∈ P → val 0 = true → val (M - 1) = true → (P.card : ℝ) ≤ c * M →
      |(((cyl M P val).filter Nat.Prime).card : ℝ) - 2 * (cyl M P val).card / (M * Real.log 2)| ≤
        ε * (2 * (cyl M P val).card / (M * Real.log 2))

/-- the number of maximal runs of `T ⊆ [1, ∞)` -/
def runs (T : Finset ℕ) : ℕ := (T.filter (fun s => s - 1 ∉ T)).card

/-- the prescribed positions of the cylinder and their values -/
def posP (L : ℕ) (T : Finset ℕ) : Finset ℕ := insert 0 (insert (L - 2) (T ∪ helpers T))

def valP (n L : ℕ) (T : Finset ℕ) (v : ℕ → Bool) (i : ℕ) : Bool :=
  if i = 0 ∨ i = L - 2 then true else if i ∈ T then pT n T v i else !(n.testBit i)

lemma helpers_props (L : ℕ) (T : Finset ℕ) (hT : T ⊆ Icc 1 (L - 3)) :
    ∀ h ∈ helpers T, 1 ≤ h ∧ h + 3 ≤ L ∧ h ∉ T := by
  intro h hh
  simp only [helpers, mem_image, mem_filter] at hh
  obtain ⟨s, ⟨hs, h2, hs1⟩, rfl⟩ := hh
  have := mem_Icc.1 (hT hs)
  exact ⟨by omega, by omega, hs1⟩

lemma helpers_card (T : Finset ℕ) : (helpers T).card ≤ runs T := by
  unfold helpers runs
  refine card_image_le.trans (card_le_card ?_)
  intro s hs; simp only [mem_filter] at hs ⊢; exact ⟨hs.1, hs.2.2⟩

lemma posP_card (L : ℕ) (T : Finset ℕ) : (posP L T).card ≤ T.card + runs T + 2 := by
  unfold posP
  refine (card_insert_le _ _).trans ?_
  have := card_insert_le (L - 2) (T ∪ helpers T)
  have := card_union_le T (helpers T)
  have := helpers_card T
  omega

/-- **Theorem 6.10, main part.** Let `c` be admissible for prescribed binary digits. For every `ε > 0`
and all large `L`: for `2^{L−1} ≤ n < 2^L`, `T ⊆ [1, L−3]` with `ρ` maximal runs and
`|T| + ρ + 2 ≤ c(L−1)`, and any values `v`, at least `(1−ε)·2^{L−1−|T|−ρ−2}·2/log 2^{L−1}` primes
`p ∈ [2^{L−2}, 2^{L−1})` have `(n − p)_i = v_i` for all `i ∈ T`. -/
theorem transfer (c : ℝ) (hc : PrescribedDigits c) (ε : ℝ) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ n : ℕ, 2 ^ (L - 1) ≤ n → n < 2 ^ L → ∀ (T : Finset ℕ) (v : ℕ → Bool),
      T ⊆ Icc 1 (L - 3) → ((T.card + runs T + 2 : ℕ) : ℝ) ≤ c * (L - 1 : ℕ) →
        (1 - ε) * (2 * 2 ^ (L - 1 - (T.card + runs T + 2)) / ((L - 1 : ℕ) * Real.log 2)) ≤
          (((Ico (2 ^ (L - 2)) (2 ^ (L - 1))).filter
            (fun p => p.Prime ∧ ∀ i ∈ T, (n - p).testBit i = v i)).card : ℝ) := by
  obtain ⟨M₀, hM₀⟩ := hc ε hε
  refine ⟨max (M₀ + 1) 5, fun L hL n hn1 hn2 T v hT hcT => ?_⟩
  have hL5 : 5 ≤ L := le_trans (le_max_right _ _) hL
  have hLM : M₀ ≤ L - 1 := by have := le_trans (le_max_left _ _) hL; omega
  set M := L - 1
  set P := posP L T
  set val := valP n L T v
  have hTi : ∀ i ∈ T, 1 ≤ i ∧ i + 3 ≤ L := fun i hi => by have := mem_Icc.1 (hT hi); omega
  have hH := helpers_props L T hT
  have hPsub : P ⊆ range M := by
    intro i hi
    simp only [P, posP, mem_insert, mem_union] at hi
    rcases hi with rfl | rfl | hi | hi
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by omega)
    · exact mem_range.2 (by have := hTi i hi; omega)
    · exact mem_range.2 (by have := hH i hi; omega)
  have hP0 : 0 ∈ P := mem_insert_self _ _
  have hPM : M - 1 ∈ P := by
    simp only [P, posP, mem_insert]; right; left; omega
  have hv0 : val 0 = true := by simp [val, valP]
  have hvM : val (M - 1) = true := by
    simp only [val, valP]; rw [if_pos (Or.inr (by omega))]
  have hPc : ((P.card : ℕ) : ℝ) ≤ c * M := by
    have := posP_card L T
    have h1 : ((P.card : ℕ) : ℝ) ≤ ((T.card + runs T + 2 : ℕ) : ℝ) := by exact_mod_cast this
    exact h1.trans hcT
  have hcount := hM₀ M hLM P val hPsub hP0 hPM hv0 hvM hPc
  -- the cylinder primes have the pattern
  have hsub : (cyl M P val).filter Nat.Prime ⊆ (Ico (2 ^ (L - 2)) (2 ^ (L - 1))).filter
      (fun p => p.Prime ∧ ∀ i ∈ T, (n - p).testBit i = v i) := by
    intro x hx
    simp only [cyl, mem_filter, mem_range] at hx
    obtain ⟨⟨hxM, hxP⟩, hxp⟩ := hx
    have hcyl : InCyl n T v L x := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hxP 0 hP0, hv0]
      · have := hxP (L - 2) (by simp [P, posP])
        rw [this]; simp [val, valP]
      · intro i hi
        have := hxP i (by simp only [P, posP, mem_insert, mem_union]; right; right; left; exact hi)
        rw [this]; simp only [val, valP]
        have := hTi i hi
        rw [if_neg (by omega), if_pos hi]
      · intro h hh
        have := hxP h (by simp only [P, posP, mem_insert, mem_union]; right; right; right; exact hh)
        rw [this]; simp only [val, valP]
        have := hH h hh
        rw [if_neg (by omega), if_neg this.2.2]
    have htop : 2 ^ (L - 2) ≤ x := Nat.ge_two_pow_of_testBit hcyl.2.1
    have hxn : x ≤ n := by
      have : x < 2 ^ (L - 1) := hxM
      omega
    simp only [mem_filter, mem_Ico]
    exact ⟨⟨htop, hxM⟩, hxp, digits_forced n T v L x (fun i hi => (hTi i hi).1) hcyl hxn⟩
  have hcard := card_cyl M P val hPsub
  have hmono : (2 : ℝ) ^ (L - 1 - (T.card + runs T + 2)) ≤ (cyl M P val).card := by
    rw [hcard]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_left (posP_card L T) _)
  have hlow : (1 - ε) * (2 * (cyl M P val).card / (M * Real.log 2)) ≤
      (((cyl M P val).filter Nat.Prime).card : ℝ) := by
    have := (abs_le.1 hcount).1; linarith
  have hMpos : (0 : ℝ) < M * Real.log 2 := by
    have : (0 : ℝ) < M := by have : 1 ≤ M := by omega
                             exact_mod_cast this
    positivity
  have hsubc : (((cyl M P val).filter Nat.Prime).card : ℝ) ≤ (((Ico (2 ^ (L - 2)) (2 ^ (L - 1))).filter
      (fun p => p.Prime ∧ ∀ i ∈ T, (n - p).testBit i = v i)).card : ℝ) := by exact_mod_cast card_le_card hsub
  rcases le_or_gt ε 1 with hε1 | hε1
  · refine le_trans ?_ (hlow.trans hsubc)
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply div_le_div_of_nonneg_right _ hMpos.le
    linarith
  · have h0 : (1 - ε) * (2 * 2 ^ (L - 1 - (T.card + runs T + 2)) / ((L - 1 : ℕ) * Real.log 2)) ≤ 0 := by
      apply mul_nonpos_of_nonpos_of_nonneg (by linarith); positivity
    exact h0.trans (by positivity)

end E5.Transfer
