import Mathlib
import E2.Weight
import E2.Borrow
import E2.Transfer
import E2.Equiv

/-!
# Paper v22, Proposition 3.9 (i) `prop:equiv-local` (separated primes), explicit form

`separated`: assume every `x ≥ N₀` is represented at budget `h`. Let `B = 2^e`, `q = ⌊n/B⌋` with
`2^{m+1} ≤ q < 2^{m+2}` and `N₀ + 2^m B ≤ n`. Then there is a set `P` of primes `p ≤ n`, pairwise at
least `B` apart, with `wt(n − p) ≤ h + d`, and `C(m, d) ≤ 4·W·|P|` where
`W = #{x < 2^{m+2} : wt x ≤ h}`. (Proof as in the paper: apply the hypothesis to `n − Ba` for the
`C(m,d)` integers `a < 2^m` of weight `d`; a prime in `[jB, (j+1)B)` serves at most `2W` of them; keep
every other occupied interval.) With `W ≤ (h+1)(m+2)^h` and `m ≍ log n` this is the paper's
`≫ (log n)^{d−h}`. Kernel proofs.
-/
namespace Erdos10.E2.Local

open Erdos10.E2.Weight Erdos10.E2.Borrow Erdos10.E2.Equiv Finset

theorem wt_sum_pow_eq (S : Finset ℕ) : wt (∑ i ∈ S, 2 ^ i) = S.card := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm (2 ^ a),
      show ∑ i ∈ s, 2 ^ i + 2 ^ a = ∑ i ∈ s, 2 ^ i + 2 ^ a * 1 by ring,
      wt_add_shift a _ 1 (sum_pow_lt_of_lt s a hlt), ih]
    simp [wt]

/-- The `C(m, d)` integers `a < 2^m` of weight `d`. -/
def wtSet (m d : ℕ) : Finset ℕ := (powersetCard d (range m)).image (fun S => ∑ i ∈ S, 2 ^ i)

theorem wtSet_card (m d : ℕ) : (wtSet m d).card = m.choose d := by
  unfold wtSet
  rw [card_image_of_injOn, card_powersetCard, card_range]
  intro S _ S' _ h
  ext x
  have := congrArg (fun y => y.testBit x) h
  simp only [testBit_sum_pow, decide_eq_decide] at this
  exact this

theorem wtSet_mem (m d a : ℕ) (ha : a ∈ wtSet m d) : a < 2 ^ m ∧ wt a = d := by
  unfold wtSet at ha
  rw [mem_image] at ha
  obtain ⟨S, hS, rfl⟩ := ha
  rw [mem_powersetCard] at hS
  exact ⟨sum_pow_lt_of_lt S m (fun i hi => mem_range.mp (hS.1 hi)), by rw [wt_sum_pow_eq, hS.2]⟩

/-- The digit step: if `n = qB + ρ`, `p = jB + σ` (`ρ, σ < B`) and `t = n − Ba − p`, then
`a = q − j − ⌊t/B⌋` or `a = q − j − ⌊t/B⌋ − 1`. -/
theorem digit_step (B n a p q j : ℕ) (hB : 0 < B) (hq : q = n / B) (hj : j = p / B)
    (hle : B * a + p ≤ n) :
    (a : ℤ) = q - j - ((n - B * a - p) / B : ℕ) ∨ (a : ℤ) = q - j - ((n - B * a - p) / B : ℕ) - 1 := by
  set t := n - B * a - p
  set x := t / B
  have h1 : x * B ≤ t := Nat.div_mul_le_self t B
  have h2 : t < (x + 1) * B := by
    rw [add_mul, one_mul]; exact Nat.lt_div_mul_add hB
  have hn : n = q * B + n % B := by rw [hq]; exact (Nat.div_add_mod' n B).symm
  have hp : p = j * B + p % B := by rw [hj]; exact (Nat.div_add_mod' p B).symm
  have hρ := Nat.mod_lt n hB
  have hσ := Nat.mod_lt p hB
  have ht : (t : ℤ) = n - B * a - p := by simp only [t]; push_cast [Nat.sub_sub, Nat.cast_sub hle]; ring
  -- `(q − a − j − x) B = t − xB − ρ + σ ∈ (−B, 2B)`
  have key : ((q : ℤ) - a - j - x) * B = (t - x * B) - (n % B : ℕ) + (p % B : ℕ) := by
    have e1 : (n : ℤ) = q * B + (n % B : ℕ) := by exact_mod_cast hn
    have e2 : (p : ℤ) = j * B + (p % B : ℕ) := by exact_mod_cast hp
    rw [ht, e1, e2]; ring
  have hlo : -(B : ℤ) < ((q : ℤ) - a - j - x) * B := by
    rw [key]; have : ((x * B : ℕ) : ℤ) ≤ t := by exact_mod_cast h1
    push_cast at this; have : ((n % B : ℕ) : ℤ) < B := by exact_mod_cast hρ
    have : (0 : ℤ) ≤ (p % B : ℕ) := by positivity
    linarith
  have hhi : ((q : ℤ) - a - j - x) * B < 2 * B := by
    rw [key]; have : (t : ℤ) < ((x + 1) * B : ℕ) := by exact_mod_cast h2
    push_cast at this; have : ((p % B : ℕ) : ℤ) < B := by exact_mod_cast hσ
    have : (0 : ℤ) ≤ (n % B : ℕ) := by positivity
    linarith
  have hBz : (0 : ℤ) < B := by exact_mod_cast hB
  have hk1 : -1 < (q : ℤ) - a - j - x := by
    by_contra hc; push Not at hc; nlinarith
  have hk2 : (q : ℤ) - a - j - x < 2 := by
    by_contra hc; push Not at hc; nlinarith
  have : (q : ℤ) - a - j - x = 0 ∨ (q : ℤ) - a - j - x = 1 := by omega
  rcases this with h | h
  · left; linarith
  · right; linarith

/-- **Proposition 3.9 (i), explicit form.** -/
theorem separated (h d N0 e m n : ℕ) (H : ∀ x ≥ N0, R h x)
    (hq2 : n / 2 ^ e < 2 ^ (m + 2)) (hN : N0 + 2 ^ m * 2 ^ e ≤ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ n ∧ wt (n - p) ≤ h + d) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p < p' → p + 2 ^ e ≤ p') ∧
      m.choose d ≤ 4 * ((range (2 ^ (m + 2))).filter (fun x => wt x ≤ h)).card * P.card := by
  set B := 2 ^ e with hBdef
  have hB : 0 < B := by positivity
  set q := n / B with hqdef
  set A := wtSet m d
  set X := (range (2 ^ (m + 2))).filter (fun x => wt x ≤ h)
  -- representations of `n − Ba`
  have hchoice : ∀ a ∈ A, ∃ p, p ≤ n - B * a ∧ p.Prime ∧ wt (n - B * a - p) ≤ h := by
    intro a ha
    have := (wtSet_mem m d a ha).1
    have hBa : B * a ≤ 2 ^ m * B := by rw [mul_comm]; exact Nat.mul_le_mul_right _ this.le
    exact H (n - B * a) (by omega)
  choose! pa hpa using hchoice
  set jf : ℕ → ℕ := fun a => pa a / B
  set xf : ℕ → ℕ := fun a => (n - B * a - pa a) / B
  have hBa_le : ∀ a ∈ A, B * a + pa a ≤ n := by
    intro a ha
    have := (hpa a ha).1
    have h2 := (wtSet_mem m d a ha).1
    have : B * a ≤ 2 ^ m * B := by rw [mul_comm]; exact Nat.mul_le_mul_right _ h2.le
    omega
  -- fibers over intervals have at most `2W` elements
  have hfiber : ∀ j0 ∈ A.image jf, (A.filter (fun a => jf a = j0)).card ≤ 2 * X.card := by
    intro j0 _
    set F := A.filter (fun a => jf a = j0)
    have himg : F.image xf ⊆ X := by
      intro x hx
      rw [mem_image] at hx
      obtain ⟨a, haF, rfl⟩ := hx
      rw [mem_filter] at haF
      simp only [X, mem_filter, mem_range]
      refine ⟨?_, le_trans (wt_div_pow_le _ e) (hpa a haF.1).2.2⟩
      show (n - B * a - pa a) / B < 2 ^ (m + 2)
      have : (n - B * a - pa a) / B ≤ n / B := Nat.div_le_div_right (by omega)
      omega
    have hsmall : ∀ x ∈ F.image xf, (F.filter (fun a => xf a = x)).card ≤ 2 := by
      intro x _
      have hsub : F.filter (fun a => xf a = x) ⊆
          ({(q - j0 - x : ℤ).toNat, (q - j0 - x - 1 : ℤ).toNat} : Finset ℕ) := by
        intro a ha
        simp only [F, mem_filter] at ha
        obtain ⟨⟨haA, hj⟩, hx⟩ := ha
        have := digit_step B n a (pa a) q (jf a) hB rfl rfl (hBa_le a haA)
        simp only [xf] at hx
        rw [hx, hj] at this
        simp only [mem_insert, mem_singleton]
        rcases this with h1 | h1
        · left; omega
        · right; omega
      exact le_trans (card_le_card hsub) (card_insert_le _ _)
    calc F.card ≤ 2 * (F.image xf).card := card_le_mul_card_image F 2 hsmall
      _ ≤ 2 * X.card := Nat.mul_le_mul_left _ (card_le_card himg)
  set J := A.image jf
  have hAJ : A.card ≤ 2 * X.card * J.card := card_le_mul_card_image A _ hfiber
  -- keep the even or the odd intervals
  set Je := J.filter (fun j => j % 2 = 0)
  set Jo := J.filter (fun j => ¬ j % 2 = 0)
  have hsplit : Je.card + Jo.card = J.card := card_filter_add_card_filter_not _
  obtain ⟨J', hJ'J, hJ'card, hJ'par⟩ : ∃ J' ⊆ J, J.card ≤ 2 * J'.card ∧
      ∀ j ∈ J', ∀ j' ∈ J', j < j' → j + 2 ≤ j' := by
    by_cases hc : Jo.card ≤ Je.card
    · refine ⟨Je, filter_subset _ _, by omega, ?_⟩
      intro j hj j' hj' hlt
      simp only [Je, mem_filter] at hj hj'
      omega
    · refine ⟨Jo, filter_subset _ _, by omega, ?_⟩
      intro j hj j' hj' hlt
      simp only [Jo, mem_filter] at hj hj'
      omega
  -- one prime per kept interval
  have hrep : ∀ j ∈ J', ∃ a ∈ A, jf a = j := by
    intro j hj
    have := hJ'J hj
    rw [mem_image] at this
    exact this
  choose! rep hrepA hrepj using hrep
  set P := J'.image (fun j => pa (rep j))
  have hinterval : ∀ j ∈ J', j * B ≤ pa (rep j) ∧ pa (rep j) < (j + 1) * B := by
    intro j hj
    have h1 : pa (rep j) / B = j := hrepj j hj
    constructor
    · have := Nat.div_mul_le_self (pa (rep j)) B
      rw [h1] at this; exact this
    · have := Nat.lt_div_mul_add (a := pa (rep j)) hB
      rw [h1] at this; rw [add_mul, one_mul]; exact this
  have hPcard : P.card = J'.card := by
    apply card_image_of_injOn
    intro j hj j' hj' hjj
    simp only at hjj
    have := hrepj j hj
    have := hrepj j' hj'
    simp only [jf] at *
    rw [← hrepj j hj, ← hrepj j' hj']
    simp only [jf, hjj]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro p hp
    rw [mem_image] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    set a := rep j
    have haA := hrepA j hj
    obtain ⟨hple, hpr, hwt⟩ := hpa a haA
    refine ⟨hpr, by omega, ?_⟩
    have hle := hBa_le a haA
    have : n - pa a = (n - B * a - pa a) + B * a := by omega
    rw [this]
    have h1 := wt_add_le (n - B * a - pa a) (B * a)
    have h2 : wt (B * a) = d := by rw [hBdef, wt_mul_pow]; exact (wtSet_mem m d a haA).2
    omega
  · intro p hp p' hp' hlt
    rw [mem_image] at hp hp'
    obtain ⟨j, hj, rfl⟩ := hp
    obtain ⟨j', hj', rfl⟩ := hp'
    have hi := hinterval j hj
    have hi' := hinterval j' hj'
    have hjj : j < j' := by
      by_contra hc
      push Not at hc
      have : (j' + 1) * B ≤ j * B ∨ j' = j := by
        rcases Nat.lt_or_ge j' j with h | h
        · left; exact Nat.mul_le_mul_right _ (by omega)
        · right; omega
      rcases this with h | h
      · nlinarith
      · subst h; omega
    have h2 := hJ'par j hj j' hj' hjj
    have : (j + 2) * B ≤ j' * B := Nat.mul_le_mul_right _ h2
    nlinarith
  · rw [hPcard, ← wtSet_card m d]
    calc A.card ≤ 2 * X.card * J.card := hAJ
      _ ≤ 2 * X.card * (2 * J'.card) := Nat.mul_le_mul_left _ hJ'card
      _ = 4 * X.card * J'.card := by ring

/-! ## The count `≫ m^{d−h}` -/

theorem card_wt_eq_le (M i : ℕ) : ((range (2 ^ M)).filter (fun x => wt x = i)).card ≤ M.choose i := by
  suffices hs : ((range (2 ^ M)).filter (fun x => wt x = i)).card ≤ (powersetCard i (range M)).card by
    rwa [card_powersetCard, card_range] at hs
  apply card_le_card_of_injOn (fun x => (range M).filter (fun j => x.testBit j))
  · intro x hx
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨filter_subset _ _, ?_⟩
    have h1 := wt_eq_sum_bits M x hx.1
    have h2 : (((range M).filter (fun j => x.testBit j)).card : ℤ) = ∑ j ∈ range M, bt x j := by
      unfold bt; rw [card_filter]; push_cast; rfl
    show ((range M).filter (fun j => x.testBit j)).card = i
    omega
  · intro x hx y hy hxy
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hx hy
    apply eq_of_bits hx.1 hy.1
    intro j hj
    have := congrArg (fun S => j ∈ S) hxy
    simp only [mem_filter, mem_range, hj, true_and, eq_iff_iff] at this
    cases h1 : x.testBit j <;> cases h2 : y.testBit j <;> simp_all

theorem W_le (M h : ℕ) (hM : 1 ≤ M) :
    ((range (2 ^ M)).filter (fun x => wt x ≤ h)).card ≤ (h + 1) * M ^ h := by
  have hsub : (range (2 ^ M)).filter (fun x => wt x ≤ h) ⊆
      (range (h + 1)).biUnion (fun i => (range (2 ^ M)).filter (fun x => wt x = i)) := by
    intro x hx
    simp only [mem_filter, mem_range] at hx
    simp only [mem_biUnion, mem_range, mem_filter]
    exact ⟨wt x, by omega, hx.1, rfl⟩
  calc ((range (2 ^ M)).filter (fun x => wt x ≤ h)).card
      ≤ ((range (h + 1)).biUnion (fun i => (range (2 ^ M)).filter (fun x => wt x = i))).card :=
        card_le_card hsub
    _ ≤ ∑ i ∈ range (h + 1), ((range (2 ^ M)).filter (fun x => wt x = i)).card := card_biUnion_le
    _ ≤ ∑ i ∈ range (h + 1), M ^ h := by
        apply sum_le_sum
        intro i hi
        exact le_trans (card_wt_eq_le M i) (le_trans (Nat.choose_le_pow M i)
          (Nat.pow_le_pow_right hM (by have := mem_range.mp hi; omega)))
    _ = (h + 1) * M ^ h := by rw [sum_const, card_range, smul_eq_mul]

/-- **Proposition 3.9 (i), count.** Under the hypotheses of `separated`, the set `P` has
`|P| ≥ (m + 1 − d)^d / (4 · d! · (h+1) · (m+2)^h)`, which is `≫_{h,d} m^{d−h}`; with
`B = 2^{⌈η log₂ n⌉}` and `q = ⌊n/B⌋ ∈ [2^{m+1}, 2^{m+2})` one has `m ≥ (1−η) log₂ n − 4`, giving the
paper's `≫_{h,d,η} (log n)^{d−h}`. -/
theorem separated_count (h d N0 e m n : ℕ) (H : ∀ x ≥ N0, R h x)
    (hq2 : n / 2 ^ e < 2 ^ (m + 2)) (hN : N0 + 2 ^ m * 2 ^ e ≤ n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≤ n ∧ wt (n - p) ≤ h + d) ∧
      (∀ p ∈ P, ∀ p' ∈ P, p < p' → p + 2 ^ e ≤ p') ∧
      ((m + 1 - d : ℕ) : ℝ) ^ d / (4 * d.factorial * (h + 1) * (m + 2) ^ h) ≤ P.card := by
  obtain ⟨P, h1, h2, h3⟩ := separated h d N0 e m n H hq2 hN
  refine ⟨P, h1, h2, ?_⟩
  have hW := W_le (m + 2) h (by omega)
  have hc := Nat.pow_le_choose (α := ℝ) d m
  have h3' : (m.choose d : ℝ) ≤ 4 * ((h + 1) * (m + 2) ^ h : ℕ) * P.card := by
    have : (m.choose d : ℝ) ≤ (4 * ((range (2 ^ (m + 2))).filter (fun x => wt x ≤ h)).card * P.card : ℕ) := by
      exact_mod_cast h3
    calc (m.choose d : ℝ) ≤ _ := this
      _ ≤ 4 * ((h + 1) * (m + 2) ^ h : ℕ) * P.card := by
        push_cast
        have : ((((range (2 ^ (m + 2))).filter (fun x => wt x ≤ h)).card : ℕ) : ℝ) ≤
            ((h + 1) * (m + 2) ^ h : ℕ) := by exact_mod_cast hW
        push_cast at this
        have hP : (0 : ℝ) ≤ P.card := by positivity
        nlinarith
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have hden : (0 : ℝ) < 4 * d.factorial * (h + 1) * (m + 2) ^ h := by positivity
  rw [div_le_iff₀ hden]
  have hc' : ((m + 1 - d : ℕ) : ℝ) ^ d ≤ (m.choose d : ℝ) * d.factorial := by
    rwa [div_le_iff₀ hfac] at hc
  push_cast at h3'
  calc ((m + 1 - d : ℕ) : ℝ) ^ d ≤ (m.choose d : ℝ) * d.factorial := hc'
    _ ≤ 4 * ((h + 1) * (m + 2) ^ h) * P.card * d.factorial :=
        mul_le_mul_of_nonneg_right h3' hfac.le
    _ = P.card * (4 * d.factorial * (h + 1) * (m + 2) ^ h) := by ring

/-- With `B = 2^e`, `e = ⌈η log₂ n⌉`, `q = ⌊n/B⌋ ≥ 2` and `m = ⌊log₂ q⌋ − 1` (so
`2^{m+1} ≤ q < 2^{m+2}`): `m > (1 − η) log₂ n − 3`. Hence `m^{d−h} ≫ (log n)^{d−h}`. -/
theorem m_lower (n : ℕ) (η : ℝ) (hη : 0 ≤ η) (hn : 1 ≤ n)
    (hq : 2 ≤ n / 2 ^ ⌈η * Real.logb 2 n⌉₊) :
    (1 - η) * Real.logb 2 n - 3 < ((Nat.log 2 (n / 2 ^ ⌈η * Real.logb 2 n⌉₊) - 1 : ℕ) : ℝ) := by
  set e := ⌈η * Real.logb 2 n⌉₊
  set q := n / 2 ^ e
  set L := Nat.log 2 q
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have he : (e : ℝ) < η * Real.logb 2 n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL1 : 1 ≤ L := by
    have : 2 ^ 1 ≤ q := by simpa using hq
    exact Nat.le_log_of_pow_le (by norm_num) this
  have hqlt : q < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have hnq : n < (q + 1) * 2 ^ e := by
    have := Nat.lt_div_mul_add (a := n) (show 0 < 2 ^ e by positivity)
    simp only [q]; rw [add_mul, one_mul]; exact this
  have hn2 : n < 2 ^ (L + 1 + e) := by
    have : (q + 1) * 2 ^ e ≤ 2 ^ (L + 1) * 2 ^ e := Nat.mul_le_mul_right _ hqlt
    rw [pow_add]; omega
  have hlt : Real.logb 2 n < (L + 1 + e : ℕ) := by
    have h1 : (n : ℝ) < ((2 ^ (L + 1 + e) : ℕ) : ℝ) := by exact_mod_cast hn2
    have := Real.logb_lt_logb (b := 2) (by norm_num) hnr h1
    rwa [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
      mul_one] at this
  push_cast at hlt ⊢
  rw [Nat.cast_sub hL1]
  push_cast
  nlinarith

end Erdos10.E2.Local
