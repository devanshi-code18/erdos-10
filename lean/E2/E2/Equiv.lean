import Mathlib
import E2.Weight
import E2.Borrow
import E2.Transfer

/-!
# Paper v22, §3: Theorem 3.8 `thm:equiv-comparable` and Proposition 3.9 (ii) `prop:equiv-local`

* `local_pattern` (Proposition 3.9 (ii)): if `n` fails at budget `h + d`, then for `a < b` with
  `2^b ≤ n/2` the `C(b−a, d)` integers `n − s` (`s` a sum of `d` distinct powers with exponents in
  `[a, b)`) are distinct, lie in `[n − 2^b, n]`, are `≡ n (mod 2^a)`, and all fail at budget `h`.
* `comparable` (Theorem 3.8): if every large `n` is represented at budget `h`, then every large `n`
  is represented at budget `h + 1` with a prime `p > 2^{−L−1} n`, `L = (h+1)(h+2) + h`;
  `comparable_iff`: the comparable-prime criterion.
Kernel proofs.
-/
namespace Erdos10.E2.Equiv

open Erdos10.E2.Weight Erdos10.E2.Borrow Finset

/-! ## Weight lemmas -/

theorem wt_add_shift (e a b : ℕ) (ha : a < 2 ^ e) : wt (a + 2 ^ e * b) = wt a + wt b := by
  induction e generalizing a with
  | zero => have : a = 0 := by simpa using ha
            subst this; simp
  | succ e ih =>
    rw [wt_eq (a + 2 ^ (e + 1) * b), wt_eq a]
    have hM : 2 ^ (e + 1) * b = 2 * (2 ^ e * b) := by ring
    have h1 : (a + 2 ^ (e + 1) * b) % 2 = a % 2 := by rw [hM]; omega
    have h2 : (a + 2 ^ (e + 1) * b) / 2 = a / 2 + 2 ^ e * b := by rw [hM]; omega
    rw [h1, h2, ih (a / 2) (by rw [pow_succ] at ha; omega)]
    ring

theorem wt_div_pow_le (t e : ℕ) : wt (t / 2 ^ e) ≤ wt t := by
  have h := wt_add_shift e (t % 2 ^ e) (t / 2 ^ e) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at h
  omega

theorem wt_mod_pow_le (t e : ℕ) : wt (t % 2 ^ e) ≤ wt t := by
  have h := wt_add_shift e (t % 2 ^ e) (t / 2 ^ e) (Nat.mod_lt _ (by positivity))
  rw [Nat.mod_add_div] at h
  omega

theorem wt_pow_sub_one (k : ℕ) : wt (2 ^ k - 1) = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 2 ^ (k + 1) - 1 = 2 * (2 ^ k - 1) + 1 := by
      rw [pow_succ]; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
    rw [this, wt_double_add_one, ih]

theorem wt_mul_pow (e m : ℕ) : wt (2 ^ e * m) = wt m := by
  have := wt_add_shift e 0 m (by positivity)
  simpa using this

theorem wt_le_wt_pred_add_one (x : ℕ) : wt x ≤ wt (x - 1) + 1 := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  · have := wt_add_le (x - 1) 1
    rw [Nat.sub_add_cancel hx] at this
    have h1 : wt 1 = 1 := by simp [wt]
    omega

/-- Lemma `lem:equiv-sub`: subtracting `s` keeps failure, at a budget lowered by `wt s`. -/
theorem fails_after_sub (h n s : ℕ) (hs : s ≤ n) (hfail : ¬ R (h + wt s) n) : ¬ R h (n - s) := by
  rintro ⟨p, hp, hpr, hw⟩
  apply hfail
  refine ⟨p, by omega, hpr, ?_⟩
  have : n - p = (n - s - p) + s := by omega
  rw [this]
  have := wt_add_le (n - s - p) s
  omega

/-! ## Proposition 3.9 (ii) -/

/-- **Proposition 3.9 (ii).** -/
theorem local_pattern (h d n a b : ℕ) (hfail : ¬ R (h + d) n) (_hab : a < b) (hb : 2 * 2 ^ b ≤ n) :
    let fam := (powersetCard d (Ico a b)).image (fun S => n - ∑ i ∈ S, 2 ^ i)
    fam.card = (b - a).choose d ∧
    ∀ x ∈ fam, n - 2 ^ b ≤ x ∧ x ≤ n ∧ x % 2 ^ a = n % 2 ^ a ∧ ¬ R h x := by
  intro fam
  have hs_lt : ∀ S ∈ powersetCard d (Ico a b), ∑ i ∈ S, 2 ^ i < 2 ^ b := by
    intro S hS
    rw [mem_powersetCard] at hS
    exact sum_pow_lt_of_lt S b (fun i hi => (mem_Ico.mp (hS.1 hi)).2)
  refine ⟨?_, ?_⟩
  · rw [card_image_of_injOn, card_powersetCard, Nat.card_Ico]
    intro S hS S' hS' heq
    simp only at heq
    have h1 := hs_lt S hS
    have h2 := hs_lt S' hS'
    have hsum : ∑ i ∈ S, 2 ^ i = ∑ i ∈ S', 2 ^ i := by omega
    ext x
    have := congrArg (fun m => m.testBit x) hsum
    simp only [testBit_sum_pow, decide_eq_decide] at this
    exact this
  · intro x hx
    rw [mem_image] at hx
    obtain ⟨S, hS, rfl⟩ := hx
    have hlt := hs_lt S hS
    rw [mem_powersetCard] at hS
    have hdvd : 2 ^ a ∣ ∑ i ∈ S, 2 ^ i := by
      apply Finset.dvd_sum
      intro i hi
      exact pow_dvd_pow 2 (mem_Ico.mp (hS.1 hi)).1
    refine ⟨by omega, by omega, ?_, ?_⟩
    · obtain ⟨c, hc⟩ := hdvd
      have : n = (n - ∑ i ∈ S, 2 ^ i) + 2 ^ a * c := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mul_mod_self_left]
    · apply fails_after_sub h n _ (by omega)
      intro hR
      apply hfail
      obtain ⟨p, hp, hpr, hw⟩ := hR
      have hws : wt (∑ i ∈ S, 2 ^ i) ≤ d := by
        have := Erdos10.E2.Transfer.wt_sum_pow_le S
        omega
      exact ⟨p, hp, hpr, by omega⟩

/-! ## Theorem 3.8 -/

/-- Some window `[k(h+2), (k+1)(h+2))`, `k ≤ h`, holds no one of `x` when `wt x ≤ h`. -/
theorem zero_window (h x : ℕ) (hx : x < 2 ^ ((h + 1) * (h + 2) + h)) (hw : wt x ≤ h) :
    ∃ k < h + 1, ∀ i ∈ Ico (k * (h + 2)) ((k + 1) * (h + 2)), x.testBit i = false := by
  set L := (h + 1) * (h + 2) + h
  by_contra hcon
  push Not at hcon
  set P := (range L).filter (fun i => x.testBit i = true)
  have hP : P.card ≤ h := by
    have h1 := wt_eq_sum_bits L x hx
    have h2 : (P.card : ℤ) = ∑ i ∈ range L, bt x i := by
      unfold bt; rw [Finset.card_filter]; push_cast; rfl
    omega
  set W := fun k => (Ico (k * (h + 2)) ((k + 1) * (h + 2))).filter (fun i => x.testBit i = true)
  have hsub : (range (h + 1)).biUnion W ⊆ P := by
    intro i hi
    simp only [Finset.mem_biUnion, Finset.mem_range, W, Finset.mem_filter, Finset.mem_Ico] at hi
    obtain ⟨k, hk, ⟨_, hi2⟩, hb⟩ := hi
    simp only [P, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, hb⟩
    have : (k + 1) * (h + 2) ≤ (h + 1) * (h + 2) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hdisj : ∀ k ∈ range (h + 1), ∀ k' ∈ range (h + 1), k ≠ k' → Disjoint (W k) (W k') := by
    intro k _ k' _ hkk'
    rw [Finset.disjoint_left]
    intro i hi hi'
    simp only [W, Finset.mem_filter, Finset.mem_Ico] at hi hi'
    rcases Nat.lt_or_gt_of_ne hkk' with hlt | hlt
    · have : (k + 1) * (h + 2) ≤ k' * (h + 2) := Nat.mul_le_mul_right _ hlt
      omega
    · have : (k' + 1) * (h + 2) ≤ k * (h + 2) := Nat.mul_le_mul_right _ hlt
      omega
  have hcard := Finset.card_biUnion hdisj
  have hge : ∀ k ∈ range (h + 1), 1 ≤ (W k).card := by
    intro k hk
    obtain ⟨i, hi, hb⟩ := hcon k (Finset.mem_range.mp hk)
    exact Finset.card_pos.mpr ⟨i, by simp only [W, Finset.mem_filter]; exact ⟨hi, by simpa using hb⟩⟩
  have h3 : h + 1 ≤ ∑ k ∈ range (h + 1), (W k).card := by
    have := Finset.sum_le_sum hge
    simpa using this
  have h4 := Finset.card_le_card hsub
  omega

/-- The choice of `a` in the proof of Theorem 3.8. -/
theorem choose_a (h q : ℕ) (hq1 : 2 ^ ((h + 1) * (h + 2) + h) ≤ q)
    (hq2 : q < 2 ^ ((h + 1) * (h + 2) + h + 1)) :
    ∃ a, (a = 0 ∨ ∃ j, j < (h + 1) * (h + 2) + h ∧ a = 2 ^ j) ∧ a + 1 ≤ q ∧
      h < wt (q - a) ∧ h < wt (q - a - 1) := by
  set L := (h + 1) * (h + 2) + h with hL
  by_cases hbig : h + 2 ≤ wt q
  · refine ⟨0, Or.inl rfl, ?_, by simpa using (by omega : h < wt q), ?_⟩
    · have : 1 ≤ 2 ^ L := Nat.one_le_two_pow; omega
    · have := wt_le_wt_pred_add_one q; simp; omega
  · -- `q = 2^L + q'` with `wt q' ≤ h`
    set q' := q % 2 ^ L
    have hqdiv : q / 2 ^ L = 1 := by
      have h1 : 1 ≤ q / 2 ^ L := (Nat.one_le_div_iff (by positivity)).mpr hq1
      have h2 : q / 2 ^ L < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ] at hq2; linarith)
      omega
    have hqq : q = q' + 2 ^ L * 1 := by rw [← hqdiv]; exact (Nat.mod_add_div q (2 ^ L)).symm
    have hq'lt : q' < 2 ^ L := Nat.mod_lt _ (by positivity)
    have hwq : wt q = wt q' + 1 := by
      rw [hqq, wt_add_shift L q' 1 hq'lt]; simp [wt]
    obtain ⟨k, hk, hzero⟩ := zero_window h q' hq'lt (by omega)
    set j := k * (h + 2)
    set E := j + (h + 2) with hE
    have hEL : E ≤ (h + 1) * (h + 2) := by
      have : (k + 1) * (h + 2) ≤ (h + 1) * (h + 2) := Nat.mul_le_mul_right _ (by omega)
      have : E = (k + 1) * (h + 2) := by rw [hE]; ring
      omega
    have hjL : j < L := by omega
    refine ⟨2 ^ j, Or.inr ⟨j, hjL, rfl⟩, ?_, ?_⟩
    · have : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hjL
      omega
    -- bits `j … E−1` of `q` vanish, so `q % 2^E = q % 2^j`
    set ρ := q % 2 ^ j
    have hρ : ρ < 2 ^ j := Nat.mod_lt _ (by positivity)
    have hqE : q % 2 ^ E = ρ := by
      have hlt1 : q % 2 ^ E < 2 ^ E := Nat.mod_lt _ (by positivity)
      have hlt2 : ρ < 2 ^ E := lt_of_lt_of_le hρ (Nat.pow_le_pow_right (by norm_num) (by omega))
      apply eq_of_bits hlt1 hlt2
      intro i hi
      rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
      by_cases hij : i < j
      · simp [hi, hij]
      · have hb : q'.testBit i = false := hzero i (Finset.mem_Ico.mpr ⟨by omega, by
            have : E = (k + 1) * (h + 2) := by rw [hE]; ring
            omega⟩)
        have : q.testBit i = q'.testBit i := by
          simp only [q']; rw [Nat.testBit_mod_two_pow]; simp; omega
        simp [hij, this, hb]
    set Q := q / 2 ^ E
    have hQ : 1 ≤ Q := (Nat.one_le_div_iff (by positivity)).mpr
      (le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) hq1)
    have hqQ : q = ρ + 2 ^ E * Q := by rw [← hqE]; exact (Nat.mod_add_div q (2 ^ E)).symm
    have hEj : 2 ^ E = 2 ^ j * 2 ^ (h + 2) := by rw [hE, pow_add]
    have hpowpos : 1 ≤ 2 ^ (h + 2) := Nat.one_le_two_pow
    have hsplit : q - 2 ^ j = (ρ + 2 ^ j * (2 ^ (h + 2) - 1)) + 2 ^ E * (Q - 1) := by
      have h1 : 2 ^ E * (Q - 1) + 2 ^ E = 2 ^ E * Q := by
        obtain ⟨Q', hQ'⟩ : ∃ Q', Q = Q' + 1 := ⟨Q - 1, by omega⟩
        rw [hQ', Nat.add_sub_cancel]; ring
      have h2 : 2 ^ j * (2 ^ (h + 2) - 1) + 2 ^ j = 2 ^ E := by
        rw [hEj, Nat.mul_sub, mul_one]
        have : 2 ^ j ≤ 2 ^ j * 2 ^ (h + 2) := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      omega
    have hlow : ρ + 2 ^ j * (2 ^ (h + 2) - 1) < 2 ^ E := by
      have h2 : 2 ^ j * (2 ^ (h + 2) - 1) + 2 ^ j = 2 ^ E := by
        rw [hEj, Nat.mul_sub, mul_one]
        have : 2 ^ j ≤ 2 ^ j * 2 ^ (h + 2) := Nat.le_mul_of_pos_right _ (by positivity)
        omega
      omega
    have hw1 : h + 2 ≤ wt (q - 2 ^ j) := by
      rw [hsplit, wt_add_shift E _ _ hlow, wt_add_shift j _ _ hρ, wt_pow_sub_one]
      omega
    have hw2 := wt_le_wt_pred_add_one (q - 2 ^ j)
    rw [show q - 2 ^ j - 1 = q - 2 ^ j - 1 from rfl]
    omega

/-- **Theorem 3.8 (comparable primes).** If every `n ≥ N₀` is represented at budget `h`, then every
large `n` is `p + t` with `p` prime, `n < 2^{L+1} p` and `wt t ≤ h + 1`, `L = (h+1)(h+2) + h`. -/
theorem comparable (h N0 : ℕ) (H : ∀ n ≥ N0, R h n) :
    ∃ N1, ∀ n ≥ N1, ∃ p, p ≤ n ∧ p.Prime ∧ n < 2 ^ ((h + 1) * (h + 2) + h + 1) * p ∧
      wt (n - p) ≤ h + 1 := by
  set L := (h + 1) * (h + 2) + h with hL
  have hL2 : 2 ≤ L := by nlinarith
  refine ⟨2 ^ (L + 1) * (N0 + 1), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by have : 0 < 2 ^ (L + 1) * (N0 + 1) := by positivity
                         omega
  set e := Nat.log 2 n
  have hlo : 2 ^ e ≤ n := Nat.pow_log_le_self 2 hn0
  have hhi : n < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have heL : L + 1 ≤ e := by
    by_contra hc
    have : 2 ^ (e + 1) ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (L + 1) ≤ 2 ^ (L + 1) * (N0 + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  set B := 2 ^ (e - L) with hB
  have hBpos : 0 < B := by positivity
  have heB : 2 ^ e = 2 ^ L * B := by rw [hB, ← pow_add]; congr 1; omega
  set q := n / B
  set ρ := n % B
  have hρ : ρ < B := Nat.mod_lt _ hBpos
  have hnq : n = q * B + ρ := by rw [mul_comm]; exact (Nat.div_add_mod n B).symm
  have hq1 : 2 ^ L ≤ q := by
    rw [Nat.le_div_iff_mul_le hBpos, ← heB]; exact hlo
  have hq2 : q < 2 ^ (L + 1) := by
    rw [Nat.div_lt_iff_lt_mul hBpos, pow_succ, mul_assoc, mul_comm 2 B, ← mul_assoc, ← heB,
      ← pow_succ]; exact hhi
  obtain ⟨a, ha, haq, hw1, hw2⟩ := choose_a h q hq1 hq2
  have haL : a ≤ 2 ^ (L - 1) := by
    rcases ha with rfl | ⟨j, hj, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBa : 2 * (B * a) ≤ n := by
    have h1 : 2 * 2 ^ (L - 1) = 2 ^ L := by rw [← pow_succ']; congr 1; omega
    have h2 : B * a ≤ B * 2 ^ (L - 1) := Nat.mul_le_mul_left _ haL
    have h3 : 2 ^ L * B ≤ n := heB ▸ hlo
    nlinarith
  have hm : N0 ≤ n - B * a := by
    have : 2 ^ (L + 1) * (N0 + 1) ≥ 2 * (N0 + 1) := by
      have : 2 ≤ 2 ^ (L + 1) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      nlinarith
    omega
  obtain ⟨p, hp, hpr, hwt⟩ := H (n - B * a) hm
  set t := n - B * a - p
  -- the prime is at least `B`
  have hpB : B ≤ p := by
    by_contra hlt
    push Not at hlt
    have hp2 : 2 ≤ p := hpr.two_le
    have hqa : B * a + B ≤ q * B := by
      have : (a + 1) * B ≤ q * B := Nat.mul_le_mul_right _ haq
      nlinarith
    have hdiv : t / B = q - a ∨ t / B = q - a - 1 := by
      by_cases hρp : p ≤ ρ
      · left
        have : t = (ρ - p) + B * (q - a) := by
          simp only [t]; rw [Nat.mul_sub]
          have : B * a ≤ B * q := by nlinarith
          rw [mul_comm B q] at *; omega
        rw [this, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt (by omega)]; simp
      · right
        have hqa1 : a + 1 ≤ q := haq
        have : t = (B + ρ - p) + B * (q - a - 1) := by
          simp only [t]
          have e1 : B * (q - a - 1) + B * a + B = B * q := by
            rw [← Nat.mul_add, ← Nat.mul_succ]; congr 1; omega
          rw [mul_comm B q] at e1
          omega
        rw [this, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt (by omega)]; simp
    have hle : wt (t / B) ≤ h := le_trans (wt_div_pow_le t (e - L)) hwt
    rcases hdiv with hd | hd <;> rw [hd] at hle <;> omega
  refine ⟨p, by omega, hpr, ?_, ?_⟩
  · have : n < 2 ^ (L + 1) * B := by
      rw [pow_succ, mul_comm (2 ^ L) 2, mul_assoc, ← heB, ← pow_succ']; exact hhi
    calc n < 2 ^ (L + 1) * B := this
      _ ≤ 2 ^ (L + 1) * p := Nat.mul_le_mul_left _ hpB
  · have heq : n - p = t + B * a := by simp only [t]; omega
    rw [heq]
    have h1 := wt_add_le t (B * a)
    have h2 : wt (B * a) ≤ 1 := by
      rcases ha with rfl | ⟨j, _, rfl⟩
      · simp
      · rw [hB, ← pow_add, wt_two_pow]
    omega

/-- **Theorem 3.8, criterion.** Erdős #10 has a positive answer (some budget represents every large
integer) iff for some `h'` and `c > 0` every large `n` is `p + t` with `p ≥ c n` prime and
`wt t ≤ h'`. -/
theorem comparable_iff :
    (∃ h N : ℕ, ∀ n ≥ N, R h n) ↔
      ∃ h' N : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, n ≥ N → ∃ p : ℕ, p ≤ n ∧ p.Prime ∧
        c * (n : ℝ) ≤ (p : ℝ) ∧ wt (n - p) ≤ h' := by
  constructor
  · rintro ⟨h, N, H⟩
    obtain ⟨N1, H1⟩ := comparable h N H
    refine ⟨h + 1, N1, 1 / 2 ^ ((h + 1) * (h + 2) + h + 1), by positivity, fun n hn => ?_⟩
    obtain ⟨p, hp, hpr, hlt, hw⟩ := H1 n hn
    refine ⟨p, hp, hpr, ?_, hw⟩
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    have : (n : ℝ) < 2 ^ ((h + 1) * (h + 2) + h + 1) * p := by exact_mod_cast hlt
    linarith
  · rintro ⟨h', N, c, _, H⟩
    exact ⟨h', N, fun n hn => by
      obtain ⟨p, hp, hpr, _, hw⟩ := H n hn
      exact ⟨p, hp, hpr, hw⟩⟩

end Erdos10.E2.Equiv
