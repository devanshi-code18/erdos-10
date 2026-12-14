import E2.BPSWWit
import E2.Sparse

/-!
# Theorem 5.8: binary structure lemmas and the compositeness certificate

* `ones_eq_wt`: `ones L n = wt n` for `n < 2^L`.
* `struct_zeros`: an `L`-bit number with at most one zero is `2^L − 1` or `2^L − 1 − 2^j`, `j < L`.
* `struct_ones`: an odd `L`-bit number with at most three ones is `2^(L−1) + 1` or
  `2^(L−1) + 2^a + 1`, `1 ≤ a ≤ L − 2`.
* `comp n`: `n ≥ 3000` and (`gcd(n, Π_{p<3000} p) ≠ 1` or the base-3 Fermat test fails);
  `comp_sound`: `comp n = true → ¬ n.Prime`.
Kernel proofs.
-/

namespace Erdos10.E2.BPSW

open Erdos10.E2.Weight Erdos10.E2.Sparse Erdos10.E2.Equiv

theorem ones_eq_wt : ∀ (L n : ℕ), n < 2 ^ L → ones L n = wt n
  | 0, n, h => by simp at h; subst h; simp [ones, wt]
  | L + 1, n, h => by
    rw [ones, wt_eq n, ones_eq_wt L (n / 2) (by rw [pow_succ] at h; omega)]

theorem ones_le : ∀ (L n : ℕ), ones L n ≤ L
  | 0, n => by simp [ones]
  | L + 1, n => by
    rw [ones]; have := ones_le L (n / 2); have := Nat.mod_lt n (show 2 > 0 by norm_num); omega

theorem all_ones : ∀ (L n : ℕ), n < 2 ^ L → L ≤ ones L n → n = 2 ^ L - 1
  | 0, n, h, _ => by simp at h; simp [h]
  | L + 1, n, h, h1 => by
    rw [ones] at h1
    have hm : n / 2 < 2 ^ L := by rw [pow_succ] at h; omega
    have hb := Nat.mod_lt n (show 2 > 0 by norm_num)
    have hle := ones_le L (n / 2)
    have hb1 : n % 2 = 1 := by omega
    have ih := all_ones L (n / 2) hm (by omega)
    have : n = 2 * (n / 2) + 1 := by omega
    rw [this, ih, pow_succ]
    have := Nat.one_le_two_pow (n := L)
    omega

theorem struct_zeros : ∀ (L n : ℕ), n < 2 ^ L → L ≤ ones L n + 1 →
    n = 2 ^ L - 1 ∨ ∃ j < L, n = 2 ^ L - 1 - 2 ^ j
  | 0, n, h, _ => by simp at h; left; simp [h]
  | L + 1, n, h, h1 => by
    rw [ones] at h1
    have hm : n / 2 < 2 ^ L := by rw [pow_succ] at h; omega
    have hb := Nat.mod_lt n (show 2 > 0 by norm_num)
    have h2L := Nat.one_le_two_pow (n := L)
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1'
    · -- last bit zero: all others one
      have hall := all_ones L (n / 2) hm (by omega)
      right
      refine ⟨0, by omega, ?_⟩
      have : n = 2 * (n / 2) := by omega
      rw [this, hall, pow_succ]; simp; omega
    · rcases struct_zeros L (n / 2) hm (by omega) with hA | ⟨j, hj, hB⟩
      · left
        have : n = 2 * (n / 2) + 1 := by omega
        rw [this, hA, pow_succ]; omega
      · right
        refine ⟨j + 1, by omega, ?_⟩
        have : n = 2 * (n / 2) + 1 := by omega
        have hjL : 2 ^ j ≤ 2 ^ L - 1 := by
          have : 2 ^ j < 2 ^ L := Nat.pow_lt_pow_right (by norm_num) hj
          omega
        rw [this, hB, pow_succ, pow_succ]
        omega

theorem le_one_ones : ∀ (K s : ℕ), s < 2 ^ K → ones K s ≤ 1 → s = 0 ∨ ∃ a < K, s = 2 ^ a
  | 0, s, h, _ => by simp at h; left; exact h
  | K + 1, s, h, h1 => by
    rw [ones] at h1
    have hm : s / 2 < 2 ^ K := by rw [pow_succ] at h; omega
    rcases Nat.mod_two_eq_zero_or_one s with h0 | h1'
    · rcases le_one_ones K (s / 2) hm (by omega) with hA | ⟨a, ha, hB⟩
      · left; omega
      · right; refine ⟨a + 1, by omega, ?_⟩
        rw [pow_succ]; omega
    · -- then `s / 2` has no ones
      have hz : ones K (s / 2) = 0 := by omega
      have : s / 2 = 0 := by
        rcases le_one_ones K (s / 2) hm (by omega) with hA | ⟨a, ha, hB⟩
        · exact hA
        · exfalso
          have := ones_eq_wt K (s / 2) hm
          rw [hz, hB, wt_two_pow] at this
          omega
      right; exact ⟨0, by omega, by omega⟩

theorem struct_ones (L n : ℕ) (hL : 2 ≤ L) (hlo : 2 ^ (L - 1) ≤ n) (hhi : n < 2 ^ L)
    (hodd : n % 2 = 1) (h3 : ones L n ≤ 3) :
    n = 2 ^ (L - 1) + 1 ∨ ∃ a, 1 ≤ a ∧ a ≤ L - 2 ∧ n = 2 ^ (L - 1) + 2 ^ a + 1 := by
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlo ⊢
  set r := n - 2 ^ K with hr
  have hpow : 2 ^ (K + 1) = 2 * 2 ^ K := by rw [pow_succ]; ring
  have hrK : r < 2 ^ K := by omega
  have hn : n = r + 2 ^ K := by omega
  -- ones of `n` = 1 + ones of `r`
  have hw : ones (K + 1) n = ones K r + 1 := by
    rw [ones_eq_wt _ _ hhi, ones_eq_wt _ _ hrK, hn]
    have := wt_add_shift K r 1 hrK
    simp only [mul_one] at this
    rw [this]; simp [wt]
  have hrodd : r % 2 = 1 := by
    have hK : 1 ≤ K := by omega
    have : 2 ^ K % 2 = 0 := by
      obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
      rw [pow_succ]; simp
    omega
  -- `r = 2 s + 1` with `ones s ≤ 1`
  have hs : r = 2 * (r / 2) + 1 := by omega
  obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  have hsK : r / 2 < 2 ^ K' := by rw [pow_succ] at hrK; omega
  have hws : ones (K' + 1) r = ones K' (r / 2) + 1 := by rw [ones]; omega
  rcases le_one_ones K' (r / 2) hsK (by omega) with h0 | ⟨a, ha, hB⟩
  · left; omega
  · right; refine ⟨a + 1, by omega, by omega, by rw [pow_succ]; omega⟩

/-! ## Weights of the witnesses -/

theorem wt_two_pow_sub_one : ∀ L : ℕ, wt (2 ^ L - 1) = L
  | 0 => by simp [wt]
  | L + 1 => by
    have h : 2 ^ (L + 1) - 1 = 2 * (2 ^ L - 1) + 1 := by
      rw [pow_succ]; have := Nat.one_le_two_pow (n := L); omega
    rw [h, wt_double_add_one, wt_two_pow_sub_one L]

/-- `wt(r + 2^e b) = wt r + wt b` for `r < 2^e`, in the form used below. -/
theorem wt_split (e r b : ℕ) (hr : r < 2 ^ e) : wt (r + 2 ^ e * b) = wt r + wt b := wt_add_shift e r b hr

theorem wt_z1 (L a : ℕ) (ha : 1 ≤ a) (haL : a + 2 ≤ L) : wt (2 ^ L - 1 - 2 ^ a) = L - 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, L = a + 1 + c + 1 := ⟨L - a - 2, by omega⟩
  have hP := Nat.one_le_two_pow (n := a)
  have hR := Nat.one_le_two_pow (n := c + 1)
  have e : 2 ^ (a + 1 + c + 1) - 1 - 2 ^ a = (2 ^ a - 1) + 2 ^ (a + 1) * (2 ^ (c + 1) - 1) := by
    have h1 : 2 ^ (a + 1 + c + 1) = 2 ^ (a + 1) * 2 ^ (c + 1) := by rw [← pow_add]; congr 1
    have h2 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    rw [h1, h2]
    obtain ⟨P, hPe⟩ : ∃ P, 2 ^ a = P + 1 := ⟨2 ^ a - 1, by omega⟩
    obtain ⟨R, hRe⟩ : ∃ R, 2 ^ (c + 1) = R + 1 := ⟨2 ^ (c + 1) - 1, by omega⟩
    rw [hPe, hRe]
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [e, wt_split (a + 1) _ _ (by have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega),
    wt_two_pow_sub_one, wt_two_pow_sub_one]
  omega

theorem wt_z2 (L a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbL : b + 2 ≤ L) :
    wt (2 ^ L - 1 - 2 ^ a - 2 ^ b) = L - 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, b = a + 1 + d := ⟨b - a - 1, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, L = a + 1 + d + 1 + c + 1 := ⟨L - a - d - 3, by omega⟩
  have hP := Nat.one_le_two_pow (n := a)
  have hQ := Nat.one_le_two_pow (n := d)
  have hR := Nat.one_le_two_pow (n := c + 1)
  have hM : wt ((2 ^ d - 1) + 2 ^ (d + 1) * (2 ^ (c + 1) - 1)) = d + (c + 1) := by
    rw [wt_split (d + 1) _ _ (by have : 2 ^ d < 2 ^ (d + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega),
      wt_two_pow_sub_one, wt_two_pow_sub_one]
  have e : 2 ^ (a + 1 + d + 1 + c + 1) - 1 - 2 ^ a - 2 ^ (a + 1 + d) =
      (2 ^ a - 1) + 2 ^ (a + 1) * ((2 ^ d - 1) + 2 ^ (d + 1) * (2 ^ (c + 1) - 1)) := by
    have h1 : 2 ^ (a + 1 + d + 1 + c + 1) = 2 * 2 ^ a * (2 * 2 ^ d * 2 ^ (c + 1)) := by
      rw [show a + 1 + d + 1 + c + 1 = (a + 1) + (d + 1) + (c + 1) by ring, pow_add, pow_add,
        pow_succ, pow_succ]; ring
    have h2 : 2 ^ (a + 1 + d) = 2 * 2 ^ a * 2 ^ d := by rw [pow_add, pow_succ]; ring
    have h3 : 2 ^ (a + 1) = 2 * 2 ^ a := by rw [pow_succ]; ring
    have h4 : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring
    rw [h1, h2, h3, h4]
    obtain ⟨P, hPe⟩ : ∃ P, 2 ^ a = P + 1 := ⟨2 ^ a - 1, by omega⟩
    obtain ⟨Q, hQe⟩ : ∃ Q, 2 ^ d = Q + 1 := ⟨2 ^ d - 1, by omega⟩
    obtain ⟨R, hRe⟩ : ∃ R, 2 ^ (c + 1) = R + 1 := ⟨2 ^ (c + 1) - 1, by omega⟩
    rw [hPe, hQe, hRe]
    simp only [Nat.add_sub_cancel]
    ring_nf
    omega
  rw [e, wt_split (a + 1) _ _ (by have : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega); omega),
    wt_two_pow_sub_one, hM]
  omega

theorem wt_w0 (L : ℕ) (hL : 2 ≤ L) : wt (2 ^ (L - 1) + 1) = 2 := by
  have h := wt_split (L - 1) 1 1 (Nat.one_lt_two_pow (by omega))
  rw [mul_one, add_comm] at h
  rw [h]; simp [wt]

theorem wt_w1 (L a : ℕ) (ha : 1 ≤ a) (haL : a + 2 ≤ L) : wt (2 ^ (L - 1) + 2 ^ a + 1) = 3 := by
  have h1 := wt_split a 1 (1 + 2 ^ (L - 1 - a)) (Nat.one_lt_two_pow (by omega))
  have e : 2 ^ (L - 1) + 2 ^ a + 1 = 1 + 2 ^ a * (1 + 2 ^ (L - 1 - a)) := by
    have : 2 ^ (L - 1) = 2 ^ a * 2 ^ (L - 1 - a) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  have h3 : wt (1 + 2 ^ (L - 1 - a)) = 2 := by
    have := wt_w0 (L - a) (by omega)
    rw [show L - a - 1 = L - 1 - a by omega, add_comm] at this
    exact this
  rw [e, h1, h3]; simp [wt]

theorem wt_w2 (L a b : ℕ) (ha : 1 ≤ a) (hab : a < b) (hbL : b + 2 ≤ L) :
    wt (2 ^ (L - 1) + (2 ^ a + 2 ^ b) + 1) = 4 := by
  have e : 2 ^ (L - 1) + (2 ^ a + 2 ^ b) + 1 =
      1 + 2 ^ a * (1 + 2 ^ (b - a) * (1 + 2 ^ (L - 1 - b))) := by
    have h1 : 2 ^ (L - 1) = 2 ^ a * (2 ^ (b - a) * 2 ^ (L - 1 - b)) := by
      rw [← pow_add, ← pow_add]; congr 1; omega
    have h2 : 2 ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
    rw [h1, h2]; ring
  rw [e, wt_split a 1 _ (Nat.one_lt_two_pow (by omega)),
    wt_split (b - a) 1 _ (Nat.one_lt_two_pow (by omega)),
    show 1 + 2 ^ (L - 1 - b) = 1 + 2 ^ (L - 1 - b) * 1 by ring,
    wt_split (L - 1 - b) 1 1 (Nat.one_lt_two_pow (by omega))]
  simp [wt]

theorem wt_zNum (L : ℕ) (js : List ℕ) (h : posOK L js = true) :
    wt (zNum L js) = L - js.length ∧ js.length ≤ 2 := by
  match js, h with
  | [], _ => simp [zNum, wt_two_pow_sub_one]
  | [a], h =>
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [zNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    exact ⟨wt_z1 L a h.1 h.2, by omega⟩
  | [a, b], h =>
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [zNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    rw [← Nat.sub_sub]
    exact ⟨wt_z2 L a b h.1.1 h.1.2 h.2, by omega⟩
  | _ :: _ :: _ :: _, h => simp [posOK] at h

theorem wt_wNum (L : ℕ) (hL : 3 ≤ L) (js : List ℕ) (h : posOK L js = true) :
    wt (wNum L js) = js.length + 2 ∧ js.length ≤ 2 := by
  match js, h with
  | [], _ => simp only [wNum, List.map_nil, List.sum_nil, add_zero, List.length_nil]; exact ⟨wt_w0 L (by omega), by omega⟩
  | [a], h =>
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    exact ⟨wt_w1 L a h.1 h.2, by omega⟩
  | [a, b], h =>
    simp only [posOK, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [wNum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      List.length_cons, List.length_nil]
    exact ⟨wt_w2 L a b h.1.1 h.1.2 h.2, by omega⟩
  | _ :: _ :: _ :: _, h => simp [posOK] at h

/-! ## The compositeness certificate -/

/-- The product of the primes below `3000`. -/
def SP : ℕ := ((List.range 3000).filter Nat.Prime).prod

/-- `n ≥ 3000` has a prime factor below `3000` or fails the base-3 Fermat test. -/
def comp (n : ℕ) : Bool :=
  3000 ≤ n && (Nat.gcd n SP != 1 || pm 3 n (nbits (n + 1) n + 1) (n - 1) != 1)

theorem nbits_spec : ∀ (fuel n : ℕ), n < fuel → n < 2 ^ nbits fuel n
  | 0, n, h => absurd h (Nat.not_lt_zero _)
  | fuel + 1, n, h => by
    unfold nbits
    split_ifs with h0
    · simp [h0]
    · have := nbits_spec fuel (n / 2) (by omega)
      rw [pow_succ]; omega

theorem comp_sound (n : ℕ) (h : comp n = true) : ¬ n.Prime := by
  intro hp
  simp only [comp, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h3000, hc⟩ := h
  rcases hc with hg | hf
  · -- a prime factor below 3000
    have hd : Nat.gcd n SP ∣ n := Nat.gcd_dvd_left n SP
    rcases (Nat.dvd_prime hp).mp hd with h1 | hn
    · exact hg h1
    · have hnSP : n ∣ SP := by rw [← hn]; exact Nat.gcd_dvd_right n SP
      unfold SP at hnSP
      obtain ⟨q, hq, hnq⟩ := (Prime.dvd_prod_iff hp.prime).mp hnSP
      rw [List.mem_filter, List.mem_range] at hq
      have hqp : q.Prime := by simpa using hq.2
      have := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hnq
      omega
  · -- Fermat
    have : Fact n.Prime := ⟨hp⟩
    have hspec := pm_spec 3 n (nbits (n + 1) n + 1) (n - 1) (by
      have := nbits_spec (n + 1) n (by omega)
      rw [pow_succ]; omega)
    rw [hspec] at hf
    apply hf
    have h3 : ((3 : ℕ) : ZMod n) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h3n
      have := Nat.le_of_dvd (by norm_num) h3n
      omega
    have := ZMod.pow_card_sub_one_eq_one h3
    have h1 : ((3 ^ (n - 1) : ℕ) : ZMod n) = ((1 : ℕ) : ZMod n) := by push_cast; exact this
    rw [ZMod.natCast_eq_natCast_iff'] at h1
    rw [h1, Nat.one_mod_eq_one.mpr (by omega)]

end Erdos10.E2.BPSW
