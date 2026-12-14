import E5.Transfer
import E5.Assemble

/-!
# Theorem 6.11 (prescribed digits up to half the length, under GRH): the main count

A cylinder `C` of `L`-bit integers with digit `0` and the top digit equal to `1`, whose free positions
contain a block `[K, K+h) ⊆ [1, L−2]` with `h ≥ L/2 + 4 log₂ L`, contains `(1 + O(1/L))·2|C|/(L log 2)`
primes, under GRH for the Dirichlet `L`-functions modulo `2^K` (named input `GRHpow2`, the form
`ψ(x; 2^K, b) = x/φ(2^K) + O(x^{1/2} log² x)` uniformly in `2^K ≤ x`).
-/

namespace E5.Cyl

open Finset ArithmeticFunction Real

/-- `ψ(x; q, b) = Σ_{n ≤ x, n ≡ b (q)} Λ(n)` -/
noncomputable def psiAP (x q b : ℕ) : ℝ :=
  ∑ n ∈ (range (x + 1)).filter (fun n => n % q = b % q), (vonMangoldt n : ℝ)

/-- **Named input (GRH for the Dirichlet `L`-functions modulo `2^K`):** uniformly in `2 ≤ 2^K ≤ x`,
`|ψ(x; 2^K, b) − x/φ(2^K)| ≤ C x^{1/2} log² x` for odd `b`. -/
def GRHpow2 : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → ∀ b : ℕ, b % 2 = 1 → ∀ x : ℕ, 2 ^ K ≤ x →
    |psiAP x (2 ^ K) b - x / 2 ^ (K - 1)| ≤ C * √x * Real.log x ^ 2

/-- the sum over a progression segment -/
lemma psiAP_segment (q B Y : ℕ) (hq : 0 < q) (hB : 1 ≤ B) :
    psiAP (B + q * Y - 1) q B - psiAP (B - 1) q B = ∑ m ∈ range Y, (vonMangoldt (B + q * m) : ℝ) := by
  unfold psiAP
  have hsplit : (range (B + q * Y - 1 + 1)).filter (fun n => n % q = B % q) =
      (range (B - 1 + 1)).filter (fun n => n % q = B % q) ∪ (range Y).image (fun m => B + q * m) := by
    ext n
    simp only [mem_filter, mem_range, mem_union, mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hn : n < B
      · left; exact ⟨by omega, h2⟩
      · right
        push Not at hn
        have hdvd : q ∣ n - B := by
          have := Nat.sub_mod_eq_zero_of_mod_eq h2
          exact Nat.dvd_of_mod_eq_zero this
        obtain ⟨m, hm⟩ := hdvd
        refine ⟨m, ?_, by omega⟩
        by_contra hY; push Not at hY
        have : q * Y ≤ q * m := Nat.mul_le_mul_left q hY
        omega
    · rintro (⟨h1, h2⟩ | ⟨m, hm, rfl⟩)
      · exact ⟨by omega, h2⟩
      · refine ⟨?_, by simp [Nat.add_mul_mod_self_left]⟩
        have : q * m < q * Y := Nat.mul_lt_mul_of_pos_left hm hq
        omega
  have hdisj : Disjoint ((range (B - 1 + 1)).filter (fun n => n % q = B % q)) ((range Y).image (fun m => B + q * m)) := by
    rw [disjoint_left]
    intro n h1 h2
    simp only [mem_filter, mem_range, mem_image] at h1 h2
    obtain ⟨m, _, rfl⟩ := h2
    omega
  rw [hsplit, sum_union hdisj, add_sub_cancel_left, sum_image]
  intro a _ b _ hab
  simp only at hab
  exact Nat.eq_of_mul_eq_mul_left hq (by omega)

/-- `Σ_{n < 2^L, n not prime} Λ(n) ≤ (√(2^L)+1)(L+1)L` -/
lemma nonprime_lambda (L : ℕ) :
    ∑ n ∈ (range (2 ^ L)).filter (fun n => ¬ n.Prime), (vonMangoldt n : ℝ) ≤ (√((2 : ℝ) ^ L) + 1) * (L + 1) * L := by
  have h := (PPs_bound (q := 1 / 2) (q₁ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) L).2
  have hw : ∀ n, wq (1 / 2) L n = 1 := by intro n; unfold wq; norm_num
  unfold PPs at h
  simp only [hw, mul_one] at h
  norm_num at h
  exact h

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

/-- `a + 2^K (m + 2^h c)` -/
def Φ (K h a c m : ℕ) : ℕ := a + 2 ^ K * (m + 2 ^ h * c)

lemma testBit_Φ (K h a c m i : ℕ) (ha : a < 2 ^ K) (hm : m < 2 ^ h) :
    (Φ K h a c m).testBit i =
      if i < K then a.testBit i else if i - K < h then m.testBit (i - K) else c.testBit (i - K - h) := by
  unfold Φ
  rw [show a + 2 ^ K * (m + 2 ^ h * c) = 2 ^ K * (2 ^ h * c + m) + a by ring,
    Nat.testBit_two_pow_mul_add _ ha, Nat.testBit_two_pow_mul_add _ hm]

/-- bits outside the block do not depend on `m` -/
lemma testBit_Φ_out (K h a c m i : ℕ) (ha : a < 2 ^ K) (hm : m < 2 ^ h) (hi : ¬ (K ≤ i ∧ i < K + h)) :
    (Φ K h a c m).testBit i = (Φ K h a c 0).testBit i := by
  rw [testBit_Φ K h a c m i ha hm, testBit_Φ K h a c 0 i ha (by positivity)]
  split_ifs <;> first | rfl | omega

lemma Φ_lt (K h R a c m : ℕ) (ha : a < 2 ^ K) (hm : m < 2 ^ h) (hc : c < 2 ^ R) :
    Φ K h a c m < 2 ^ (K + h + R) := by
  unfold Φ
  have h1 : m + 2 ^ h * c < 2 ^ h * 2 ^ R := by
    have : 2 ^ h * c + 2 ^ h ≤ 2 ^ h * 2 ^ R := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hc
    omega
  have h2 : a + 2 ^ K * (m + 2 ^ h * c) < 2 ^ K * (2 ^ h * 2 ^ R) := by
    have : 2 ^ K * (m + 2 ^ h * c) + 2 ^ K ≤ 2 ^ K * (2 ^ h * 2 ^ R) := by
      rw [← mul_add_one]; exact Nat.mul_le_mul_left _ h1
    omega
  rw [pow_add, pow_add, mul_assoc]; exact h2

lemma Φ_inv (K h x : ℕ) : Φ K h (x % 2 ^ K) (x / 2 ^ (K + h)) (x / 2 ^ K % 2 ^ h) = x := by
  unfold Φ
  have e1 := Nat.mod_add_div x (2 ^ K)
  have e2 := Nat.mod_add_div (x / 2 ^ K) (2 ^ h)
  rw [Nat.div_div_eq_div_mul, ← pow_add] at e2
  rw [e2]; exact e1

lemma Φ_mod (K h a c m : ℕ) (ha : a < 2 ^ K) : Φ K h a c m % 2 ^ K = a := by
  unfold Φ; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

lemma Φ_div (K h a c m : ℕ) (ha : a < 2 ^ K) : Φ K h a c m / 2 ^ K = m + 2 ^ h * c := by
  unfold Φ; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

lemma Φ_divh (K h a c m : ℕ) (ha : a < 2 ^ K) (hm : m < 2 ^ h) : Φ K h a c m / 2 ^ (K + h) = c := by
  rw [pow_add, ← Nat.div_div_eq_div_mul, Φ_div K h a c m ha, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hm, zero_add]

lemma Φ_modh (K h a c m : ℕ) (ha : a < 2 ^ K) (hm : m < 2 ^ h) : Φ K h a c m / 2 ^ K % 2 ^ h = m := by
  rw [Φ_div K h a c m ha, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hm]

/-- the good `(low, high)` parts -/
def good (L K h : ℕ) (P : Finset ℕ) (val : ℕ → Bool) : Finset (ℕ × ℕ) :=
  ((range (2 ^ K)) ×ˢ (range (2 ^ (L - K - h)))).filter
    (fun ac => ∀ i ∈ P, (Φ K h ac.1 ac.2 0).testBit i = val i)

/-- **Splitting the cylinder into progression segments.** -/
theorem sum_cyl (L K h : ℕ) (hKh : K + h ≤ L) (P : Finset ℕ) (val : ℕ → Bool)
    (hblock : ∀ i ∈ P, ¬ (K ≤ i ∧ i < K + h)) (F : ℕ → ℝ) :
    ∑ x ∈ cyl L P val, F x = ∑ ac ∈ good L K h P val, ∑ m ∈ range (2 ^ h), F (Φ K h ac.1 ac.2 m) := by
  rw [← sum_product (s := good L K h P val) (t := range (2 ^ h)) (f := fun t => F (Φ K h t.1.1 t.1.2 t.2))]
  have hL : K + h + (L - K - h) = L := by omega
  refine sum_nbij' (fun x => ((x % 2 ^ K, x / 2 ^ (K + h)), x / 2 ^ K % 2 ^ h))
    (fun t => Φ K h t.1.1 t.1.2 t.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    simp only [cyl, mem_filter, mem_range] at hx
    obtain ⟨hxL, hxP⟩ := hx
    have ha : x % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
    have hm : x / 2 ^ K % 2 ^ h < 2 ^ h := Nat.mod_lt _ (by positivity)
    simp only [good, mem_product, mem_filter, mem_range]
    refine ⟨⟨⟨ha, ?_⟩, fun i hi => ?_⟩, hm⟩
    · rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show L - K - h + (K + h) = L by omega]
      exact hxL
    · rw [← testBit_Φ_out K h _ _ _ i ha hm (hblock i hi), Φ_inv]; exact hxP i hi
  · rintro ⟨⟨a, c⟩, m⟩ ht
    simp only [good, mem_product, mem_filter, mem_range] at ht
    obtain ⟨⟨⟨ha, hc⟩, hgood⟩, hm⟩ := ht
    simp only [cyl, mem_filter, mem_range]
    refine ⟨?_, fun i hi => ?_⟩
    · have := Φ_lt K h (L - K - h) a c m ha hm hc; rwa [hL] at this
    · rw [testBit_Φ_out K h a c m i ha hm (hblock i hi)]; exact hgood i hi
  · intro x _; exact Φ_inv K h x
  · rintro ⟨⟨a, c⟩, m⟩ ht
    simp only [good, mem_product, mem_filter, mem_range] at ht
    obtain ⟨⟨⟨ha, hc⟩, _⟩, hm⟩ := ht
    simp only [Φ_mod K h a c m ha, Φ_divh K h a c m ha hm, Φ_modh K h a c m ha hm]
  · intro x _; simp only; rw [Φ_inv]

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

lemma log_le_of_lt (x L : ℕ) (hx : 1 ≤ x) (hxL : x < 2 ^ L) : Real.log x ≤ L * Real.log 2 := by
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast hx)
  exact_mod_cast hxL.le

lemma sqrt_le_of_lt (x L : ℕ) (hxL : x < 2 ^ L) : √(x : ℝ) ≤ √((2 : ℝ) ^ L) :=
  Real.sqrt_le_sqrt (by exact_mod_cast hxL.le)

/-- **One progression segment.** -/
theorem piece_bound (C : ℝ) (hC0 : 0 ≤ C)
    (hC : ∀ K : ℕ, 1 ≤ K → ∀ b : ℕ, b % 2 = 1 → ∀ x : ℕ, 2 ^ K ≤ x →
      |psiAP x (2 ^ K) b - x / 2 ^ (K - 1)| ≤ C * √x * Real.log x ^ 2)
    (L K h a c : ℕ) (hK : 1 ≤ K) (hh : 1 ≤ h) (hKh : K + h + 1 ≤ L) (ha : a < 2 ^ K)
    (hodd : (Φ K h a c 0) % 2 = 1) (hbig : 2 ^ (L - 1) ≤ Φ K h a c 0)
    (htop : Φ K h a c (2 ^ h - 1) < 2 ^ L) :
    |∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h a c m) : ℝ) - 2 ^ (h + 1)| ≤
      9 * C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2 := by
  set B := Φ K h a c 0
  have hΦ : ∀ m, Φ K h a c m = B + 2 ^ K * m := fun m => by simp only [B, Φ]; ring
  have hB1 : 1 ≤ B := by omega
  have hKL : 2 ^ K + 1 ≤ 2 ^ (L - 1) := by
    have : 2 ^ (K + 1) ≤ 2 ^ (L - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  simp_rw [hΦ]
  rw [← psiAP_segment (2 ^ K) B (2 ^ h) (by positivity) hB1]
  set x₁ := B + 2 ^ K * 2 ^ h - 1
  set x₀ := B - 1
  have hx₁ : x₁ = Φ K h a c (2 ^ h - 1) + 2 ^ K - 1 := by
    rw [hΦ]; simp only [x₁]
    have : 2 ^ K * 2 ^ h = 2 ^ K * (2 ^ h - 1) + 2 ^ K := by
      have : 1 ≤ 2 ^ h := Nat.one_le_two_pow
      rw [← mul_add_one]; congr 1; omega
    omega
  have hx₁L : x₁ < 2 ^ (L + 1) := by
    have : x₁ ≤ Φ K h a c (2 ^ h - 1) + 2 ^ K := by omega
    have h2 : 2 ^ K ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ]; omega
  have hx₀K : 2 ^ K ≤ x₀ := by simp only [x₀]; omega
  have hx₁K : 2 ^ K ≤ x₁ := by
    have : 1 ≤ 2 ^ K * 2 ^ h := Nat.one_le_iff_ne_zero.2 (by positivity)
    simp only [x₁]; omega
  have hx₀L : x₀ < 2 ^ L := by have := hΦ (2 ^ h - 1); omega
  have hL1 : 1 ≤ L := by omega
  have g1 := hC K hK B hodd x₁ hx₁K
  have g0 := hC K hK B hodd x₀ hx₀K
  have hmain : (x₁ : ℝ) / 2 ^ (K - 1) - x₀ / 2 ^ (K - 1) = 2 ^ (h + 1) := by
    have e : (x₁ : ℝ) - x₀ = 2 ^ K * 2 ^ h := by
      simp only [x₁, x₀]
      have : 1 ≤ 2 ^ K * 2 ^ h := Nat.one_le_iff_ne_zero.2 (by positivity)
      rw [Nat.cast_sub (by omega), Nat.cast_sub hB1]; push_cast; ring
    rw [← sub_div, e]
    have : (2 : ℝ) ^ K = 2 ^ (K - 1) * 2 := by rw [← pow_succ]; congr 1; omega
    rw [this, pow_succ]; field_simp
  have hE : ∀ x : ℕ, 1 ≤ x → x < 2 ^ L → C * √(x : ℝ) * Real.log x ^ 2 ≤ C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2 := by
    intro x hx1 hxL
    have hl0 : 0 ≤ Real.log x := Real.log_nonneg (by exact_mod_cast hx1)
    apply mul_le_mul (mul_le_mul_of_nonneg_left (sqrt_le_of_lt x L hxL) hC0)
      (pow_le_pow_left₀ hl0 (log_le_of_lt x L hx1 hxL) 2) (sq_nonneg _) (by positivity)
  have e0 := hE x₀ (by omega) hx₀L
  have e1 : C * √(x₁ : ℝ) * Real.log x₁ ^ 2 ≤ 8 * (C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2) := by
    have hl0 : 0 ≤ Real.log x₁ := Real.log_nonneg (by exact_mod_cast (show 1 ≤ x₁ by omega))
    have hs : √(x₁ : ℝ) ≤ 2 * √((2 : ℝ) ^ L) := by
      have := sqrt_le_of_lt x₁ (L + 1) hx₁L
      rw [pow_succ, Real.sqrt_mul (by positivity)] at this
      have : √(2 : ℝ) ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg ((2 : ℝ) ^ L)]
    have hl : Real.log x₁ ≤ 2 * (L * Real.log 2) := by
      have hlg := log_le_of_lt x₁ (L + 1) (by omega) hx₁L
      have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL1
      have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
      push_cast at hlg; nlinarith
    have hl2 : Real.log x₁ ^ 2 ≤ 4 * (L * Real.log 2) ^ 2 := by
      have := pow_le_pow_left₀ hl0 hl 2; nlinarith
    calc C * √(x₁ : ℝ) * Real.log x₁ ^ 2 ≤ C * (2 * √((2 : ℝ) ^ L)) * (4 * (L * Real.log 2) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hs hC0) hl2 (sq_nonneg _) (by positivity)
      _ = _ := by ring
  have : psiAP x₁ (2 ^ K) B - psiAP x₀ (2 ^ K) B - 2 ^ (h + 1) =
      (psiAP x₁ (2 ^ K) B - x₁ / 2 ^ (K - 1)) - (psiAP x₀ (2 ^ K) B - x₀ / 2 ^ (K - 1)) := by
    rw [← hmain]; ring
  rw [this]
  calc _ ≤ |psiAP x₁ (2 ^ K) B - x₁ / 2 ^ (K - 1)| + |psiAP x₀ (2 ^ K) B - x₀ / 2 ^ (K - 1)| := abs_sub _ _
    _ ≤ _ := by linarith

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

lemma two_pow_h_ge (L h : ℕ) (hL : 1 ≤ L) (hh : (L : ℝ) / 2 + 4 * Real.logb 2 L ≤ h) :
    √((2 : ℝ) ^ L) * (L : ℝ) ^ 4 ≤ (2 : ℝ) ^ h := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hs : √((2 : ℝ) ^ L) = (2 : ℝ) ^ ((L : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; ring_nf
  have hL4 : (L : ℝ) ^ 4 = (2 : ℝ) ^ (4 * Real.logb 2 L) := by
    rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hL',
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hs, hL4, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hh

end E5.Cyl

namespace E5.Cyl

open Finset ArithmeticFunction Real E5.Transfer

set_option maxHeartbeats 1000000 in
/-- **Theorem 6.11 (main count).** Under GRH for the Dirichlet `L`-functions modulo `2^K`: a cylinder `C` of
`L`-bit integers with digit `0` and the top digit equal to `1`, whose free positions contain the block
`[K, K+h) ⊆ [1, L−2]` with `h ≥ L/2 + 4 log₂ L`, satisfies
`|#{primes in C} − 2|C|/(L log 2)| ≤ (C₁/L)·2|C|/(L log 2)`. -/
theorem cylinder_count (hG : GRHpow2) :
    ∃ C₁ : ℝ, ∀ L : ℕ, 2 ≤ L → ∀ (P : Finset ℕ) (val : ℕ → Bool) (K h : ℕ),
      P ⊆ range L → 0 ∈ P → L - 1 ∈ P → val 0 = true → val (L - 1) = true → 1 ≤ K → K + h + 1 ≤ L →
      (∀ i ∈ P, ¬ (K ≤ i ∧ i < K + h)) → (L : ℝ) / 2 + 4 * Real.logb 2 L ≤ h →
      |(((cyl L P val).filter Nat.Prime).card : ℝ) - 2 * (cyl L P val).card / (L * Real.log 2)| ≤
        C₁ / L * (2 * (cyl L P val).card / (L * Real.log 2)) := by
  obtain ⟨C, hC0, hC⟩ := hG
  set κ : ℝ := 9 / 2 * C * Real.log 2 ^ 2
  have hκ : 0 ≤ κ := by positivity
  refine ⟨4 + 3 * κ, fun L hL P val K h hPsub hP0 hPL hv0 hvL hK hKh hblock hhL => ?_⟩
  have hL1 : 1 ≤ L := by omega
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hl2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hh1 : 1 ≤ h := by
    have : (1 : ℝ) ≤ h := by
      have := Real.logb_nonneg (b := 2) (by norm_num) (show (1 : ℝ) ≤ L by linarith)
      linarith
    exact_mod_cast this
  set Cy := cyl L P val
  set G := good L K h P val
  set NG : ℝ := (G.card : ℝ)
  set E : ℝ := 9 * C * √((2 : ℝ) ^ L) * (L * Real.log 2) ^ 2
  set s : ℝ := √((2 : ℝ) ^ L)
  have hs1 : 1 ≤ s := by rw [Real.one_le_sqrt]; exact one_le_pow₀ (by norm_num)
  have h2h := two_pow_h_ge L h hL1 hhL
  have hKhL : K + h + (L - K - h) = L := by omega
  -- the cylinder in segments
  have hcard : (Cy.card : ℝ) = NG * 2 ^ h := by
    have := sum_cyl L K h (by omega) P val hblock (fun _ => (1 : ℝ))
    simp only [sum_const, card_range, nsmul_eq_mul, mul_one] at this
    rw [this]; push_cast; rfl
  have hgood : ∀ ac ∈ G, ac.1 < 2 ^ K ∧ ac.2 < 2 ^ (L - K - h) ∧
      ∀ i ∈ P, (Φ K h ac.1 ac.2 0).testBit i = val i := by
    intro ac hac
    simp only [G, good, mem_filter, mem_product, mem_range] at hac
    exact ⟨hac.1.1, hac.1.2, hac.2⟩
  have hpiece : ∀ ac ∈ G, |∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h ac.1 ac.2 m) : ℝ) - 2 ^ (h + 1)| ≤ E := by
    intro ac hac
    obtain ⟨ha, hc, hb⟩ := hgood ac hac
    have hodd : Φ K h ac.1 ac.2 0 % 2 = 1 := by
      have := hb 0 hP0; rw [hv0, Nat.testBit_zero] at this; simpa using this
    have hbig : 2 ^ (L - 1) ≤ Φ K h ac.1 ac.2 0 := Nat.ge_two_pow_of_testBit (by rw [hb _ hPL, hvL])
    have htop : Φ K h ac.1 ac.2 (2 ^ h - 1) < 2 ^ L := by
      have := Φ_lt K h (L - K - h) ac.1 ac.2 (2 ^ h - 1) ha (by have := Nat.one_le_two_pow (n := h); omega) hc
      rwa [hKhL] at this
    exact piece_bound C hC0 hC L K h ac.1 ac.2 hK hh1 hKh ha hodd hbig htop
  have hψ : |∑ x ∈ Cy, (vonMangoldt x : ℝ) - NG * 2 ^ (h + 1)| ≤ NG * E := by
    rw [sum_cyl L K h (by omega) P val hblock (fun x => (vonMangoldt x : ℝ))]
    have : ∑ ac ∈ G, ∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h ac.1 ac.2 m) : ℝ) - NG * 2 ^ (h + 1) =
        ∑ ac ∈ G, (∑ m ∈ range (2 ^ h), (vonMangoldt (Φ K h ac.1 ac.2 m) : ℝ) - 2 ^ (h + 1)) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ ac ∈ G, E := sum_le_sum hpiece
      _ = NG * E := by rw [sum_const, nsmul_eq_mul]
  -- primes against `Λ`
  have hrange : ∀ x ∈ Cy, 2 ^ (L - 1) ≤ x ∧ x < 2 ^ L := by
    intro x hx
    simp only [Cy, cyl, mem_filter, mem_range] at hx
    exact ⟨Nat.ge_two_pow_of_testBit (by rw [hx.2 _ hPL, hvL]), hx.1⟩
  set npr : ℝ := ((Cy.filter Nat.Prime).card : ℝ)
  have hnpr : npr = ∑ x ∈ Cy, (if x.Prime then (1 : ℝ) else 0) := by
    simp only [npr]; rw [card_filter]; push_cast; rfl
  have hU : npr * ((L - 1 : ℝ) * Real.log 2) ≤ ∑ x ∈ Cy, (vonMangoldt x : ℝ) := by
    rw [hnpr, sum_mul]
    apply sum_le_sum; intro x hx
    obtain ⟨h1, h2⟩ := hrange x hx
    split_ifs with hp
    · rw [one_mul, vonMangoldt_apply_prime hp]
      have : ((L - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log x := by
        rw [← Real.log_pow]; apply Real.log_le_log (by positivity); exact_mod_cast h1
      push_cast [Nat.cast_sub (by omega : 1 ≤ L)] at this; exact this
    · rw [zero_mul]; exact vonMangoldt_nonneg
  have hPP := nonprime_lambda L
  have hLo : ∑ x ∈ Cy, (vonMangoldt x : ℝ) ≤ npr * (L * Real.log 2) + (√((2 : ℝ) ^ L) + 1) * (L + 1) * L := by
    have hsplit : ∑ x ∈ Cy, (vonMangoldt x : ℝ) ≤ ∑ x ∈ Cy, ((if x.Prime then (1 : ℝ) else 0) * (L * Real.log 2) +
        (if ¬ x.Prime then (vonMangoldt x : ℝ) else 0)) := by
      apply sum_le_sum; intro x hx
      obtain ⟨h1, h2⟩ := hrange x hx
      by_cases hp : x.Prime
      · rw [if_pos hp, if_neg (not_not.2 hp), vonMangoldt_apply_prime hp, one_mul, add_zero]
        exact log_le_of_lt x L (by have := Nat.one_le_two_pow (n := L - 1); omega) h2
      · rw [if_neg hp, if_pos hp]; simp
    refine hsplit.trans ?_
    rw [sum_add_distrib, ← sum_mul, ← hnpr]
    apply add_le_add le_rfl
    refine le_trans ?_ hPP
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro x hx
      simp only [mem_filter, mem_range] at hx ⊢
      exact ⟨(hrange x hx.1).2, hx.2⟩
    · intro x _ _; exact vonMangoldt_nonneg
  -- size facts
  have hL0 : (0 : ℝ) < L := by linarith
  have h2hpos : (0 : ℝ) < 2 ^ h := by positivity
  have hr : E / 2 ^ (h + 1) ≤ κ / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ) ^ (h + 1) = 2 ^ h * 2 from pow_succ 2 h]
    have : E * L ^ 2 = 9 * C * Real.log 2 ^ 2 * (s * L ^ 4) := by simp only [E, s]; ring
    rw [this]
    have := mul_le_mul_of_nonneg_left h2h (show 0 ≤ 9 * C * Real.log 2 ^ 2 by positivity)
    simp only [κ]; nlinarith
  have hq : (√((2 : ℝ) ^ L) + 1) * (L + 1) * L / 2 ^ (h + 1) ≤ 2 / L ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), show (2 : ℝ) ^ (h + 1) = 2 ^ h * 2 from pow_succ 2 h]
    have e1 : (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * L ^ 2 ≤ 4 * (s * L ^ 4) := by
      have : (√((2 : ℝ) ^ L) + 1) ≤ 2 * s := by simp only [s]; linarith
      have : ((L : ℝ) + 1) ≤ 2 * L := by linarith
      have : 0 ≤ (L : ℝ) ^ 3 := by positivity
      calc (√((2 : ℝ) ^ L) + 1) * (L + 1) * L * L ^ 2 ≤ (2 * s) * (2 * L) * L * L ^ 2 := by gcongr
        _ = 4 * (s * L ^ 4) := by ring
    nlinarith
  -- the case of an empty cylinder
  rcases Nat.eq_zero_or_pos G.card with hG0 | hGpos
  · have hC0' : (Cy.card : ℝ) = 0 := by rw [hcard]; simp [NG, hG0]
    have hCy : Cy = ∅ := card_eq_zero.1 (by exact_mod_cast hC0')
    simp [npr, hCy]
  have hNG : (1 : ℝ) ≤ NG := by
    have : (1 : ℝ) ≤ (G.card : ℝ) := by exact_mod_cast hGpos
    exact this
  set Mm : ℝ := 2 * (Cy.card : ℝ) / (L * Real.log 2)
  have hMm : Mm = NG * 2 ^ (h + 1) / (L * Real.log 2) := by simp only [Mm]; rw [hcard, pow_succ]; ring
  have hMpos : 0 < Mm := by rw [hMm]; positivity
  -- lower bound
  have hlow : Mm * (1 - (κ + 2) / L) ≤ npr := by
    have hψlo : NG * 2 ^ (h + 1) - NG * E ≤ ∑ x ∈ Cy, (vonMangoldt x : ℝ) := by
      have := (abs_le.1 hψ).1; linarith
    have hq' : (√((2 : ℝ) ^ L) + 1) * (L + 1) * L ≤ NG * 2 ^ (h + 1) * (2 / L ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at hq
      have : 2 ^ (h + 1) * (2 / L ^ 2) ≤ NG * 2 ^ (h + 1) * (2 / L ^ 2) := by
        have : 0 ≤ (2 : ℝ) ^ (h + 1) * (2 / L ^ 2) := by positivity
        nlinarith
      linarith
    have hE' : NG * E ≤ NG * 2 ^ (h + 1) * (κ / L ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at hr
      have := mul_le_mul_of_nonneg_left hr (show 0 ≤ NG by linarith)
      linarith
    have hsum : NG * 2 ^ (h + 1) * (1 - (κ + 2) / L ^ 2) ≤ npr * (L * Real.log 2) := by
      have : NG * 2 ^ (h + 1) * (1 - (κ + 2) / L ^ 2) =
          NG * 2 ^ (h + 1) - NG * 2 ^ (h + 1) * (κ / L ^ 2) - NG * 2 ^ (h + 1) * (2 / L ^ 2) := by ring
      linarith
    have hfrac : (κ + 2) / L ^ 2 ≤ (κ + 2) / L := by
      apply div_le_div_of_nonneg_left (by positivity) hL0; nlinarith
    rw [hMm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : NG * 2 ^ (h + 1) * (1 - (κ + 2) / L) ≤ NG * 2 ^ (h + 1) * (1 - (κ + 2) / L ^ 2) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  -- upper bound
  have hup : npr ≤ Mm * (1 + (2 + 3 * κ) / L) := by
    have hψhi : ∑ x ∈ Cy, (vonMangoldt x : ℝ) ≤ NG * 2 ^ (h + 1) + NG * E := by
      have := (abs_le.1 hψ).2; linarith
    have hE' : NG * E ≤ NG * 2 ^ (h + 1) * (κ / L ^ 2) := by
      rw [div_le_iff₀ (by positivity)] at hr
      have := mul_le_mul_of_nonneg_left hr (show 0 ≤ NG by linarith)
      linarith
    have hL1' : (0 : ℝ) < (L - 1 : ℝ) := by linarith
    have hnpr1 : npr * ((L - 1 : ℝ) * Real.log 2) ≤ NG * 2 ^ (h + 1) * (1 + κ / L ^ 2) := by
      have : NG * 2 ^ (h + 1) * (1 + κ / L ^ 2) = NG * 2 ^ (h + 1) + NG * 2 ^ (h + 1) * (κ / L ^ 2) := by ring
      linarith
    -- `(1 + κ/L²) L/(L−1) ≤ 1 + (2+3κ)/L`
    have hkey : (1 + κ / L ^ 2) * L ≤ (1 + (2 + 3 * κ) / L) * (L - 1) := by
      have e : (1 + (2 + 3 * κ) / L) * (L - 1) = L + 1 + 3 * κ - (2 + 3 * κ) / L := by field_simp; ring
      have e2 : (1 + κ / L ^ 2) * L = L + κ / L := by field_simp
      rw [e, e2]
      have : κ / L + (2 + 3 * κ) / L ≤ 1 + 3 * κ := by
        rw [← add_div, div_le_iff₀ hL0]; nlinarith
      linarith
    rw [hMm]
    have hpos : 0 < (L - 1 : ℝ) * Real.log 2 := by positivity
    have h3 : npr ≤ NG * 2 ^ (h + 1) * (1 + κ / L ^ 2) / ((L - 1 : ℝ) * Real.log 2) := by
      rw [le_div_iff₀ hpos]; exact hnpr1
    refine h3.trans ?_
    rw [div_le_iff₀ hpos]
    have : NG * 2 ^ (h + 1) / (L * Real.log 2) * (1 + (2 + 3 * κ) / L) * ((L - 1 : ℝ) * Real.log 2) =
        NG * 2 ^ (h + 1) * ((1 + (2 + 3 * κ) / L) * (L - 1)) / L := by field_simp
    rw [this, le_div_iff₀ hL0]
    have := mul_le_mul_of_nonneg_left hkey (show 0 ≤ NG * 2 ^ (h + 1) by positivity)
    linarith
  rw [abs_le]
  constructor
  · have : Mm * (1 - (κ + 2) / L) - Mm = -(Mm * ((κ + 2) / L)) := by ring
    have h4 : Mm * ((κ + 2) / L) ≤ (4 + 3 * κ) / L * Mm := by
      rw [mul_comm]; apply mul_le_mul_of_nonneg_right _ hMpos.le
      apply div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith
  · have h4 : Mm * (1 + (2 + 3 * κ) / L) - Mm ≤ (4 + 3 * κ) / L * Mm := by
      have : Mm * (1 + (2 + 3 * κ) / L) - Mm = (2 + 3 * κ) / L * Mm := by ring
      rw [this]; apply mul_le_mul_of_nonneg_right _ hMpos.le
      apply div_le_div_of_nonneg_right (by linarith) hL0.le
    linarith

end E5.Cyl
