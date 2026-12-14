import E6.SignedPrimeModel
import DyadicGRH.SignedAdditiveInterface

/-!
# From the von Mangoldt prefix to the odd-prime windows

`primeAdditiveEstimate_of_grh`: the additive-twist estimate `SignedAdditiveGRH` for
`Σ_{m ≤ Y} Λ(m) e(mα)` gives `PrimeAdditiveEstimate` for both layouts. The odd-prime sum differs from
the `Λ` prefix by the prime `2` and the higher prime powers, at most `log 2 + (ψ − θ)(N) ≤
log 2 + 2√N log N`; the window is a difference of two prefixes.
-/

namespace Erdos10.Explicit.Signed

open Finset Filter
open scoped Classical Topology

noncomputable section

lemma phase_eq_signedPhase (t : ℝ) : phase t = DyadicGRH.signedPhase t := rfl

lemma norm_phase' (t : ℝ) : ‖phase t‖ = 1 := by
  unfold phase
  rw [show 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- odd primes up to `N`, weighted by `log p` -/
def oddPrimeSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ (allPrimes N).filter Odd, (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * α)

/-- `Σ_{1 ≤ m ≤ N} Λ(m) e(mα)` -/
def lamSum (N : ℕ) (α : ℝ) : ℂ :=
  ∑ m ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * α)

/-- `Σ_{1 ≤ m ≤ N} e(mβ)` -/
def oneSum (N : ℕ) (β : ℝ) : ℂ := ∑ m ∈ Icc 1 N, phase ((m : ℝ) * β)

lemma signedPrefixLambda_eq (Y α : ℝ) : DyadicGRH.signedPrefixLambda Y α = lamSum ⌊Y⌋₊ α := rfl

lemma signedPrefixV_eq (Y β : ℝ) : DyadicGRH.signedPrefixV Y β = oneSum ⌊Y⌋₊ β := rfl

lemma Icc_one_eq_Ioc_zero (N : ℕ) : Icc 1 N = Ioc 0 N := by
  ext m; simp only [mem_Icc, mem_Ioc]; omega

/-- **Odd primes against the `Λ` prefix.** -/
lemma lamSum_sub_oddPrimeSum (N : ℕ) (α : ℝ) :
    ‖lamSum N α - oddPrimeSum N α‖ ≤ Real.log 2 + (Chebyshev.psi N - Chebyshev.theta N) := by
  set f : ℕ → ℂ := fun m => (ArithmeticFunction.vonMangoldt m : ℂ) * phase ((m : ℝ) * α) with hf
  have hsplit := Finset.sum_filter_add_sum_filter_not (Icc 1 N) (fun m => m.Prime) f
  have hsplit2 := Finset.sum_filter_add_sum_filter_not ((Icc 1 N).filter (fun m => m.Prime))
    (fun m => Odd m) f
  have hodd : ((Icc 1 N).filter (fun m => m.Prime)).filter (fun m => Odd m) = (allPrimes N).filter Odd := by
    ext m
    simp only [allPrimes, mem_filter, mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨_, h2⟩, hp⟩, ho⟩; exact ⟨⟨by omega, hp⟩, ho⟩
    · rintro ⟨⟨h1, hp⟩, ho⟩; exact ⟨⟨⟨hp.one_lt.le, by omega⟩, hp⟩, ho⟩
  have hoddsum : ∑ m ∈ (allPrimes N).filter Odd, f m = oddPrimeSum N α := by
    unfold oddPrimeSum
    refine Finset.sum_congr rfl fun p hp => ?_
    have hpr : p.Prime := (mem_filter.1 (mem_filter.1 hp).1).2
    simp only [hf, ArithmeticFunction.vonMangoldt_apply_prime hpr]
  have hlam : lamSum N α = (∑ m ∈ (allPrimes N).filter Odd, f m) +
      (∑ m ∈ ((Icc 1 N).filter (fun m => m.Prime)).filter (fun m => ¬ Odd m), f m) +
      ∑ m ∈ (Icc 1 N).filter (fun m => ¬ m.Prime), f m := by
    unfold lamSum
    rw [← hsplit, ← hsplit2, hodd]
  rw [hlam, hoddsum, show ∀ a b c : ℂ, a + b + c - a = b + c by intro a b c; ring]
  have hnorm : ∀ m, ‖f m‖ = ArithmeticFunction.vonMangoldt m := by
    intro m
    simp only [hf, norm_mul, norm_phase', mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  -- the prime `2`
  have h2 : ‖∑ m ∈ ((Icc 1 N).filter (fun m => m.Prime)).filter (fun m => ¬ Odd m), f m‖ ≤
      Real.log 2 := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hnorm]
    have hsub : ((Icc 1 N).filter (fun m => m.Prime)).filter (fun m => ¬ Odd m) ⊆ {2} := by
      intro m hm
      simp only [mem_filter] at hm
      rcases hm.1.2.eq_two_or_odd' with h | h
      · simp [h]
      · exact absurd h hm.2
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)).trans ?_
    simp [ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
  -- the higher prime powers
  have h3 : ‖∑ m ∈ (Icc 1 N).filter (fun m => ¬ m.Prime), f m‖ ≤
      Chebyshev.psi N - Chebyshev.theta N := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp only [hnorm]
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Icc_one_eq_Ioc_zero]
  exact (norm_add_le _ _).trans (add_le_add h2 h3)

lemma lamSum_sub_oddPrimeSum_le {N : ℕ} {X : ℝ} (hX : 2 ≤ X) (hN : (N : ℝ) ≤ 2 * X) (α : ℝ) :
    ‖lamSum N α - oddPrimeSum N α‖ ≤ 18 * Real.sqrt X * Real.log X ^ 2 := by
  refine (lamSum_sub_oddPrimeSum N α).trans ?_
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlX : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
  have hsX : Real.sqrt 2 ≤ Real.sqrt X := Real.sqrt_le_sqrt hX
  have hs2 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
  have hpt : Chebyshev.psi N - Chebyshev.theta N ≤ 8 * Real.sqrt X * Real.log X := by
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp only [Nat.cast_zero, Chebyshev.psi_zero, Chebyshev.theta_zero, sub_zero]
      have : 0 ≤ Real.log X := by linarith
      positivity
    · have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hpos
      refine (Chebyshev.psi_sub_theta_le hN1).trans ?_
      have hsN : Real.sqrt N ≤ 2 * Real.sqrt X := by
        calc Real.sqrt N ≤ Real.sqrt (4 * X) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 * Real.sqrt X := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlN : Real.log N ≤ 2 * Real.log X := by
        calc Real.log N ≤ Real.log (X * X) := Real.log_le_log (by linarith) (by nlinarith)
          _ = 2 * Real.log X := by rw [Real.log_mul (by linarith) (by linarith)]; ring
      have hlN0 : 0 ≤ Real.log N := Real.log_nonneg hN1
      calc 2 * Real.sqrt N * Real.log N ≤ 2 * (2 * Real.sqrt X) * (2 * Real.log X) := by
            apply mul_le_mul (by linarith) hlN hlN0 (by positivity)
        _ = 8 * Real.sqrt X * Real.log X := by ring
  have hA : 8 * Real.sqrt X * Real.log X ≤ 16 * Real.sqrt X * Real.log X ^ 2 := by
    have : Real.log X ≤ 2 * Real.log X ^ 2 := by nlinarith
    have h0 : 0 ≤ 8 * Real.sqrt X := by positivity
    nlinarith
  have hB : Real.log 2 ≤ 2 * Real.sqrt X * Real.log X ^ 2 := by
    have : (0.69 : ℝ) ^ 2 ≤ Real.log X ^ 2 := by nlinarith
    nlinarith
  linarith

lemma inputPrimes_window (X : ℝ) : inputPrimes .window X =
    (allPrimes ⌊2 * X⌋₊).filter (fun p : ℕ => Odd p ∧ X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) < (p : ℝ)) := by
  ext p; simp [inputPrimes]

lemma inputPrimes_prefix (X : ℝ) : inputPrimes .prefix X = (allPrimes ⌊X⌋₊).filter Odd := by
  ext p; simp [inputPrimes]

lemma S_prefix (X α : ℝ) : S .prefix X α = oddPrimeSum ⌊X⌋₊ α := by
  unfold S primeSpectrum oddPrimeSum
  rw [inputPrimes_prefix]

lemma prime_not_lt_iff {y : ℝ} {p : ℕ} (hp : p.Prime) : ¬ (y < (p : ℝ)) ↔ p ≤ ⌊y⌋₊ := by
  rcases le_or_gt 0 y with hy | hy
  · rw [not_lt, Nat.le_floor_iff hy]
  · rw [Nat.floor_of_nonpos hy.le]
    have : (0 : ℝ) ≤ p := by positivity
    constructor
    · intro h; exact absurd (lt_of_lt_of_le hy this) h
    · intro h; exact absurd h (by have := hp.pos; omega)

lemma S_window (X α : ℝ) (hX : 0 ≤ X) :
    S .window X α = oddPrimeSum ⌊2 * X⌋₊ α -
      oddPrimeSum ⌊X - 10 * ((2 ^ bitLength X : ℕ) : ℝ)⌋₊ α := by
  set y := X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) with hy
  have hyX : y ≤ 2 * X := by
    have : (0 : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ) := by positivity
    linarith
  have hN : ⌊y⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor hyX
  set g : ℕ → ℂ := fun p => (Real.log (p : ℝ) : ℂ) * phase ((p : ℝ) * α) with hg
  have hsplit := Finset.sum_filter_add_sum_filter_not ((allPrimes ⌊2 * X⌋₊).filter Odd)
    (fun p : ℕ => y < (p : ℝ)) g
  have e1 : ((allPrimes ⌊2 * X⌋₊).filter Odd).filter (fun p : ℕ => y < (p : ℝ)) =
      (allPrimes ⌊2 * X⌋₊).filter (fun p : ℕ => Odd p ∧ y < (p : ℝ)) := by
    ext p; simp [and_assoc]
  have e2 : ((allPrimes ⌊2 * X⌋₊).filter Odd).filter (fun p : ℕ => ¬ y < (p : ℝ)) =
      (allPrimes ⌊y⌋₊).filter Odd := by
    ext p
    simp only [allPrimes, mem_filter, mem_range]
    constructor
    · rintro ⟨⟨⟨_, hp⟩, ho⟩, hlt⟩
      exact ⟨⟨Nat.lt_succ_of_le ((prime_not_lt_iff hp).1 hlt), hp⟩, ho⟩
    · rintro ⟨⟨hlt, hp⟩, ho⟩
      have := (prime_not_lt_iff (y := y) hp).2 (Nat.lt_succ_iff.1 hlt)
      exact ⟨⟨⟨by omega, hp⟩, ho⟩, this⟩
  unfold S primeSpectrum
  rw [inputPrimes_window, ← hy]
  unfold oddPrimeSum
  rw [← e1, ← e2]
  change _ = (∑ p ∈ (allPrimes ⌊2 * X⌋₊).filter Odd, g p) - _
  rw [← hsplit]
  ring

lemma V_prefix (X β : ℝ) : V .prefix X β = oneSum ⌊X⌋₊ β := rfl

lemma V_window (X β : ℝ) (hX : 0 ≤ X) :
    V .window X β = oneSum ⌊2 * X⌋₊ β - oneSum ⌊X - 10 * ((2 ^ bitLength X : ℕ) : ℝ)⌋₊ β := by
  set y := X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) with hy
  have hyX : y ≤ 2 * X := by
    have : (0 : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ) := by positivity
    linarith
  have hN : ⌊y⌋₊ ≤ ⌊2 * X⌋₊ := Nat.floor_le_floor hyX
  have h := Finset.sum_Ioc_consecutive (fun m => phase ((m : ℝ) * β)) (Nat.zero_le ⌊y⌋₊) hN
  unfold V oneSum modelRange
  simp only [Icc_one_eq_Ioc_zero]
  rw [← hy, ← h]
  abel

/-- **The prime-window estimate from `SignedAdditiveGRH`.** -/
theorem primeAdditiveEstimate_of_grh (w : Layout) (h : DyadicGRH.SignedAdditiveGRH) :
    PrimeAdditiveEstimate w := by
  obtain ⟨C, hC, hG⟩ := h
  refine ⟨2 * C + 36, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with X hX q hq hqX a ha β hβ
  have hX0 : 0 ≤ X := by linarith
  set B := Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 with hB
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hsq : Real.sqrt X ≤ Real.sqrt ((q : ℝ) * X) := Real.sqrt_le_sqrt (by nlinarith)
  have hsb : 1 ≤ Real.sqrt (1 + |β| * X) := by
    rw [Real.one_le_sqrt]; have : 0 ≤ |β| * X := by positivity
    linarith
  have hE : 18 * Real.sqrt X * Real.log X ^ 2 ≤ 18 * B := by
    rw [hB]
    have h0 : 0 ≤ Real.log X ^ 2 := sq_nonneg _
    have h1 : Real.sqrt X ≤ Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) := by
      calc Real.sqrt X ≤ Real.sqrt ((q : ℝ) * X) := hsq
        _ ≤ Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) :=
          le_mul_of_one_le_right (Real.sqrt_nonneg _) hsb
    have := mul_le_mul_of_nonneg_right h1 h0
    nlinarith
  have hGY : ∀ Y : ℝ, 0 ≤ Y → Y ≤ 2 * X →
      ‖lamSum ⌊Y⌋₊ ((a : ℝ) / q + β) - arcCoeff q * oneSum ⌊Y⌋₊ β‖ ≤ C * B := by
    intro Y hY0 hY2
    have := hG X hX Y hY0 hY2 q hq hqX a ha β hβ
    rw [signedPrefixLambda_eq, signedPrefixV_eq] at this
    rw [hB, ← mul_assoc, ← mul_assoc]
    exact this
  have hBnn : 0 ≤ B := by positivity
  cases w
  · -- window
    set y := X - 10 * ((2 ^ bitLength X : ℕ) : ℝ) with hy
    set N₁ := ⌊y⌋₊ with hN₁
    set N₂ := ⌊2 * X⌋₊ with hN₂
    have hN₁le : (N₁ : ℝ) ≤ 2 * X := by
      rcases le_or_gt 0 y with h0 | h0
      · have := Nat.floor_le h0
        have : (0 : ℝ) ≤ ((2 ^ bitLength X : ℕ) : ℝ) := by positivity
        linarith
      · rw [hN₁, Nat.floor_of_nonpos h0.le]; push_cast; linarith
    have hN₂le : (N₂ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    rw [S_window X _ hX0, V_window X β hX0, ← hy, ← hN₁, ← hN₂]
    have g2 := hGY (2 * X) (by linarith) le_rfl
    have g1 := hGY (N₁ : ℝ) (by positivity) hN₁le
    rw [Nat.floor_natCast] at g1
    rw [← hN₂] at g2
    have e2 := lamSum_sub_oddPrimeSum_le hX hN₂le ((a : ℝ) / q + β)
    have e1 := lamSum_sub_oddPrimeSum_le hX hN₁le ((a : ℝ) / q + β)
    have key : oddPrimeSum N₂ ((a : ℝ) / q + β) - oddPrimeSum N₁ ((a : ℝ) / q + β) -
        arcCoeff q * (oneSum N₂ β - oneSum N₁ β) =
        (lamSum N₂ ((a : ℝ) / q + β) - arcCoeff q * oneSum N₂ β) -
        (lamSum N₁ ((a : ℝ) / q + β) - arcCoeff q * oneSum N₁ β) -
        (lamSum N₂ ((a : ℝ) / q + β) - oddPrimeSum N₂ ((a : ℝ) / q + β)) +
        (lamSum N₁ ((a : ℝ) / q + β) - oddPrimeSum N₁ ((a : ℝ) / q + β)) := by ring
    rw [key]
    calc _ ≤ ‖(lamSum N₂ ((a : ℝ) / q + β) - arcCoeff q * oneSum N₂ β) -
          (lamSum N₁ ((a : ℝ) / q + β) - arcCoeff q * oneSum N₁ β) -
          (lamSum N₂ ((a : ℝ) / q + β) - oddPrimeSum N₂ ((a : ℝ) / q + β))‖ +
          ‖lamSum N₁ ((a : ℝ) / q + β) - oddPrimeSum N₁ ((a : ℝ) / q + β)‖ := norm_add_le _ _
      _ ≤ (C * B + C * B + 18 * Real.sqrt X * Real.log X ^ 2) +
          18 * Real.sqrt X * Real.log X ^ 2 := by
          gcongr
          exact norm_sub_le_of_le (norm_sub_le_of_le g2 g1) e2
      _ ≤ (2 * C + 36) * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 := by
          have e : (2 * C + 36) * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 =
              2 * (C * B) + 36 * B := by rw [hB]; ring
          rw [e]; linarith
  · -- prefix
    rw [S_prefix, V_prefix]
    have g := hGY X hX0 (by linarith)
    have e := lamSum_sub_oddPrimeSum_le hX (Nat.floor_le hX0 |>.trans (by linarith)) ((a : ℝ) / q + β)
    have key : oddPrimeSum ⌊X⌋₊ ((a : ℝ) / q + β) - arcCoeff q * oneSum ⌊X⌋₊ β =
        (lamSum ⌊X⌋₊ ((a : ℝ) / q + β) - arcCoeff q * oneSum ⌊X⌋₊ β) -
        (lamSum ⌊X⌋₊ ((a : ℝ) / q + β) - oddPrimeSum ⌊X⌋₊ ((a : ℝ) / q + β)) := by ring
    rw [key]
    calc _ ≤ C * B + 18 * Real.sqrt X * Real.log X ^ 2 := norm_sub_le_of_le g e
      _ ≤ (2 * C + 36) * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 := by
          have e' : (2 * C + 36) * Real.sqrt ((q : ℝ) * X) * Real.sqrt (1 + |β| * X) * Real.log X ^ 2 =
              2 * (C * B) + 36 * B := by rw [hB]; ring
          rw [e']
          have : 0 ≤ C * B := by positivity
          linarith

end

end Erdos10.Explicit.Signed
