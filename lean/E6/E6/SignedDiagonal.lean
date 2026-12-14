import E6.SignedPNT
import E6.SignedSeed

/-! # The logarithmic diagonal follows from the ordinary prime number theorem -/

namespace Erdos10.Explicit.Signed

open Filter Finset MeasureTheory
open scoped Classical Topology

noncomputable section

lemma window_primes_eq (X : ℝ) (hX : 0≤X-10*((2^bitLength X:ℕ):ℝ)) :
    inputPrimes .window X = oddPrimePrefix (2*X) \ oddPrimePrefix (X-10*((2^bitLength X:ℕ):ℝ)) := by
  have h₂ : 0≤2*X := by linarith [show 0≤((2^bitLength X:ℕ):ℝ) by positivity]
  ext p
  rw [Finset.mem_sdiff,mem_oddPrimePrefix h₂,mem_oddPrimePrefix hX]
  simp only [inputPrimes,allPrimes,mem_filter,mem_range,Nat.lt_succ_iff,Nat.le_floor_iff h₂]
  constructor
  · rintro ⟨⟨hp,hpr⟩,ho,hs⟩
    exact ⟨⟨hpr,ho,hp⟩,fun h => (not_le.mpr hs) h.2.2⟩
  · rintro ⟨⟨hpr,ho,hp⟩,hn⟩
    exact ⟨⟨hp,hpr⟩,ho,lt_of_not_ge (fun he => hn ⟨hpr,ho,he⟩)⟩

lemma prefix_primes_eq (X : ℝ) : inputPrimes .prefix X = oddPrimePrefix X := by
  ext p
  simp [inputPrimes,oddPrimePrefix]

lemma total_log_le (w : Layout) (hPNT : PrimeNumberInput) :
    ∀ η > 0, ∀ᶠ X : ℝ in atTop, (∑ p∈inputPrimes w X, Real.log (p:ℝ))≤(1+η)*X := by
  intro η hη
  let δ := min (1/20:ℝ) (η/40)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  filter_upwards [eventually_shift_small δ hδ,endpoint_pnt hPNT (show 0<η/16 by positivity),
    eventually_ge_atTop (0:ℝ)] with X hsmall hp hX
  let H : ℝ := 10*((2^bitLength X:ℕ):ℝ)
  have hH : 0≤H := by dsimp [H]; positivity
  have hH₁ : H≤X/2 := by
    have h := mul_le_mul_of_nonneg_right (min_le_left (1/20:ℝ) (η/40)) hX
    dsimp [H]
    linarith [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)]
  have hH₂ : H≤η*X/4 := by
    have h := mul_le_mul_of_nonneg_right (min_le_right (1/20:ℝ) (η/40)) hX
    dsimp [H]
    linarith [mul_le_mul_of_nonneg_left hsmall (show (0:ℝ)≤10 by norm_num)]
  cases w
  · have hu := (abs_le.mp (hp (2*X) (by linarith) le_rfl)).2
    have hb := (abs_le.mp (hp (X-H) (by linarith) (by linarith))).1
    rw [window_primes_eq X (by change 0≤X-H; linarith)]
    change (∑ p∈oddPrimePrefix (2*X) \ oddPrimePrefix (X-H), Real.log (p:ℝ))≤_
    have hs : (∑ p∈oddPrimePrefix (2*X) \ oddPrimePrefix (X-H), Real.log (p:ℝ))+
        thetaOdd (X-H)=thetaOdd (2*X) := Finset.sum_sdiff (prefix_subset (by linarith) (by linarith))
    linarith only [hu,hb,hH₂,hs,mul_nonneg hη.le hX]
  · have hb := (abs_le.mp (hp X (by linarith) (by linarith))).2
    rw [prefix_primes_eq]
    change thetaOdd X≤_
    linarith only [hb,mul_nonneg hη.le hX]

lemma prime_log_le (w : Layout) {X : ℝ} (hX : 1≤X) {p : ℕ} (hp : p∈inputPrimes w X) :
    Real.log (p:ℝ)≤Real.log (2*X) := by
  have hpr := (inputPrime_odd_prime hp).1
  have hₚ : (p:ℝ)≤2*X := by
    have h := (mem_filter.mp (inputPrime_subset w X hp)).1
    cases w
    · exact (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_lt_succ (mem_range.mp h))
    · have hpX : (p:ℝ)≤X := (Nat.le_floor_iff (by linarith)).mp (Nat.le_of_lt_succ (mem_range.mp h))
      linarith
  exact Real.log_le_log (by exact_mod_cast hpr.pos) hₚ

theorem log_diagonal_of_pnt (w : Layout) (hPNT : PrimeNumberInput) : LogDiagonalInput w := by
  intro ε hε
  let δ := min 1 (ε/3)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ₁ : δ≤1 := min_le_left _ _
  have hδ₂ : δ≤ε/3 := min_le_right _ _
  have hcoeff : (1+δ)^2≤1+ε := by nlinarith only [hδ₂,mul_nonneg hδ.le (sub_nonneg.mpr hδ₁)]
  filter_upwards [total_log_le w hPNT δ hδ,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.log 2/δ)] with X hsum hX hlog
  have hX₀ : 0<X := by linarith
  have hlogX : 0≤Real.log X := Real.log_nonneg hX
  have hpw : Real.log (2*X)≤(1+δ)*Real.log X := by
    rw [Real.log_mul (by norm_num) hX₀.ne']
    have h := (div_le_iff₀ hδ).1 hlog
    nlinarith only [h]
  calc
    _ ≤ ∑ p∈inputPrimes w X,((1+δ)*Real.log X)*Real.log (p:ℝ) := by
      apply sum_le_sum
      intro p hp
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right ((prime_log_le w hX hp).trans hpw) (Real.log_natCast_nonneg _)
    _ = ((1+δ)*Real.log X)*(∑ p∈inputPrimes w X,Real.log (p:ℝ)) := by rw [mul_sum]
    _ ≤ ((1+δ)*Real.log X)*((1+δ)*X) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1+δ)^2*(X*Real.log X) := by ring
    _ ≤ _ := by convert mul_le_mul_of_nonneg_right hcoeff (show 0≤X*Real.log X by positivity) using 1; ring

end
end Erdos10.Explicit.Signed
