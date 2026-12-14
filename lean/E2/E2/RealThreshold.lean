import Mathlib

/-!
# Paper v22, Proposition 10.24 (ii), real-valued relaxation: necessity of the thresholds, `k ≤ 14`

Poisson-limit real relaxation (G1 Proposition B1): a real random variable `X ≥ 1` whose factorial
moments are `E[(X)_j] = μ^j` for `j ≤ k`. `Feasible k μ` says such a law exists.
* `necessity_odd`: for odd `k = 2r − 1 ≤ 13`, `Feasible k μ → μ ≥ (k+1)/2 = r`;
* `necessity_even`: for even `k = 2r ≤ 14`, `Feasible k μ → μ > k/2 = r` (strict).
Certificates: for `n < μ < n+1`, `Λ((x−1)K_n(x)²) = n!·μ^{n+1}(μ−n)(μ−n−1) < 0` where `K_n` is the
Christoffel (kernel) transform of the Charlier polynomials, `μ^{2n+1}(C_{n+1}(x)C_n(1) − C_n(x)C_{n+1}(1))/(x−1)`
up to a power of `μ`; at an integer `μ = j` the same form vanishes, forcing `(x−1)K_{j−1}(x)² = 0`
a.e., which contradicts `Λ((x−1)²K_{j−1}(x)²) > 0`. Kernel proofs (`ring`, `nlinarith`).
-/
namespace Erdos10.E2.RealThreshold

open MeasureTheory Finset

/-- Falling factorial `(x)_j = x(x−1)⋯(x−j+1)`. -/
noncomputable def ff (j : ℕ) (x : ℝ) : ℝ := ∏ i ∈ range j, (x - i)

/-- The real relaxation is feasible at `(k, μ)`: a probability law on `[1, ∞)` with
`E[(X)_j] = μ^j` for all `j ≤ k`. -/
def Feasible (k : ℕ) (μ : ℝ) : Prop :=
  ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ (∀ᵐ x ∂ν, 1 ≤ x) ∧
    (∀ j ≤ k, Integrable (ff j) ν) ∧ (∀ j ≤ k, ∫ x, ff j x ∂ν = μ ^ j)

section
variable {k : ℕ} {μ : ℝ} {ν : Measure ℝ}

theorem integrable_comb (hint : ∀ j ≤ k, Integrable (ff j) ν) (c : ℕ → ℝ) (d : ℕ) (hd : d ≤ k + 1) :
    Integrable (fun x => ∑ j ∈ range d, c j * ff j x) ν := by
  apply integrable_finsetSum
  intro j hj
  exact (hint j (by have := Finset.mem_range.mp hj; omega)).const_mul (c j)

theorem integral_comb (hint : ∀ j ≤ k, Integrable (ff j) ν) (hmom : ∀ j ≤ k, ∫ x, ff j x ∂ν = μ ^ j)
    (c : ℕ → ℝ) (d : ℕ) (hd : d ≤ k + 1) :
    ∫ x, ∑ j ∈ range d, c j * ff j x ∂ν = ∑ j ∈ range d, c j * μ ^ j := by
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul, hmom j (by have := Finset.mem_range.mp hj; omega)]
  · intro j hj
    exact (hint j (by have := Finset.mem_range.mp hj; omega)).const_mul (c j)

end

/-- Certificate polynomial `K_0`. -/
noncomputable def K0 (μ x : ℝ) : ℝ := -1

noncomputable def cK0 (μ : ℝ) : List ℝ := [-1, 1]

noncomputable def wK0 (μ : ℝ) : List ℝ := [1, -1, 1]

theorem K0_id (μ x : ℝ) : (x - 1) * K0 μ x ^ 2 = ∑ j ∈ range 2, (cK0 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK0, K0, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K0_val (μ : ℝ) : ∑ j ∈ range 2, (cK0 μ).getD j 0 * μ ^ j = μ - 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK0, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K0_wid (μ x : ℝ) : (x - 1) ^ 2 * K0 μ x ^ 2 = ∑ j ∈ range 3, (wK0 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK0, K0, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K0_wval (μ : ℝ) : ∑ j ∈ range 3, (wK0 μ).getD j 0 * μ ^ j = μ^2 - μ + 1 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK0, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_1`. -/
noncomputable def K1 (μ x : ℝ) : ℝ := -μ^2 + μ*x - x

noncomputable def cK1 (μ : ℝ) : List ℝ := [-μ^4, μ^4, -2*μ^3 + 4*μ^2 - 4*μ + 2, μ^2 - 2*μ + 1]

noncomputable def wK1 (μ : ℝ) : List ℝ := [μ^4, -μ^4, μ^4 - 2*μ^3 + 4*μ^2 - 4*μ + 2, -2*μ^3 + 6*μ^2 - 8*μ + 4, μ^2 - 2*μ + 1]

theorem K1_id (μ x : ℝ) : (x - 1) * K1 μ x ^ 2 = ∑ j ∈ range 4, (cK1 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK1, K1, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K1_val (μ : ℝ) : ∑ j ∈ range 4, (cK1 μ).getD j 0 * μ ^ j = μ^2*(μ - 2)*(μ - 1) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK1, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K1_wid (μ x : ℝ) : (x - 1) ^ 2 * K1 μ x ^ 2 = ∑ j ∈ range 5, (wK1 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK1, K1, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K1_wval (μ : ℝ) : ∑ j ∈ range 5, (wK1 μ).getD j 0 * μ ^ j = μ^2*(μ^3 - 2*μ^2 + 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK1, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_2`. -/
noncomputable def K2 (μ x : ℝ) : ℝ := -μ^3 + 2*μ^2*x - μ*x^2 - μ*x + 2*x^2 - 4*x

noncomputable def cK2 (μ : ℝ) : List ℝ := [-μ^6, μ^6, -4*μ^5 + 14*μ^4 - 24*μ^3 + 18*μ^2, 6*μ^4 - 28*μ^3 + 54*μ^2 - 48*μ + 12, -4*μ^3 + 19*μ^2 - 32*μ + 20, μ^2 - 4*μ + 4]

noncomputable def wK2 (μ : ℝ) : List ℝ := [μ^6, -μ^6, μ^6 - 4*μ^5 + 14*μ^4 - 24*μ^3 + 18*μ^2, -4*μ^5 + 26*μ^4 - 80*μ^3 + 126*μ^2 - 96*μ + 24, 6*μ^4 - 40*μ^3 + 111*μ^2 - 144*μ + 72, -4*μ^3 + 23*μ^2 - 48*μ + 36, μ^2 - 4*μ + 4]

theorem K2_id (μ x : ℝ) : (x - 1) * K2 μ x ^ 2 = ∑ j ∈ range 6, (cK2 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK2, K2, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K2_val (μ : ℝ) : ∑ j ∈ range 6, (cK2 μ).getD j 0 * μ ^ j = 2*μ^3*(μ - 3)*(μ - 2) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK2, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K2_wid (μ x : ℝ) : (x - 1) ^ 2 * K2 μ x ^ 2 = ∑ j ∈ range 7, (wK2 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK2, K2, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K2_wval (μ : ℝ) : ∑ j ∈ range 7, (wK2 μ).getD j 0 * μ ^ j = 2*μ^3*(μ^3 - 3*μ^2 - 3*μ + 12) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK2, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_3`. -/
noncomputable def K3 (μ x : ℝ) : ℝ := -μ^4 + 3*μ^3*x - 3*μ^2*x^2 + μ*x^3 + 3*μ*x^2 - 10*μ*x - 3*x^3 + 15*x^2 - 18*x

noncomputable def cK3 (μ : ℝ) : List ℝ := [-μ^8, μ^8, -6*μ^7 + 30*μ^6 - 72*μ^5 + 72*μ^4, 15*μ^6 - 106*μ^5 + 315*μ^4 - 432*μ^3 + 192*μ^2, -20*μ^5 + 159*μ^4 - 504*μ^3 + 744*μ^2 - 432*μ + 72, 15*μ^4 - 120*μ^3 + 360*μ^2 - 468*μ + 198, -6*μ^3 + 44*μ^2 - 108*μ + 90, μ^2 - 6*μ + 9]

noncomputable def wK3 (μ : ℝ) : List ℝ := [μ^8, -μ^8, μ^8 - 6*μ^7 + 30*μ^6 - 72*μ^5 + 72*μ^4, -6*μ^7 + 60*μ^6 - 284*μ^5 + 702*μ^4 - 864*μ^3 + 384*μ^2, 15*μ^6 - 166*μ^5 + 792*μ^4 - 1944*μ^3 + 2424*μ^2 - 1296*μ + 216, -20*μ^5 + 219*μ^4 - 984*μ^3 + 2184*μ^2 - 2304*μ + 864, 15*μ^4 - 150*μ^3 + 580*μ^2 - 1008*μ + 648, -6*μ^3 + 50*μ^2 - 144*μ + 144, μ^2 - 6*μ + 9]

theorem K3_id (μ x : ℝ) : (x - 1) * K3 μ x ^ 2 = ∑ j ∈ range 8, (cK3 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK3, K3, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K3_val (μ : ℝ) : ∑ j ∈ range 8, (cK3 μ).getD j 0 * μ ^ j = 6*μ^4*(μ - 4)*(μ - 3) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK3, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K3_wid (μ x : ℝ) : (x - 1) ^ 2 * K3 μ x ^ 2 = ∑ j ∈ range 9, (wK3 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK3, K3, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K3_wval (μ : ℝ) : ∑ j ∈ range 9, (wK3 μ).getD j 0 * μ ^ j = 6*μ^4*(μ^3 - 4*μ^2 - 8*μ + 36) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK3, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_4`. -/
noncomputable def K4 (μ x : ℝ) : ℝ := -μ^5 + 4*μ^4*x - 6*μ^3*x^2 + 2*μ^3*x + 4*μ^2*x^3 - 16*μ^2*x - μ*x^4 - 6*μ*x^3 + 49*μ*x^2 - 66*μ*x + 4*x^4 - 36*x^3 + 104*x^2 - 96*x

noncomputable def cK4 (μ : ℝ) : List ℝ := [-μ^10, μ^10, -8*μ^9 + 52*μ^8 - 160*μ^7 + 200*μ^6, 28*μ^8 - 264*μ^7 + 1048*μ^6 - 1920*μ^5 + 1200*μ^4, -56*μ^7 + 618*μ^6 - 2784*μ^5 + 6048*μ^4 - 5760*μ^3 + 1800*μ^2, 70*μ^6 - 824*μ^5 + 3872*μ^4 - 8800*μ^3 + 9240*μ^2 - 3840*μ + 480, -56*μ^5 + 660*μ^4 - 3008*μ^3 + 6408*μ^2 - 5952*μ + 1824, 28*μ^4 - 312*μ^3 + 1272*μ^2 - 2208*μ + 1296, -8*μ^3 + 79*μ^2 - 256*μ + 272, μ^2 - 8*μ + 16]

noncomputable def wK4 (μ : ℝ) : List ℝ := [μ^10, -μ^10, μ^10 - 8*μ^9 + 52*μ^8 - 160*μ^7 + 200*μ^6, -8*μ^9 + 108*μ^8 - 688*μ^7 + 2296*μ^6 - 3840*μ^5 + 2400*μ^4, 28*μ^8 - 432*μ^7 + 2902*μ^6 - 10272*μ^5 + 19344*μ^4 - 17280*μ^3 + 5400*μ^2, -56*μ^7 + 898*μ^6 - 6080*μ^5 + 21536*μ^4 - 40960*μ^3 + 38760*μ^2 - 15360*μ + 1920, 70*μ^6 - 1104*μ^5 + 7172*μ^4 - 23840*μ^3 + 41280*μ^2 - 33600*μ + 9600, -56*μ^5 + 828*μ^4 - 4880*μ^3 + 14040*μ^2 - 19200*μ + 9600, 28*μ^4 - 368*μ^3 + 1825*μ^2 - 4000*μ + 3200, -8*μ^3 + 87*μ^2 - 320*μ + 400, μ^2 - 8*μ + 16]

theorem K4_id (μ x : ℝ) : (x - 1) * K4 μ x ^ 2 = ∑ j ∈ range 10, (cK4 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK4, K4, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K4_val (μ : ℝ) : ∑ j ∈ range 10, (cK4 μ).getD j 0 * μ ^ j = 24*μ^5*(μ - 5)*(μ - 4) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK4, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K4_wid (μ x : ℝ) : (x - 1) ^ 2 * K4 μ x ^ 2 = ∑ j ∈ range 11, (wK4 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK4, K4, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K4_wval (μ : ℝ) : ∑ j ∈ range 11, (wK4 μ).getD j 0 * μ ^ j = 24*μ^5*(μ^3 - 5*μ^2 - 15*μ + 80) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK4, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_5`. -/
noncomputable def K5 (μ x : ℝ) : ℝ := -μ^6 + 5*μ^5*x - 10*μ^4*x^2 + 5*μ^4*x + 10*μ^3*x^3 - 10*μ^3*x^2 - 20*μ^3*x - 5*μ^2*x^4 + 95*μ^2*x^2 - 150*μ^2*x + μ*x^5 + 10*μ*x^4 - 145*μ*x^3 + 470*μ*x^2 - 456*μ*x - 5*x^5 + 70*x^4 - 355*x^3 + 770*x^2 - 600*x

noncomputable def cK5 (μ : ℝ) : List ℝ := [-μ^12, μ^12, -10*μ^11 + 80*μ^10 - 300*μ^9 + 450*μ^8, 45*μ^10 - 530*μ^9 + 2625*μ^8 - 6000*μ^7 + 4800*μ^6, -120*μ^9 + 1690*μ^8 - 9800*μ^7 + 27800*μ^6 - 36000*μ^5 + 16200*μ^4, 210*μ^8 - 3248*μ^7 + 20500*μ^6 - 64800*μ^5 + 102000*μ^4 - 72000*μ^3 + 17280*μ^2, -252*μ^7 + 4060*μ^6 - 26400*μ^5 + 86100*μ^4 - 142800*μ^3 + 112320*μ^2 - 36000*μ + 3600, 210*μ^6 - 3380*μ^5 + 21550*μ^4 - 67600*μ^3 + 105000*μ^2 - 73200*μ + 17400, -120*μ^5 + 1855*μ^4 - 11000*μ^3 + 30600*μ^2 - 38400*μ + 16800, 45*μ^4 - 640*μ^3 + 3300*μ^2 - 7200*μ + 5400, -10*μ^3 + 124*μ^2 - 500*μ + 650, μ^2 - 10*μ + 25]

noncomputable def wK5 (μ : ℝ) : List ℝ := [μ^12, -μ^12, μ^12 - 10*μ^11 + 80*μ^10 - 300*μ^9 + 450*μ^8, -10*μ^11 + 170*μ^10 - 1360*μ^9 + 5700*μ^8 - 12000*μ^7 + 9600*μ^6, 45*μ^10 - 890*μ^9 + 7695*μ^8 - 35400*μ^7 + 88200*μ^6 - 108000*μ^5 + 48600*μ^4, -120*μ^9 + 2530*μ^8 - 22792*μ^7 + 109800*μ^6 - 295200*μ^5 + 424200*μ^4 - 288000*μ^3 + 69120*μ^2, 210*μ^8 - 4508*μ^7 + 40800*μ^6 - 196800*μ^5 + 532500*μ^4 - 786000*μ^3 + 578880*μ^2 - 180000*μ + 18000, -252*μ^7 + 5320*μ^6 - 46680*μ^5 + 215400*μ^4 - 548400*μ^3 + 742320*μ^2 - 475200*μ + 108000, 210*μ^6 - 4220*μ^5 + 34535*μ^4 - 144600*μ^3 + 319200*μ^2 - 342000*μ + 135000, -120*μ^5 + 2215*μ^4 - 16120*μ^3 + 57000*μ^2 - 96000*μ + 60000, 45*μ^4 - 730*μ^3 + 4416*μ^2 - 11700*μ + 11250, -10*μ^3 + 134*μ^2 - 600*μ + 900, μ^2 - 10*μ + 25]

theorem K5_id (μ x : ℝ) : (x - 1) * K5 μ x ^ 2 = ∑ j ∈ range 12, (cK5 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK5, K5, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K5_val (μ : ℝ) : ∑ j ∈ range 12, (cK5 μ).getD j 0 * μ ^ j = 120*μ^6*(μ - 6)*(μ - 5) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK5, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K5_wid (μ x : ℝ) : (x - 1) ^ 2 * K5 μ x ^ 2 = ∑ j ∈ range 13, (wK5 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK5, K5, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K5_wval (μ : ℝ) : ∑ j ∈ range 13, (wK5 μ).getD j 0 * μ ^ j = 120*μ^6*(μ^3 - 6*μ^2 - 24*μ + 150) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK5, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

/-- Certificate polynomial `K_6`. -/
noncomputable def K6 (μ x : ℝ) : ℝ := -μ^7 + 6*μ^6*x - 15*μ^5*x^2 + 9*μ^5*x + 20*μ^4*x^3 - 30*μ^4*x^2 - 20*μ^4*x - 15*μ^3*x^4 + 30*μ^3*x^3 + 135*μ^3*x^2 - 270*μ^3*x + 6*μ^2*x^5 - 330*μ^2*x^3 + 1260*μ^2*x^2 - 1296*μ^2*x - μ*x^6 - 15*μ*x^5 + 335*μ*x^4 - 1905*μ*x^3 + 4346*μ*x^2 - 3480*μ*x + 6*x^6 - 120*x^5 + 930*x^4 - 3480*x^3 + 6264*x^2 - 4320*x

noncomputable def cK6 (μ : ℝ) : List ℝ := [-μ^14, μ^14, -12*μ^13 + 114*μ^12 - 504*μ^11 + 882*μ^10, 66*μ^12 - 932*μ^11 + 5526*μ^10 - 15120*μ^9 + 14700*μ^8, -220*μ^11 + 3765*μ^10 - 26640*μ^9 + 92940*μ^8 - 151200*μ^7 + 88200*μ^6, 495*μ^10 - 9468*μ^9 + 74700*μ^8 - 300240*μ^7 + 621000*μ^6 - 604800*μ^5 + 211680*μ^4, -792*μ^9 + 16140*μ^8 - 135360*μ^7 + 586620*μ^6 - 1363200*μ^5 + 1635120*μ^4 - 907200*μ^3 + 176400*μ^2, 924*μ^8 - 19368*μ^7 + 166068*μ^6 - 736464*μ^5 + 1769400*μ^4 - 2247840*μ^3 + 1396080*μ^2 - 362880*μ + 30240, -792*μ^7 + 16569*μ^6 - 140112*μ^5 + 605520*μ^4 - 1396800*μ^3 + 1662120*μ^2 - 915840*μ + 177120, 495*μ^6 - 10040*μ^5 + 80640*μ^4 - 321840*μ^3 + 654600*μ^2 - 626400*μ + 216000, -220*μ^5 + 4194*μ^4 - 30600*μ^3 + 105090*μ^2 - 165600*μ + 93600, 66*μ^4 - 1140*μ^3 + 7110*μ^2 - 18720*μ + 17100, -12*μ^3 + 179*μ^2 - 864*μ + 1332, μ^2 - 12*μ + 36]

noncomputable def wK6 (μ : ℝ) : List ℝ := [μ^14, -μ^14, μ^14 - 12*μ^13 + 114*μ^12 - 504*μ^11 + 882*μ^10, -12*μ^13 + 246*μ^12 - 2368*μ^11 + 11934*μ^10 - 30240*μ^9 + 29400*μ^8, 66*μ^12 - 1592*μ^11 + 16821*μ^10 - 95040*μ^9 + 293520*μ^8 - 453600*μ^7 + 264600*μ^6, -220*μ^11 + 5745*μ^10 - 64512*μ^9 + 391740*μ^8 - 1352160*μ^7 + 2572200*μ^6 - 2419200*μ^5 + 846720*μ^4, 495*μ^10 - 13428*μ^9 + 155400*μ^8 - 977040*μ^7 + 3554100*μ^6 - 7420800*μ^5 + 8387280*μ^4 - 4536000*μ^3 + 882000*μ^2, -792*μ^9 + 21684*μ^8 - 251568*μ^7 + 1583028*μ^6 - 5781984*μ^5 + 12251520*μ^4 - 14394240*μ^3 + 8552880*μ^2 - 2177280*μ + 181440, 924*μ^8 - 24912*μ^7 + 282051*μ^6 - 1717248*μ^5 + 6008040*μ^4 - 12025440*μ^3 + 13030920*μ^2 - 6773760*μ + 1270080, -792*μ^7 + 20529*μ^6 - 220432*μ^5 + 1250640*μ^4 - 3971520*μ^3 + 6898920*μ^2 - 5927040*μ + 1905120, 495*μ^6 - 12020*μ^5 + 118386*μ^4 - 597240*μ^3 + 1600410*μ^2 - 2116800*μ + 1058400, -220*μ^5 + 4854*μ^4 - 42000*μ^3 + 176190*μ^2 - 352800*μ + 264600, 66*μ^4 - 1272*μ^3 + 9079*μ^2 - 28224*μ + 31752, -12*μ^3 + 191*μ^2 - 1008*μ + 1764, μ^2 - 12*μ + 36]

theorem K6_id (μ x : ℝ) : (x - 1) * K6 μ x ^ 2 = ∑ j ∈ range 14, (cK6 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK6, K6, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K6_val (μ : ℝ) : ∑ j ∈ range 14, (cK6 μ).getD j 0 * μ ^ j = 720*μ^7*(μ - 7)*(μ - 6) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cK6, List.getD_cons_succ,
    List.getD_cons_zero]
  ring

theorem K6_wid (μ x : ℝ) : (x - 1) ^ 2 * K6 μ x ^ 2 = ∑ j ∈ range 15, (wK6 μ).getD j 0 * ff j x := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK6, K6, ff, Finset.prod_range_succ,
    Finset.prod_range_zero, List.getD_cons_succ, List.getD_cons_zero, Nat.cast_ofNat, Nat.cast_one,
    Nat.cast_zero]
  ring

theorem K6_wval (μ : ℝ) : ∑ j ∈ range 15, (wK6 μ).getD j 0 * μ ^ j = 720*μ^7*(μ^3 - 7*μ^2 - 35*μ + 252) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, wK6, List.getD_cons_succ,
    List.getD_cons_zero]
  ring


/-! ## Generic certificate arguments -/

theorem cert_integral {k : ℕ} {μ : ℝ} {ν : Measure ℝ} (hint : ∀ j ≤ k, Integrable (ff j) ν)
    (hmom : ∀ j ≤ k, ∫ x, ff j x ∂ν = μ ^ j) (f : ℝ → ℝ) (cl : List ℝ) (d : ℕ) (hd : d ≤ k + 1)
    (hf : ∀ x, f x = ∑ j ∈ range d, cl.getD j 0 * ff j x) :
    Integrable f ν ∧ ∫ x, f x ∂ν = ∑ j ∈ range d, cl.getD j 0 * μ ^ j := by
  have hfun : f = fun x => ∑ j ∈ range d, cl.getD j 0 * ff j x := funext hf
  rw [hfun]
  exact ⟨integrable_comb hint _ d hd, integral_comb hint hmom _ d hd⟩

/-- A certificate `Λ((x−1)K²) < 0` refutes feasibility. -/
theorem no_open {k : ℕ} {μ : ℝ} (K : ℝ → ℝ → ℝ) (cl : ℝ → List ℝ) (d : ℕ)
    (hid : ∀ x, (x - 1) * K μ x ^ 2 = ∑ j ∈ range d, (cl μ).getD j 0 * ff j x)
    (hneg : ∑ j ∈ range d, (cl μ).getD j 0 * μ ^ j < 0) (hd : d ≤ k + 1) (hfeas : Feasible k μ) :
    False := by
  obtain ⟨ν, hprob, hsupp, hint, hmom⟩ := hfeas
  obtain ⟨_, hI⟩ := cert_integral hint hmom (fun x => (x - 1) * K μ x ^ 2) (cl μ) d hd hid
  have hnn : 0 ≤ ∫ x, (x - 1) * K μ x ^ 2 ∂ν := by
    apply integral_nonneg_of_ae
    filter_upwards [hsupp] with x hx
    exact mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- At a boundary point: `Λ((x−1)K²) = 0` forces `(x−1)K² = 0` a.e., refuted by
`Λ((x−1)²K²) ≠ 0`. -/
theorem no_boundary {k : ℕ} {μ : ℝ} (K : ℝ → ℝ → ℝ) (cl wl : ℝ → List ℝ) (d dw : ℕ)
    (hid : ∀ x, (x - 1) * K μ x ^ 2 = ∑ j ∈ range d, (cl μ).getD j 0 * ff j x)
    (hwid : ∀ x, (x - 1) ^ 2 * K μ x ^ 2 = ∑ j ∈ range dw, (wl μ).getD j 0 * ff j x)
    (hzero : ∑ j ∈ range d, (cl μ).getD j 0 * μ ^ j = 0)
    (hw : ∑ j ∈ range dw, (wl μ).getD j 0 * μ ^ j ≠ 0) (hd : d ≤ k + 1) (hdw : dw ≤ k + 1)
    (hfeas : Feasible k μ) : False := by
  obtain ⟨ν, hprob, hsupp, hint, hmom⟩ := hfeas
  obtain ⟨hgI, hg⟩ := cert_integral hint hmom (fun x => (x - 1) * K μ x ^ 2) (cl μ) d hd hid
  obtain ⟨_, hh⟩ := cert_integral hint hmom (fun x => (x - 1) ^ 2 * K μ x ^ 2) (wl μ) dw hdw hwid
  have hnn : 0 ≤ᵐ[ν] (fun x => (x - 1) * K μ x ^ 2) := by
    filter_upwards [hsupp] with x hx
    exact mul_nonneg (by linarith) (sq_nonneg _)
  have hae : (fun x => (x - 1) * K μ x ^ 2) =ᵐ[ν] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnn hgI).mp (by rw [hg, hzero])
  have hae2 : (fun x => (x - 1) ^ 2 * K μ x ^ 2) =ᵐ[ν] 0 := by
    filter_upwards [hae] with x hx
    simp only [Pi.zero_apply] at hx ⊢
    have : (x - 1) ^ 2 * K μ x ^ 2 = (x - 1) * ((x - 1) * K μ x ^ 2) := by ring
    rw [this, hx, mul_zero]
  have : ∫ x, (x - 1) ^ 2 * K μ x ^ 2 ∂ν = 0 := by
    rw [integral_congr_ae hae2]; simp
  exact hw (by rw [← hh, this])

theorem at_1 {k : ℕ} {μ : ℝ} (hk : 2 ≤ k) (h : μ = 1) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K0 cK0 wK0 2 3 (K0_id μ) (K0_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K0_val, h]; norm_num
  · rw [K0_wval, h]; norm_num

theorem open_1 {k : ℕ} {μ : ℝ} (hk : 3 ≤ k) (h1 : (1 : ℝ) < μ) (h2 : μ < 2)
    (hfeas : Feasible k μ) : False := by
  apply no_open K1 cK1 4 (K1_id μ) _ (by omega) hfeas
  rw [K1_val]
  have hA : 0 < μ^2 := by positivity
  have hB : (μ - 2) * (μ - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : μ^2*(μ - 2)*(μ - 1) = (μ^2) * ((μ - 2) * (μ - 1)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_2 {k : ℕ} {μ : ℝ} (hk : 4 ≤ k) (h : μ = 2) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K1 cK1 wK1 4 5 (K1_id μ) (K1_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K1_val, h]; norm_num
  · rw [K1_wval, h]; norm_num

theorem open_2 {k : ℕ} {μ : ℝ} (hk : 5 ≤ k) (h1 : (2 : ℝ) < μ) (h2 : μ < 3)
    (hfeas : Feasible k μ) : False := by
  apply no_open K2 cK2 6 (K2_id μ) _ (by omega) hfeas
  rw [K2_val]
  have hA : 0 < 2*μ^3 := by positivity
  have hB : (μ - 3) * (μ - 2) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : 2*μ^3*(μ - 3)*(μ - 2) = (2*μ^3) * ((μ - 3) * (μ - 2)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_3 {k : ℕ} {μ : ℝ} (hk : 6 ≤ k) (h : μ = 3) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K2 cK2 wK2 6 7 (K2_id μ) (K2_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K2_val, h]; norm_num
  · rw [K2_wval, h]; norm_num

theorem open_3 {k : ℕ} {μ : ℝ} (hk : 7 ≤ k) (h1 : (3 : ℝ) < μ) (h2 : μ < 4)
    (hfeas : Feasible k μ) : False := by
  apply no_open K3 cK3 8 (K3_id μ) _ (by omega) hfeas
  rw [K3_val]
  have hA : 0 < 6*μ^4 := by positivity
  have hB : (μ - 4) * (μ - 3) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : 6*μ^4*(μ - 4)*(μ - 3) = (6*μ^4) * ((μ - 4) * (μ - 3)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_4 {k : ℕ} {μ : ℝ} (hk : 8 ≤ k) (h : μ = 4) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K3 cK3 wK3 8 9 (K3_id μ) (K3_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K3_val, h]; norm_num
  · rw [K3_wval, h]; norm_num

theorem open_4 {k : ℕ} {μ : ℝ} (hk : 9 ≤ k) (h1 : (4 : ℝ) < μ) (h2 : μ < 5)
    (hfeas : Feasible k μ) : False := by
  apply no_open K4 cK4 10 (K4_id μ) _ (by omega) hfeas
  rw [K4_val]
  have hA : 0 < 24*μ^5 := by positivity
  have hB : (μ - 5) * (μ - 4) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : 24*μ^5*(μ - 5)*(μ - 4) = (24*μ^5) * ((μ - 5) * (μ - 4)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_5 {k : ℕ} {μ : ℝ} (hk : 10 ≤ k) (h : μ = 5) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K4 cK4 wK4 10 11 (K4_id μ) (K4_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K4_val, h]; norm_num
  · rw [K4_wval, h]; norm_num

theorem open_5 {k : ℕ} {μ : ℝ} (hk : 11 ≤ k) (h1 : (5 : ℝ) < μ) (h2 : μ < 6)
    (hfeas : Feasible k μ) : False := by
  apply no_open K5 cK5 12 (K5_id μ) _ (by omega) hfeas
  rw [K5_val]
  have hA : 0 < 120*μ^6 := by positivity
  have hB : (μ - 6) * (μ - 5) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : 120*μ^6*(μ - 6)*(μ - 5) = (120*μ^6) * ((μ - 6) * (μ - 5)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_6 {k : ℕ} {μ : ℝ} (hk : 12 ≤ k) (h : μ = 6) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K5 cK5 wK5 12 13 (K5_id μ) (K5_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K5_val, h]; norm_num
  · rw [K5_wval, h]; norm_num

theorem open_6 {k : ℕ} {μ : ℝ} (hk : 13 ≤ k) (h1 : (6 : ℝ) < μ) (h2 : μ < 7)
    (hfeas : Feasible k μ) : False := by
  apply no_open K6 cK6 14 (K6_id μ) _ (by omega) hfeas
  rw [K6_val]
  have hA : 0 < 720*μ^7 := by positivity
  have hB : (μ - 7) * (μ - 6) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  have : 720*μ^7*(μ - 7)*(μ - 6) = (720*μ^7) * ((μ - 7) * (μ - 6)) := by ring
  rw [this]; exact mul_neg_of_pos_of_neg hA hB

theorem at_7 {k : ℕ} {μ : ℝ} (hk : 14 ≤ k) (h : μ = 7) (hfeas : Feasible k μ) :
    False := by
  apply no_boundary K6 cK6 wK6 14 15 (K6_id μ) (K6_wid μ) _ _ (by omega) (by omega) hfeas
  · rw [K6_val, h]; norm_num
  · rw [K6_wval, h]; norm_num

theorem ge_one {k : ℕ} {μ : ℝ} (hk : 1 ≤ k) (hfeas : Feasible k μ) : 1 ≤ μ := by
  by_contra hlt
  push Not at hlt
  apply no_open K0 cK0 2 (K0_id μ) _ (by omega) hfeas
  rw [K0_val]; linarith

theorem below {k : ℕ} {μ : ℝ} (r : ℕ) (hr : r ≤ 7) (hk : 2 * r - 1 ≤ k) (hk1 : 1 ≤ k)
    (hfeas : Feasible k μ) (hlt : μ < r) : False := by
  have h1 := ge_one hk1 hfeas
  -- `n = ⌊μ⌋`, `1 ≤ n ≤ r − 1`
  obtain ⟨n, hn1, hn2⟩ : ∃ n : ℕ, (n : ℝ) ≤ μ ∧ μ < n + 1 :=
    ⟨⌊μ⌋₊, Nat.floor_le (by linarith), Nat.lt_floor_add_one μ⟩
  have hnr : n + 1 ≤ r := by
    have : (n : ℝ) < r := lt_of_le_of_lt hn1 hlt
    exact_mod_cast this
  have hn0 : 1 ≤ n := by
    by_contra h0; push Not at h0
    have : n = 0 := by omega
    subst this; simp at hn2; linarith
  have hn6 : n ≤ 6 := by omega
  rcases eq_or_lt_of_le hn1 with heq | hlt'
  · -- boundary `μ = n`
    interval_cases n
    · exact at_1 (by omega) (by rw [← heq]; norm_num) hfeas
    · exact at_2 (by omega) (by rw [← heq]; norm_num) hfeas
    · exact at_3 (by omega) (by rw [← heq]; norm_num) hfeas
    · exact at_4 (by omega) (by rw [← heq]; norm_num) hfeas
    · exact at_5 (by omega) (by rw [← heq]; norm_num) hfeas
    · exact at_6 (by omega) (by rw [← heq]; norm_num) hfeas
  · interval_cases n
    · exact open_1 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas
    · exact open_2 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas
    · exact open_3 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas
    · exact open_4 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas
    · exact open_5 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas
    · exact open_6 (by omega) (by exact_mod_cast hlt') (by exact_mod_cast hn2) hfeas

/-- **Real relaxation, odd `k = 2r − 1 ≤ 13`:** feasibility forces `μ ≥ (k+1)/2`. -/
theorem necessity_odd (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) (hfeas : Feasible (2 * r - 1) μ) :
    ((2 * r - 1 : ℕ) + 1 : ℝ) / 2 ≤ μ := by
  have hk : ((2 * r - 1 : ℕ) + 1 : ℝ) / 2 = r := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hk]
  by_contra hlt
  push Not at hlt
  exact below r hr le_rfl (by omega) hfeas hlt

/-- **Real relaxation, even `k = 2r ≤ 14`:** feasibility forces `μ > k/2` (strictly). -/
theorem necessity_even (r : ℕ) (hr1 : 1 ≤ r) (hr : r ≤ 7) (μ : ℝ) (hfeas : Feasible (2 * r) μ) :
    ((2 * r : ℕ) : ℝ) / 2 < μ := by
  have hk : ((2 * r : ℕ) : ℝ) / 2 = r := by push_cast; ring
  rw [hk]
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · interval_cases r
    · exact at_1 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_2 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_3 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_4 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_5 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_6 (by omega) (by rw [heq]; norm_num) hfeas
    · exact at_7 (by omega) (by rw [heq]; norm_num) hfeas
  · exact below r hr (by omega) (by omega) hfeas hlt


/-! ## Sufficiency for `k ≤ 3` (finite atomic laws) -/

theorem feasible_mono {k k' : ℕ} {μ : ℝ} (h : k' ≤ k) (hf : Feasible k μ) : Feasible k' μ := by
  obtain ⟨ν, h1, h2, h3, h4⟩ := hf
  exact ⟨ν, h1, h2, fun j hj => h3 j (le_trans hj h), fun j hj => h4 j (le_trans hj h)⟩

/-- A finite atomic law with nodes `≥ 1` and the right factorial moments witnesses feasibility. -/
theorem feasible_of_atoms {m k : ℕ} {μ : ℝ} (x w : Fin m → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hsum : ∑ i, w i = 1) (hx : ∀ i, 1 ≤ x i) (hmom : ∀ j ≤ k, ∑ i, w i * ff j (x i) = μ ^ j) :
    Feasible k μ := by
  set ν : Measure ℝ := ∑ i, ENNReal.ofReal (w i) • Measure.dirac (x i) with hν
  have hint : ∀ f : ℝ → ℝ, Continuous f → Integrable f ν := by
    intro f hf
    apply integrable_finsetSum_measure.mpr
    intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)
  have hintg : ∀ f : ℝ → ℝ, ∫ y, f y ∂ν = ∑ i, w i * f (x i) := by
    intro f
    rw [hν, integral_finsetSum_measure]
    · apply Finset.sum_congr rfl
      intro i _
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
    · intro i _
      exact (integrable_dirac (by simp)).smul_measure (by simp)
  have hcont : ∀ j, Continuous (ff j) := by
    intro j; unfold ff
    exact continuous_finsetProd _ (fun i _ => continuous_id.sub continuous_const)
  refine ⟨ν, ⟨?_⟩, ?_, fun j _ => hint _ (hcont j), (fun j hj => by rw [hintg]; exact hmom j hj)⟩
  · rw [hν]
    simp
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hsum, ENNReal.ofReal_one]
  · rw [ae_iff, hν]
    simp [hx]

/-- `k = 1`: feasible iff `μ ≥ 1` (the point mass at `μ`). -/
theorem suff_one (μ : ℝ) (hμ : 1 ≤ μ) : Feasible 1 μ := by
  apply feasible_of_atoms (m := 1) (fun _ => μ) (fun _ => 1) (fun _ => by norm_num) (by simp)
    (fun _ => hμ)
  intro j hj
  interval_cases j <;> simp [ff]

/-- `k = 2`: feasible for every `μ > 1` (atoms `1` and `μ²/(μ−1)`). -/
theorem suff_two (μ : ℝ) (hμ : 1 < μ) : Feasible 2 μ := by
  have h1 : 0 < μ - 1 := by linarith
  have hd : 0 < μ ^ 2 - μ + 1 := by nlinarith
  have hwa : 0 ≤ (μ - 1) ^ 2 / (μ ^ 2 - μ + 1) := by positivity
  have hwa1 : (μ - 1) ^ 2 / (μ ^ 2 - μ + 1) ≤ 1 := by
    rw [div_le_one hd]; nlinarith
  have ha : 1 ≤ μ ^ 2 / (μ - 1) := by rw [le_div_iff₀ h1]; nlinarith
  apply feasible_of_atoms (m := 2) ![1, μ ^ 2 / (μ - 1)]
    ![1 - (μ - 1) ^ 2 / (μ ^ 2 - μ + 1), (μ - 1) ^ 2 / (μ ^ 2 - μ + 1)]
    (fun i => by fin_cases i <;> simp <;> linarith) (by simp [Fin.sum_univ_two])
    (fun i => by fin_cases i <;> simp [ha])
  intro j hj
  have hne : μ - 1 ≠ 0 := h1.ne'
  have hne2 : μ ^ 2 - μ + 1 ≠ 0 := hd.ne'
  interval_cases j <;> simp [ff, Fin.sum_univ_two, Finset.prod_range_succ] <;> field_simp <;> ring

/-- `k = 3`: feasible for every `μ ≥ 2`: Gauss nodes `((2μ+1) ± √(4μ+1))/2` (zeros of the Charlier
polynomial `C₂(x; μ)`). -/
theorem suff_three (μ : ℝ) (hμ : 2 ≤ μ) : Feasible 3 μ := by
  set s := Real.sqrt (4 * μ + 1) with hs
  have hs2 : s ^ 2 = 4 * μ + 1 := Real.sq_sqrt (by linarith)
  have hs0 : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs3 : 3 ≤ s := by
    rw [hs, show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  set xm := (2 * μ + 1 - s) / 2
  set xp := (2 * μ + 1 + s) / 2
  set wm := (s + 1) / (2 * s)
  set wp := (s - 1) / (2 * s)
  have hxm : 1 ≤ xm := by
    -- `2μ − 1 ≥ s` iff `(2μ−1)² ≥ 4μ + 1` iff `μ ≥ 2`
    have : s ≤ 2 * μ - 1 := by nlinarith
    simp only [xm]; linarith
  have hxp : 1 ≤ xp := by simp only [xp]; linarith
  apply feasible_of_atoms (m := 2) ![xm, xp] ![wm, wp]
    (fun i => by
      fin_cases i
      · simp only [Matrix.cons_val_zero, wm]; exact div_nonneg (by linarith) (by linarith)
      · simp only [Matrix.cons_val_one, Matrix.head_cons, wp]
        exact div_nonneg (by linarith) (by linarith))
    (by simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          wm, wp]; field_simp; ring)
    (fun i => by fin_cases i <;> simp [hxm, hxp])
  intro j hj
  have hsne : s ≠ 0 := hs0.ne'
  interval_cases j <;>
    simp only [ff, Fin.sum_univ_two, Finset.prod_range_succ, Finset.prod_range_zero,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, xm, xp, wm, wp, Nat.cast_zero,
      Nat.cast_one, Nat.cast_ofNat] <;> field_simp
  · ring
  · ring
  · linear_combination (2 * s) * hs2
  · linear_combination ((12 * μ - 8) * s) * hs2

/-- **The real threshold, `k ≤ 3`, both directions.** -/
theorem threshold_one (μ : ℝ) : Feasible 1 μ ↔ 1 ≤ μ :=
  ⟨fun h => by have := necessity_odd 1 le_rfl (by norm_num) μ h; norm_num at this; exact this,
   suff_one μ⟩

theorem threshold_two (μ : ℝ) : Feasible 2 μ ↔ 1 < μ :=
  ⟨fun h => by have := necessity_even 1 le_rfl (by norm_num) μ h; norm_num at this; exact this,
   suff_two μ⟩

theorem threshold_three (μ : ℝ) : Feasible 3 μ ↔ 2 ≤ μ :=
  ⟨fun h => by have := necessity_odd 2 (by norm_num) (by norm_num) μ h; norm_num at this; exact this,
   suff_three μ⟩

/-- `k = 4`: feasible for every `μ > 2`: Gauss–Radau nodes `1` and `((2μ²−μ−4) ± √D)/(2(μ−2))`,
`D = 4μ³ − 15μ² + 8μ + 16` (zeros of the Christoffel kernel polynomial `K₂(x; μ)`). -/
theorem suff_four (μ : ℝ) (hμ : 2 < μ) : Feasible 4 μ := by
  set D := 4 * μ ^ 3 - 15 * μ ^ 2 + 8 * μ + 16 with hD
  have ha : 0 < μ - 2 := by linarith
  have hDpos : 0 < D := by
    have : D = 4 * (μ - 2) ^ 3 + 9 * (μ - 2) ^ 2 - 4 * (μ - 2) + 4 := by rw [hD]; ring
    rw [this]; nlinarith [sq_nonneg (3 * (μ - 2) - 2 / 3), pow_pos ha 3]
  set s := Real.sqrt D with hs
  have hs2 : s ^ 2 = D := Real.sq_sqrt hDpos.le
  have hs0 : 0 < s := Real.sqrt_pos.mpr hDpos
  set c := μ ^ 3 - 2 * μ ^ 2 + 2 * μ + 2 with hcdef
  have hc : 0 < c := by nlinarith
  set u := μ ^ 3 - 2 * μ ^ 2 + 2 with hudef
  set v := 3 * μ ^ 4 - 14 * μ ^ 3 + 20 * μ ^ 2 - 2 * μ - 8 with hvdef
  have hu : 0 < u := by nlinarith
  have hsu : 0 < s * u := mul_pos hs0 hu
  have hprod : 0 < (s * u - v) * (s * u + v) := by
    have : (s * u - v) * (s * u + v) = 4 * μ ^ 2 * (μ - 2) ^ 4 * c := by
      have : (s * u - v) * (s * u + v) = s ^ 2 * u ^ 2 - v ^ 2 := by ring
      rw [this, hs2, hD, hudef, hvdef, hcdef]; ring
    rw [this]; have : 0 < μ := by linarith
    positivity
  have hwp : 0 < s * u - v := by nlinarith
  have hwm : 0 < s * u + v := by nlinarith
  have hs_up : s < 2 * μ ^ 2 - 3 * μ := by
    have h1 : 0 < 2 * μ ^ 2 - 3 * μ := by nlinarith
    have h2 : s ^ 2 < (2 * μ ^ 2 - 3 * μ) ^ 2 := by
      rw [hs2, hD]; nlinarith [mul_pos ha hc]
    nlinarith
  set P := 2 * μ ^ 2 - μ - 4 with hP
  set xm := (P - s) / (2 * (μ - 2))
  set xp := (P + s) / (2 * (μ - 2))
  have hxm : 1 ≤ xm := by
    rw [le_div_iff₀ (by linarith)]; simp only [P]; linarith
  have hxp : 1 ≤ xp := by
    rw [le_div_iff₀ (by linarith)]; simp only [P]; nlinarith
  have hsne : s ≠ 0 := hs0.ne'
  have hane : μ - 2 ≠ 0 := ha.ne'
  have hcne : c ≠ 0 := hc.ne'
  apply feasible_of_atoms (m := 3) ![1, xm, xp]
    ![2 * μ / c, (s * u + v) / (2 * s * c), (s * u - v) / (2 * s * c)]
    (fun i => by
      fin_cases i
      · simp only [Matrix.cons_val_zero]; exact div_nonneg (by linarith) hc.le
      · simp only [Matrix.cons_val_one, Matrix.head_cons]
        exact div_nonneg hwm.le (by positivity)
      · simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact div_nonneg hwp.le (by positivity))
    ?_ (fun i => by fin_cases i <;> simp [hxm, hxp])
  · intro j hj
    interval_cases j
    · simp only [ff, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, xm, xp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      linear_combination (0 : ℝ) * hs2
    · simp only [ff, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, xm, xp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      linear_combination (0 : ℝ) * hs2
    · simp only [ff, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, xm, xp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      linear_combination (2*μ^3*s - 4*μ^2*s + 4*s) * hs2
    · simp only [ff, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, xm, xp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      linear_combination (12*μ^5*s - 48*μ^4*s + 64*μ^3*s - 16*μ^2*s - 32*μ*s + 16*s) * hs2
    · simp only [ff, Fin.sum_univ_three, Finset.prod_range_succ, Finset.prod_range_zero,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, xm, xp, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
      field_simp
      linear_combination (48*μ^7*s - 328*μ^6*s + 926*μ^5*s - 1292*μ^4*s + 2*μ^3*s^3 + 720*μ^3*s - 4*μ^2*s^3 + 220*μ^2*s - 416*μ*s + 4*s^3 + 128*s) * hs2
  · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    field_simp
    ring

theorem threshold_four (μ : ℝ) : Feasible 4 μ ↔ 2 < μ :=
  ⟨fun h => by have := necessity_even 2 (by norm_num) (by norm_num) μ h; norm_num at this; exact this,
   suff_four μ⟩

end Erdos10.E2.RealThreshold
