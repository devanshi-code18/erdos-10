import E2.WG5

/-!
# Proposition 6.16(ii), part 6: the factorization of the digit generating function

`Pz χ n z = Σ_{t<2^K} z^{wt t} χ(n − t)`. If `χ` has period `2^J`, `J = r + s ≤ K`, `1 ≤ r`, and
`χ(1 + 2^r h) = e(k h / 2^s)`, then (`factor`)
`Pz χ n z = (1 + z)^{K−J} Σ_{u<2^r} z^{wt u} χ(n − u) Π_{i<s} (1 + z Z_i(ℓ_u))`, `ℓ_u = freq (n − u)`.
Each factor satisfies `|1 + y w| ≤ (1 + y) exp(−β(1−β)(1 − Re w))` for `|w| = 1`, `y = β/(1−β)`
(`factor_le`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks Erdos10.E2.Weight Erdos10.E2.Equiv

theorem sum_split {M : Type*} [AddCommMonoid M] (a b : ℕ) (f : ℕ → M) :
    ∑ t ∈ range (2 ^ (a + b)), f t = ∑ u ∈ range (2 ^ a), ∑ t' ∈ range (2 ^ b), f (u + 2 ^ a * t') := by
  rw [← Finset.sum_product']
  symm
  apply Finset.sum_nbij' (fun p => p.1 + 2 ^ a * p.2) (fun t => (t % 2 ^ a, t / 2 ^ a))
  · intro p hp
    simp only [mem_coe, mem_product, mem_range] at hp ⊢
    have : 2 ^ a * p.2 + 2 ^ a ≤ 2 ^ a * 2 ^ b := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hp.2
    rw [pow_add]; omega
  · intro t ht
    simp only [mem_coe, mem_product, mem_range] at ht ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_add]; exact ht
  · intro p hp
    simp only [mem_coe, mem_product, mem_range] at hp
    ext
    · simp only; rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.1]
    · simp only; rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hp.1, zero_add]
  · intro t _
    simp only; exact Nat.mod_add_div t (2 ^ a)
  · intro p _; rfl

variable {K : ℕ}

/-- The digit generating function of the character. -/
noncomputable def Pz (χ : DirichletCharacter ℂ (2 ^ K)) (n : ℕ) (z : ℂ) : ℂ :=
  ∑ t ∈ range (2 ^ K), z ^ wt t * χ (((n : ℤ) - t : ℤ) : ZMod (2 ^ K))

theorem factor (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (n r s k : ℕ) (hr : 1 ≤ r)
    (hJK : r + s ≤ K) (hJ : Per χ (r + s))
    (hk : ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s)) (z : ℂ) :
    Pz χ n z = (1 + z) ^ (K - (r + s)) * ∑ u ∈ range (2 ^ r), z ^ wt u * χ (((n : ℤ) - u : ℤ) : ZMod (2 ^ K)) *
      ∏ i ∈ range s, (1 + z * orb s (freq (r + s) s k ((n : ℤ) - u)) i) := by
  unfold Pz
  have hK' : K = r + (s + (K - (r + s))) := by omega
  have hsp := sum_split r (s + (K - (r + s)))
    (fun t => z ^ wt t * χ (((n : ℤ) - t : ℤ) : ZMod (2 ^ K)))
  rw [← hK'] at hsp
  rw [hsp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  have hu' : u < 2 ^ r := Finset.mem_range.mp hu
  rw [sum_split s (K - (r + s))]
  set ℓ := freq (r + s) s k ((n : ℤ) - u)
  -- each term
  have hterm : ∀ v ∈ range (2 ^ s), ∀ w ∈ range (2 ^ (K - (r + s))),
      z ^ wt (u + 2 ^ r * (v + 2 ^ s * w)) * χ (((n : ℤ) - ((u + 2 ^ r * (v + 2 ^ s * w) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ K)) =
        z ^ wt u * χ (((n : ℤ) - u : ℤ) : ZMod (2 ^ K)) * ((z ^ wt v * ee ((ℓ : ℝ) / 2 ^ s * v)) * z ^ wt w) := by
    intro v hv w hw
    have hv' : v < 2 ^ s := Finset.mem_range.mp hv
    have hvw : v + 2 ^ s * w < 2 ^ (s + (K - (r + s))) := by
      have hw' := Finset.mem_range.mp hw
      have : 2 ^ s * w + 2 ^ s ≤ 2 ^ s * 2 ^ (K - (r + s)) := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hw'
      rw [pow_add]; omega
    rw [wt_add_shift r u _ hu', wt_add_shift s v w hv', pow_add, pow_add]
    -- the character value
    have hper : χ (((n : ℤ) - ((u + 2 ^ r * (v + 2 ^ s * w) : ℕ) : ℤ) : ℤ) : ZMod (2 ^ K)) =
        χ ((((n : ℤ) - u) - 2 ^ r * v : ℤ) : ZMod (2 ^ K)) := by
      apply hJ; refine ⟨-(w : ℤ), ?_⟩; push_cast; rw [pow_add]; ring
    rw [hper]
    by_cases hodd : 2 ∣ ((n : ℤ) - u)
    · have h1 : 2 ∣ ((n : ℤ) - u) - 2 ^ r * v :=
        dvd_sub hodd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      rw [chi_even χ hK _ h1, chi_even χ hK _ hodd]; ring
    · rw [twist χ r s k hJ hk _ hodd v]
      have : ee ((freq (r + s) s k ((n : ℤ) - u) : ℝ) * ((v : ℤ) : ℝ) / 2 ^ s) = ee ((ℓ : ℝ) / 2 ^ s * v) := by
        congr 1; push_cast; ring
      rw [this]; ring
  rw [Finset.sum_congr rfl (fun v hv => Finset.sum_congr rfl (fun w hw => hterm v hv w hw))]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  have hw : ∑ w ∈ range (2 ^ (K - (r + s))), z ^ wt w = (1 + z) ^ (K - (r + s)) := by
    have := sum_wt_ee (K - (r + s)) z 0
    simp only [zero_mul, mul_zero] at this
    have e0 : ee 0 = 1 := by simp [ee]
    simp only [e0, mul_one, Finset.prod_const, Finset.card_range] at this; exact this
  have hv : ∑ v ∈ range (2 ^ s), z ^ wt v * ee ((ℓ : ℝ) / 2 ^ s * v) =
      ∏ i ∈ range s, (1 + z * orb s ℓ i) := by
    rw [sum_wt_ee s z ((ℓ : ℝ) / 2 ^ s)]
    apply Finset.prod_congr rfl; intro i _
    unfold orb; congr 3; push_cast; ring
  rw [hw, hv]; ring

/-- `|1 + y w| ≤ (1 + y) exp(−(y/(1+y)²)(1 − Re w))` for `|w| = 1`, `y ≥ 0`. -/
theorem factor_le (y : ℝ) (hy : 0 ≤ y) (w : ℂ) (hw : ‖w‖ = 1) :
    ‖1 + (y : ℂ) * w‖ ≤ (1 + y) * Real.exp (-(y / (1 + y) ^ 2 * (1 - w.re))) := by
  have h1y : 0 < 1 + y := by linarith
  have hre : w.re ≤ 1 := (Complex.re_le_norm w).trans (le_of_eq hw)
  have hsq : ‖1 + (y : ℂ) * w‖ ^ 2 = (1 + y) ^ 2 * (1 - 2 * (y / (1 + y) ^ 2) * (1 - w.re)) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hn : w.re * w.re + w.im * w.im = 1 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hw]; norm_num
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp
    nlinarith [hn]
  have hu : 0 ≤ 2 * (y / (1 + y) ^ 2) * (1 - w.re) := by
    apply mul_nonneg (by positivity); linarith
  have hexp : 1 - 2 * (y / (1 + y) ^ 2) * (1 - w.re) ≤ Real.exp (-(2 * (y / (1 + y) ^ 2) * (1 - w.re))) := by
    have := Real.add_one_le_exp (-(2 * (y / (1 + y) ^ 2) * (1 - w.re))); linarith
  have hrhs : ((1 + y) * Real.exp (-(y / (1 + y) ^ 2 * (1 - w.re)))) ^ 2 =
      (1 + y) ^ 2 * Real.exp (-(2 * (y / (1 + y) ^ 2) * (1 - w.re))) := by
    rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hle : ‖1 + (y : ℂ) * w‖ ^ 2 ≤ ((1 + y) * Real.exp (-(y / (1 + y) ^ 2 * (1 - w.re)))) ^ 2 := by
    rw [hsq, hrhs]; exact mul_le_mul_of_nonneg_left hexp (by positivity)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hle

end Erdos10.E2.WG
