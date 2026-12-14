import E2.WG7

/-!
# Proposition 6.16(ii), part 8: the bound on the generating function on `|z| = y`

With `y = β/(1−β)`, `c = β(1−β)`, `ρ = (1+2δ)^{−1/2}` and `D = D2(δ‖β)`, for a character of
conductor `2^{r+s}` (`s ≤ r ≤ s + 1`, `r + s ≤ K`):
`|Pz χ n (y e(φ))| ≤ (1+y)^K (e^{2c} e^{−c(1−ρ)s} + 9·2^D·2^{−sD})` (`Pz_bound`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.WG

open Erdos10.E2.Blocks Erdos10.E2.Weight

variable {K : ℕ}

theorem norm_ee_mul_orb (φ : ℝ) (s ℓ i : ℕ) : ‖ee φ * orb s ℓ i‖ = 1 := by
  rw [norm_mul, norm_ee, norm_orb, one_mul]

/-- The product along a good orbit. -/
theorem prod_good (s ℓ : ℕ) (hs : 1 ≤ s) (δ β : ℝ) (hδ : 0 < δ) (hβ0 : 0 < β) (hβ1 : β < 1)
    (hT : δ * s ≤ trans s ℓ) (φ : ℝ) :
    ‖∏ i ∈ range s, (1 + ((β / (1 - β) : ℝ) : ℂ) * ee φ * orb s ℓ i)‖ ≤
      (1 + β / (1 - β)) ^ s * (Real.exp (2 * (β * (1 - β))) *
        Real.exp (-(β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) * s))) := by
  set y := β / (1 - β) with hydef
  have h1β : 0 < 1 - β := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hc : y / (1 + y) ^ 2 = β * (1 - β) := by rw [hydef]; field_simp; ring
  set c := β * (1 - β) with hcdef
  have hc0 : 0 ≤ c := by positivity
  set S1 := ∑ i ∈ range s, orb s ℓ i with hS1
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  -- factor bounds
  have hfac : ∀ i ∈ range s, ‖1 + (y : ℂ) * ee φ * orb s ℓ i‖ ≤
      (1 + y) * Real.exp (-(c * (1 - (ee φ * orb s ℓ i).re))) := by
    intro i _
    rw [mul_assoc, ← hc]; exact factor_le y hy0 _ (norm_ee_mul_orb φ s ℓ i)
  rw [norm_prod]
  refine (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) hfac).trans ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Real.exp_add, Real.exp_le_exp]
  -- `Σ (1 − Re w_i) ≥ s − |S1|`
  have hsum : (s : ℝ) - ‖S1‖ ≤ ∑ i ∈ range s, (1 - (ee φ * orb s ℓ i).re) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      ← Complex.re_sum, ← Finset.mul_sum]
    have := Complex.re_le_norm (ee φ * S1)
    rw [norm_mul, norm_ee, one_mul] at this
    linarith
  -- `|S1| ≤ (s + 2) ρ`
  have horb := orbit_bound s ℓ hs δ hT
  set ρ := 1 / Real.sqrt (1 + 2 * δ) with hρ
  have hsq : 0 < Real.sqrt (1 + 2 * δ) := Real.sqrt_pos.mpr (by linarith)
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ, div_le_one hsq]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hR : ‖S1‖ ≤ (s + 2) * ρ := by
    have h1 : ‖S1 / s‖ ^ 2 * (Real.sqrt (1 + 2 * δ)) ^ 2 ≤ (1 + 2 / s) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; exact horb
    have h2 : ‖S1 / s‖ * Real.sqrt (1 + 2 * δ) ≤ 1 + 2 / s := by
      rw [← mul_pow] at h1
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp h1
    rw [norm_div, Complex.norm_natCast] at h2
    rw [hρ, mul_one_div, le_div_iff₀ hsq]
    have : ‖S1‖ * Real.sqrt (1 + 2 * δ) = s * (‖S1‖ / s * Real.sqrt (1 + 2 * δ)) := by
      field_simp
    rw [this]
    calc (s : ℝ) * (‖S1‖ / s * Real.sqrt (1 + 2 * δ)) ≤ s * (1 + 2 / s) :=
          mul_le_mul_of_nonneg_left h2 hs0.le
      _ = s + 2 := by field_simp
  have hkey : (s : ℝ) * (1 - ρ) - 2 ≤ ∑ i ∈ range s, (1 - (ee φ * orb s ℓ i).re) := by
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hkey hc0
  rw [Finset.mul_sum] at h3
  have e : ∑ x ∈ range s, -(c * (1 - (ee φ * orb s ℓ x).re)) =
      -(∑ x ∈ range s, c * (1 - (ee φ * orb s ℓ x).re)) := Finset.sum_neg_distrib _
  rw [e]
  nlinarith

theorem prod_trivial (s ℓ : ℕ) (y : ℝ) (hy : 0 ≤ y) (φ : ℝ) :
    ‖∏ i ∈ range s, (1 + (y : ℂ) * ee φ * orb s ℓ i)‖ ≤ (1 + y) ^ s := by
  rw [norm_prod]
  calc ∏ i ∈ range s, ‖1 + (y : ℂ) * ee φ * orb s ℓ i‖ ≤ ∏ _i ∈ range s, (1 + y) := by
        apply Finset.prod_le_prod₀ (fun i _ => norm_nonneg _)
        intro i _
        calc ‖1 + (y : ℂ) * ee φ * orb s ℓ i‖ ≤ ‖(1 : ℂ)‖ + ‖(y : ℂ) * ee φ * orb s ℓ i‖ := norm_add_le _ _
          _ = 1 + y := by
              rw [norm_one, mul_assoc, norm_mul, norm_ee_mul_orb, mul_one, Complex.norm_real,
                Real.norm_eq_abs, abs_of_nonneg hy]
    _ = (1 + y) ^ s := by rw [Finset.prod_const, Finset.card_range]

/-- **The bound on `|Pz|` on the circle `|z| = y`.** -/
theorem Pz_bound (χ : DirichletCharacter ℂ (2 ^ K)) (hK : 1 ≤ K) (n r s k : ℕ) (hs : 1 ≤ s)
    (hsr : s ≤ r) (hrs : r ≤ s + 1) (hJK : r + s ≤ K) (hJ : Per χ (r + s))
    (hk : ∀ h : ℤ, χ ((1 + 2 ^ r * h : ℤ) : ZMod (2 ^ K)) = ee ((k : ℝ) * h / 2 ^ s)) (hkodd : ¬ 2 ∣ k)
    (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) (φ : ℝ) :
    ‖Pz χ n (((β / (1 - β) : ℝ) : ℂ) * ee φ)‖ ≤ (1 + β / (1 - β)) ^ K *
      (Real.exp (2 * (β * (1 - β))) * Real.exp (-(β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) * s)) +
        9 * (2 : ℝ) ^ (D2 δ β) * (2 : ℝ) ^ (-(s * D2 δ β))) := by
  set y := β / (1 - β) with hydef
  have hβ0 : 0 < β := lt_trans hδ hδβ
  have h1β : 0 < 1 - β := by linarith
  have hy0 : 0 ≤ y := by positivity
  have hr : 1 ≤ r := le_trans hs hsr
  set G := Real.exp (2 * (β * (1 - β))) * Real.exp (-(β * (1 - β) * (1 - 1 / Real.sqrt (1 + 2 * δ)) * s))
  have hG0 : 0 ≤ G := by positivity
  set z : ℂ := (y : ℂ) * ee φ with hz
  have hzn : ‖z‖ = y := by rw [hz, norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy0]
  rw [factor χ hK n r s k hr hJK hJ hk z]
  set ℓ : ℕ → ℕ := fun u => freq (r + s) s k ((n : ℤ) - u)
  set term : ℕ → ℂ := fun u => z ^ wt u * χ (((n : ℤ) - u : ℤ) : ZMod (2 ^ K)) *
      ∏ i ∈ range s, (1 + z * orb s (ℓ u) i)
  -- pointwise bounds
  set Good := (range (2 ^ r)).filter (fun u : ℕ => ¬ 2 ∣ ((n : ℤ) - (u : ℤ)) ∧
      ¬ (trans s (ℓ u) : ℝ) ≤ δ * s)
  set Bad := (range (2 ^ r)).filter (fun u : ℕ => ¬ 2 ∣ ((n : ℤ) - (u : ℤ)) ∧
      (trans s (ℓ u) : ℝ) ≤ δ * s)
  set Even := (range (2 ^ r)).filter (fun u : ℕ => 2 ∣ ((n : ℤ) - (u : ℤ)))
  have hpart : ∑ u ∈ range (2 ^ r), ‖term u‖ = ∑ u ∈ Good, ‖term u‖ + ∑ u ∈ Bad, ‖term u‖ + ∑ u ∈ Even, ‖term u‖ := by
    rw [← Finset.sum_filter_add_sum_filter_not (range (2 ^ r)) (fun u : ℕ => 2 ∣ ((n : ℤ) - (u : ℤ))),
      ← Finset.sum_filter_add_sum_filter_not ((range (2 ^ r)).filter (fun u : ℕ => ¬ 2 ∣ ((n : ℤ) - (u : ℤ))))
        (fun u => (trans s (ℓ u) : ℝ) ≤ δ * s)]
    simp only [Finset.filter_filter, Good, Bad, Even]
    ring
  have hEven : ∑ u ∈ Even, ‖term u‖ = 0 := by
    apply Finset.sum_eq_zero; intro u hu
    simp only [Even, mem_filter] at hu
    simp only [term]; rw [chi_even χ hK _ hu.2]; simp
  have hzpow : ∀ u, ‖z ^ wt u‖ = y ^ wt u := fun u => by rw [norm_pow, hzn]
  have hGood : ∑ u ∈ Good, ‖term u‖ ≤ (1 + y) ^ r * ((1 + y) ^ s * G) := by
    calc ∑ u ∈ Good, ‖term u‖ ≤ ∑ u ∈ Good, y ^ wt u * ((1 + y) ^ s * G) := by
          apply Finset.sum_le_sum; intro u hu
          simp only [Good, mem_filter, not_le] at hu
          simp only [term]
          rw [norm_mul, norm_mul, hzpow, norm_chi_odd χ _ hu.2.1, mul_one]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := prod_good s (ℓ u) hs δ β hδ hβ0 (by linarith) hu.2.2.le φ
          simp only [hz, ← mul_assoc]
          exact this
      _ ≤ ∑ u ∈ range (2 ^ r), y ^ wt u * ((1 + y) ^ s * G) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (1 + y) ^ r * ((1 + y) ^ s * G) := by rw [← Finset.sum_mul, sum_wt_pow]
  have hBad : ∑ u ∈ Bad, ‖term u‖ ≤ (1 + y) ^ s * (9 * ((1 + y) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)))) := by
    calc ∑ u ∈ Bad, ‖term u‖ ≤ ∑ u ∈ Bad, y ^ wt u * (1 + y) ^ s := by
          apply Finset.sum_le_sum; intro u hu
          simp only [Bad, mem_filter] at hu
          simp only [term]
          rw [norm_mul, norm_mul, hzpow, norm_chi_odd χ _ hu.2.1, mul_one]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          have := prod_trivial s (ℓ u) y hy0 φ
          simp only [hz, ← mul_assoc]; exact this
      _ = (1 + y) ^ s * ∑ u ∈ Bad, y ^ wt u := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      _ ≤ (1 + y) ^ s * (9 * ((1 + y) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)))) :=
          mul_le_mul_of_nonneg_left (bad_mass n r s k hs hsr hrs hkodd δ β hδ hδβ hβ) (by positivity)
  have hD0 : 0 ≤ D2 δ β := (D2_pos δ β hδ (by linarith) hβ0 (by linarith) hδβ.ne).le
  have hpow2 : (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)) ≤ (2 : ℝ) ^ (D2 δ β) * (2 : ℝ) ^ (-(s * D2 δ β)) := by
    rw [← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hsr' : (s : ℝ) ≤ r := by exact_mod_cast hsr
    have : ((s : ℝ) - 1) ≤ (r - 1 : ℕ) := by push_cast [hr]; linarith
    nlinarith
  have hy1 : (1 : ℝ) ≤ 1 + y := by linarith
  calc ‖(1 + z) ^ (K - (r + s)) * ∑ u ∈ range (2 ^ r), term u‖
      ≤ (1 + y) ^ (K - (r + s)) * ∑ u ∈ range (2 ^ r), ‖term u‖ := by
        rw [norm_mul, norm_pow]
        apply mul_le_mul _ (norm_sum_le _ _) (norm_nonneg _) (by positivity)
        apply pow_le_pow_left₀ (norm_nonneg _)
        calc ‖1 + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
          _ = 1 + y := by rw [norm_one, hzn]
    _ ≤ (1 + y) ^ (K - (r + s)) * ((1 + y) ^ r * ((1 + y) ^ s * G) +
          (1 + y) ^ s * (9 * ((1 + y) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β))))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hpart, hEven, add_zero]; exact add_le_add hGood hBad
    _ ≤ (1 + y) ^ K * (G + 9 * (2 : ℝ) ^ (D2 δ β) * (2 : ℝ) ^ (-(s * D2 δ β))) := by
        have e1 : (1 + y) ^ (K - (r + s)) * ((1 + y) ^ r * ((1 + y) ^ s * G)) = (1 + y) ^ K * G := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add]; congr 2; omega
        have e2 : (1 + y) ^ (K - (r + s)) * ((1 + y) ^ s * (1 + y) ^ (r - 1)) ≤ (1 + y) ^ K := by
          rw [← pow_add, ← pow_add]; exact pow_le_pow_right₀ hy1 (by omega)
        have h2pos : 0 ≤ (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)) := by positivity
        calc (1 + y) ^ (K - (r + s)) * ((1 + y) ^ r * ((1 + y) ^ s * G) +
              (1 + y) ^ s * (9 * ((1 + y) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)))))
            = (1 + y) ^ K * G + 9 * ((1 + y) ^ (K - (r + s)) * ((1 + y) ^ s * (1 + y) ^ (r - 1))) *
                (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β)) := by rw [mul_add, e1]; ring
          _ ≤ (1 + y) ^ K * G + 9 * (1 + y) ^ K * ((2 : ℝ) ^ (D2 δ β) * (2 : ℝ) ^ (-(s * D2 δ β))) := by
              gcongr
          _ = (1 + y) ^ K * (G + 9 * (2 : ℝ) ^ (D2 δ β) * (2 : ℝ) ^ (-(s * D2 δ β))) := by ring

end Erdos10.E2.WG
