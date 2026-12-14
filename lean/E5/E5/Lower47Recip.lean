import E5.Lower47Supply

/-!
# Uniform reciprocal sums for Theorem 4.7

The exponential size factor eventually dominates the square of `log n`.
Cauchy condensation reduces the resulting comparison series to an inverse-square
series. The second supply is summed using the injective quarter-order map.
-/

namespace E5.Lower

open Finset Filter

/-- For any positive coefficient, the exponential size factor eventually dominates
`log(n)^2`. The same threshold ensures the two logarithms have positive inputs. -/
theorem eventually_log_sq_le_exp_growth {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (0 : ℝ) < n ∧ 1 < Real.log n ∧
      Real.log n ^ 2 ≤ Real.exp (c * Real.log n / Real.log (Real.log n)) := by
  let T : ℝ := max 1 (12 / c)
  have hT1 : 1 ≤ T := le_max_left _ _
  have hT0 : 0 < T := zero_lt_one.trans_le hT1
  refine ⟨⌈Real.exp (Real.exp T)⌉₊, fun n hn => ?_⟩
  have hxn : Real.exp (Real.exp T) ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans_le hxn
  have hlog : Real.exp T ≤ Real.log n := by
    rw [← Real.log_exp (Real.exp T)]
    exact Real.log_le_log (Real.exp_pos _) hxn
  have hlog1 : 1 < Real.log n := (Real.one_lt_exp_iff.mpr hT0).trans_le hlog
  have hlog0 : 0 < Real.log n := zero_lt_one.trans hlog1
  let u := Real.log (Real.log n)
  have hTu : T ≤ u := by
    rw [← Real.log_exp T]
    exact Real.log_le_log (Real.exp_pos _) hlog
  have hu : 0 < u := hT0.trans_le hTu
  have hcu : 12 ≤ u * c := (div_le_iff₀ hc).mp ((le_max_right 1 (12 / c)).trans hTu)
  have hcube : u ^ 3 / 6 ≤ Real.exp u := by
    simpa [Nat.factorial] using Real.pow_div_factorial_le_exp u hu.le 3
  have hcubemul := mul_le_mul_of_nonneg_left hcube hc.le
  rw [show Real.exp u = Real.log n from Real.exp_log hlog0] at hcubemul
  have hcu2 := mul_le_mul_of_nonneg_right hcu (sq_nonneg u)
  have hsize : 2 * u ^ 2 ≤ c * Real.log n := by nlinarith only [hcubemul, hcu2]
  refine ⟨hn0, hlog1, ?_⟩
  calc
    Real.log n ^ 2 = Real.exp (2 * u) := by
      rw [two_mul, Real.exp_add, show Real.exp u = Real.log n from Real.exp_log hlog0, pow_two]
    _ ≤ _ := Real.exp_le_exp.mpr ((le_div_iff₀ hu).mpr (by nlinarith only [hsize]))

/-- The series `∑ 1 / (n (log n)^2)` converges by Cauchy condensation. -/
theorem summable_recip_nat_mul_log_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.log n ^ 2)) := by
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n ^ 2)
  change Summable f
  have hmono : ∀ᶠ n in atTop, f (n + 1) ≤ f n := by
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := by linarith
    have hnext : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hlog : Real.log n ≤ Real.log (↑(n + 1 : ℕ)) := Real.log_le_log hn0 hnext
    have hlog0 : 0 < Real.log n := Real.log_pos (by linarith)
    have hsq := pow_le_pow_left₀ hlog0.le hlog 2
    exact one_div_le_one_div_of_le (mul_pos hn0 (pow_pos hlog0 2))
      (mul_le_mul hnext hsq (sq_nonneg _) (by positivity))
  apply (summable_condensed_iff_of_eventually_nonneg
    (Filter.Eventually.of_forall (fun n => by dsimp [f]; positivity)) hmono).mp
  have hcond (k : ℕ) : (2 : ℝ) ^ k * f (2 ^ k) =
      (1 / Real.log 2 ^ 2) * (1 / (k : ℝ) ^ 2) := by
    by_cases hk : k = 0
    · subst k; simp [f]
    · dsimp [f]
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, mul_pow]
      have hk0 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      field_simp [ne_of_gt hk0, ne_of_gt hlog2]
  simpa only [hcond] using
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).mul_left (1 / Real.log 2 ^ 2)

/-- The reciprocal of the general size bound is summable for every positive coefficient. -/
theorem summable_recip_exp_growth {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => 1 / ((n : ℝ) * Real.exp (c * Real.log n / Real.log (Real.log n)))) := by
  obtain ⟨N, hN⟩ := eventually_log_sq_le_exp_growth hc
  let f : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.exp (c * Real.log n / Real.log (Real.log n)))
  let g : ℕ → ℝ := fun n => 1 / ((n : ℝ) * Real.log n ^ 2)
  change Summable f
  apply (summable_nat_add_iff N).mp
  refine Summable.of_nonneg_of_le (g := fun n : ℕ => f (n + N)) (f := fun n : ℕ => g (n + N))
    (fun n => by dsimp [f]; positivity) ?_ ((summable_nat_add_iff N).mpr summable_recip_nat_mul_log_sq)
  intro n
  have hle : N ≤ n + N := by omega
  obtain ⟨hn0, hlog, hsize⟩ := hN (n + N) hle
  have hlog0 : 0 < Real.log (↑(n + N : ℕ)) := zero_lt_one.trans hlog
  exact one_div_le_one_div_of_le (mul_pos hn0 (pow_pos hlog0 2))
    (mul_le_mul_of_nonneg_left hsize hn0.le)

/-- The reciprocal of Stewart's size threshold is summable. -/
theorem summable_recip_stewartSize : Summable (fun n : ℕ => 1 / stewartSize n) := by
  have harg (n : ℕ) : (1 / (104 : ℝ)) * Real.log n / Real.log (Real.log n) =
      Real.log n / (104 * Real.log (Real.log n)) := by
    rw [div_mul_eq_div_div]
    ring
  simpa only [harg, stewartSize] using
    (summable_recip_exp_growth (by norm_num : 0 < (1 : ℝ) / 104))

/-- The reciprocal of the second-prime size threshold is summable. -/
theorem summable_recip_hsize : Summable (fun n : ℕ => 1 / hsize n) := by
  simpa only [hsize] using (summable_recip_exp_growth (by norm_num : 0 < (0.0001 : ℝ)))

/-- Taking the quarter-order is injective on indices `d ≡ 4 (mod 8)`. -/
theorem injOn_div_four_mod_eight : Set.InjOn (fun d : ℕ => d / 4) {d : ℕ | d % 8 = 4} := by
  intro a ha b hb h
  change a % 8 = 4 at ha
  change b % 8 = 4 at hb
  change a / 4 = b / 4 at h
  omega

/-- The reciprocal sums of the two prime supplies have a common bound independent of the
upper endpoint and of all choices in the supply. -/
theorem supply47_recip_sum_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : Supply47) (M : ℕ),
      (∑ d ∈ Icc S.cutoff M, 1 / (S.first d : ℝ)) +
        (∑ d ∈ (Icc S.cutoff M).filter (fun d => d % 8 = 4), 1 / (S.second d : ℝ)) ≤ C := by
  have hStew0 (n : ℕ) : 0 ≤ 1 / stewartSize n := by unfold stewartSize; positivity
  have hHong0 (n : ℕ) : 0 ≤ 1 / hsize n := by unfold hsize; positivity
  refine ⟨(∑' n : ℕ, 1 / stewartSize n) + ∑' n : ℕ, 1 / hsize n,
    add_nonneg (tsum_nonneg hStew0) (tsum_nonneg hHong0), ?_⟩
  intro S M
  apply add_le_add
  · calc
      _ ≤ ∑ d ∈ Icc S.cutoff M, 1 / stewartSize d := by
        apply Finset.sum_le_sum
        intro d hd
        have hdCut := (Finset.mem_Icc.mp hd).1
        have hd16 := S.cutoff_ge.trans hdCut
        have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
        exact one_div_le_one_div_of_le (hd0.trans_le (stewartSize_ge d hd16))
          (S.first_spec d hdCut).2.2.le
      _ ≤ _ := summable_recip_stewartSize.sum_le_tsum _ (fun n _ => hStew0 n)
  · let D := (Icc S.cutoff M).filter (fun d => d % 8 = 4)
    change (∑ d ∈ D, 1 / (S.second d : ℝ)) ≤ _
    have hinj : Set.InjOn (fun d : ℕ => d / 4) (D : Set ℕ) := by
      apply injOn_div_four_mod_eight.mono
      intro d hd
      exact (Finset.mem_filter.mp (show d ∈ D from hd)).2
    calc
      _ ≤ ∑ d ∈ D, 1 / hsize (d / 4) := by
        apply Finset.sum_le_sum
        intro d hd
        obtain ⟨hdIcc, hmod⟩ := Finset.mem_filter.mp hd
        have hdCut := (Finset.mem_Icc.mp hdIcc).1
        have hd16 := S.cutoff_ge.trans hdCut
        have hd0 : (0 : ℝ) < (d / 4 : ℕ) := by exact_mod_cast (show 0 < d / 4 by omega)
        have hpos : 0 < hsize (d / 4) := by unfold hsize; positivity
        exact one_div_le_one_div_of_le hpos (S.second_spec d hdCut hmod).2.2.1.le
      _ = ∑ n ∈ D.image (fun d => d / 4), 1 / hsize n := by
        rw [Finset.sum_image]
        exact fun _ ha _ hb h => hinj ha hb h
      _ ≤ _ := summable_recip_hsize.sum_le_tsum _ (fun n _ => hHong0 n)

/-- Fixed-supply form of the uniform reciprocal bound. -/
theorem Supply47.recip_sum_le (S : Supply47) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ,
      (∑ d ∈ Icc S.cutoff M, 1 / (S.first d : ℝ)) +
        (∑ d ∈ (Icc S.cutoff M).filter (fun d => d % 8 = 4), 1 / (S.second d : ℝ)) ≤ C := by
  obtain ⟨C, hC, h⟩ := supply47_recip_sum_bound
  exact ⟨C, hC, h S⟩

end E5.Lower
