import E4RH.Perron
import DyadicGRH.ZeroInterface

/-! # Truncated Perron for Dirichlet-twisted von Mangoldt sums -/

namespace DyadicGRH

open Real Complex Finset Filter Topology ArithmeticFunction
open scoped Nat

noncomputable section

/-- The coefficient of the negative logarithmic derivative at a natural number. -/
def twistCoeff {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) : ℂ :=
  (vonMangoldt n : ℂ) * χ (n : ZMod q)

/-- The right closed integer endpoint convention for the twisted Chebyshev function. -/
def psiTwist {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) : ℂ :=
  ∑ n ∈ range (x + 1), twistCoeff χ n

lemma norm_twistCoeff_le {q : ℕ} (χ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖twistCoeff χ n‖ ≤ vonMangoldt n := by
  unfold twistCoeff
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (χ.norm_le_one _) (vonMangoldt_nonneg (n := n))

/-- The integrand of a Dirichlet explicit formula. -/
def integrand {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x : ℝ) (s : ℂ) : ℂ :=
  -(dLogL χ s) * E4RH.pk x s

/-- Its truncated vertical integral on the absolutely convergent line `Re = 2`. -/
def perronTwist {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) : ℂ :=
  VIntegral' (integrand χ x) 2 (-T) T

open LSeries in
lemma integrand_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℝ) (hx : 0 < x) (t : ℝ) :
    integrand χ x ((2 : ℝ) + t*I) =
      ∑' n : ℕ, twistCoeff χ n * E4RH.pk (x/n) ((2 : ℝ) + t*I) := by
  set s : ℂ := (2 : ℝ) + t * I with hs
  have hre : 1 < s.re := by simp [hs]
  unfold integrand dLogL
  rw [← neg_div, χ.deriv_LFunction_eq_deriv_LSeries hre, χ.LFunction_eq_LSeries hre,
    ← DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hre, LSeries, ← tsum_mul_right]
  apply tsum_congr; intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [term,twistCoeff]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [term_def₀ (by simp) s n, E4RH.pk, E4RH.pk]
  have e : ((x / n : ℝ) : ℂ) ^ s = (x : ℂ) ^ s * (n : ℂ) ^ (-s) := by
    rw [div_eq_mul_inv, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hx.le (by positivity),
      Complex.ofReal_inv, Complex.ofReal_natCast,
      Complex.inv_cpow _ _ (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm), Complex.cpow_neg]
  rw [e]
  simp only [Pi.mul_apply,twistCoeff]
  ring

lemma pk_line_two_norm (x : ℝ) (hx : 0 < x) {n : ℕ} (hn : 0 < n) (t : ℝ) :
    ‖E4RH.pk (x/(n:ℝ)) ((2:ℝ)+t*I)‖ ≤ (x^2/(n:ℝ)^2)/2 := by
  have hxn : 0 < x/(n:ℝ) := by positivity
  rw [E4RH.norm_pk _ hxn]
  have hre : ((2:ℝ)+(t:ℂ)*I : ℂ).re = 2 := by simp
  rw [hre,E4RH.rpow_two_eq,div_pow]
  have h2 : (2 : ℝ) ≤ ‖((2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) + (t : ℂ) * I)
    simpa using this
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) h2

/-- The kernel integration is justified by one common summable majorant, independent of `q`. -/
theorem perronTwist_eq_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (x T : ℝ) (hx : 0 < x) :
    perronTwist χ x T = ∑' n : ℕ, twistCoeff χ n * E4RH.perronI 2 T (x/n) := by
  let f : ℕ → C(ℝ, ℂ) := fun n => ⟨fun t => twistCoeff χ n * E4RH.pk (x / n) ((2 : ℝ) + t * I),
    continuous_iff_continuousAt.2 (fun t => continuousAt_const.mul
      (by simpa using E4RH.contAt_pk_line (x / n) 2 (by positivity) (by norm_num) t))⟩
  have hbound : ∀ n : ℕ, ‖(f n).restrict (⟨Set.uIcc (-T) T, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ ≤ x ^ 2 / 2 * (vonMangoldt n / (n : ℝ) ^ 2) := by
    intro n
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro t
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, f, norm_mul]
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp [twistCoeff]
    calc
      _ ≤ vonMangoldt n * ((x^2/(n:ℝ)^2)/2) := mul_le_mul (norm_twistCoeff_le χ n)
        (pk_line_two_norm x hx h t) (norm_nonneg _) vonMangoldt_nonneg
      _ = _ := by ring
  have hsum : Summable fun n : ℕ => ‖(f n).restrict (⟨Set.uIcc (-T) T, isCompact_uIcc⟩ :
      TopologicalSpace.Compacts ℝ)‖ :=
    Summable.of_nonneg_of_le (fun n => norm_nonneg _) hbound
      (E4RH.summable_vonMangoldt_div_sq.mul_left _)
  have hswap := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hsum
  unfold perronTwist E4RH.perronI VIntegral' VIntegral
  have hint : (∫ t in -T..T, integrand χ x (((2:ℝ):ℂ)+t*I)) =
      ∑' n : ℕ, twistCoeff χ n * ∫ t in -T..T, E4RH.pk (x/n) (((2:ℝ):ℂ)+t*I) := by
    rw [intervalIntegral.integral_congr (g := fun t => ∑' n : ℕ, f n t)
      (fun t _ => integrand_eq_tsum χ x hx t)]
    rw [← hswap]
    apply tsum_congr; intro n
    simp only [f,ContinuousMap.coe_mk]
    rw [intervalIntegral.integral_const_mul]
  simp only [smul_eq_mul]
  push_cast at hint ⊢
  rw [hint, ← tsum_mul_left, ← tsum_mul_left]
  apply tsum_congr; intro n; ring

lemma psiTwist_eq_tsum {q : ℕ} (χ : DirichletCharacter ℂ q) (x : ℕ) :
    psiTwist χ x = ∑' n : ℕ, twistCoeff χ n * (if (n:ℝ) ≤ (x:ℝ) then 1 else 0) := by
  rw [tsum_eq_sum (s := range (x+1))]
  · unfold psiTwist
    exact sum_congr rfl fun n hn => by
      have h : (n:ℝ) ≤ (x:ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hn)
      rw [ite_eq_left h,mul_one]
  · intro n hn
    have h : ¬ (n:ℝ) ≤ (x:ℝ) := by
      intro h'; exact hn (mem_range.mpr (Nat.lt_succ_iff.mpr (by exact_mod_cast h')))
    rw [ite_eq_right h,mul_zero]

/-- Integer-endpoint truncated Perron. The sole near term is `n = x`. -/
theorem psiTwist_perron_bound {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (x : ℕ) (T : ℝ) (hx : 2 ≤ x) (hT : 1 ≤ T) :
    ‖psiTwist χ x - perronTwist χ x T‖ ≤
      E4RH.KΛ * (x:ℝ)^2 * ((x:ℝ)+1)/(Real.pi*T) +
        Real.log (x:ℝ)*(1+4*Real.log (T+1)/Real.pi) := by
  have hx' : (2:ℝ) ≤ x := by exact_mod_cast hx
  have hx0 : 0 < (x:ℝ) := by linarith
  have hT0 : 0 < T := by linarith
  have hpi := Real.pi_pos
  let C := 1+4*Real.log (T+1)/Real.pi
  have hlogT : 0 ≤ Real.log (T+1) := Real.log_nonneg (by linarith)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let A (n : ℕ) : ℂ := twistCoeff χ n * (if (n:ℝ)≤(x:ℝ) then 1 else 0)
  let B (n : ℕ) : ℂ := twistCoeff χ n * E4RH.perronI 2 T ((x:ℝ)/n)
  have hA : Summable A := by
    refine summable_of_ne_finset_zero (s := range (x+1)) fun n hn => ?_
    have h : ¬ (n:ℝ) ≤ (x:ℝ) := by
      intro h'; exact hn (mem_range.mpr (Nat.lt_succ_iff.mpr (by exact_mod_cast h')))
    dsimp only [A]
    rw [ite_eq_right h,mul_zero]
  have hB : Summable B := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => (x:ℝ)^2*Real.log (T+1)/Real.pi *
      (vonMangoldt n/(n:ℝ)^2)) (E4RH.summable_vonMangoldt_div_sq.mul_left _) ?_
    intro n
    unfold B
    rw [norm_mul]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [twistCoeff]
    have htr := E4RH.perron_triv ((x:ℝ)/n) 2 T (by positivity) (by norm_num) hT0.le
    rw [E4RH.rpow_two_eq, show 2*(T/2)+1=T+1 by ring, div_pow] at htr
    calc
      _ ≤ vonMangoldt n * ((x:ℝ)^2/(n:ℝ)^2*Real.log (T+1)/Real.pi) :=
        mul_le_mul (norm_twistCoeff_le χ n) htr (norm_nonneg _) vonMangoldt_nonneg
      _ = _ := by ring
  rw [psiTwist_eq_tsum,perronTwist_eq_tsum χ _ _ hx0,← hA.tsum_sub hB]
  let g₁ (n : ℕ) := (x:ℝ)^2*((x:ℝ)+1)/(Real.pi*T)*(vonMangoldt n/(n:ℝ)^2)
  let g₂ (n : ℕ) := if n=x then vonMangoldt n*C else 0
  have hg₁ : HasSum g₁ (E4RH.KΛ*(x:ℝ)^2*((x:ℝ)+1)/(Real.pi*T)) := by
    have h := (E4RH.summable_vonMangoldt_div_sq.mul_left ((x:ℝ)^2*((x:ℝ)+1)/(Real.pi*T))).hasSum
    convert h using 1
    rw [tsum_mul_left,E4RH.KΛ]; ring
  have hg₂ : HasSum g₂ (vonMangoldt x*C) := by
    have h : ∀ n ∉ ({x}:Finset ℕ), g₂ n=0 := by
      intro n hn
      have hne : n ≠ x := by simpa only [mem_singleton] using hn
      dsimp only [g₂]
      rw [ite_eq_right hne]
    simpa [g₂] using hasSum_sum_of_ne_finset_zero h
  have he (n : ℕ) : ‖A n - B n‖ ≤ g₁ n+g₂ n := by
    by_cases hn : n=0
    · subst n; simp [A,B,g₁,g₂,twistCoeff]
    have hn' : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    have hf : |(n:ℝ)-(x:ℝ)|<1 ↔ n=x := by
      constructor
      · intro h
        obtain ⟨h₁,h₂⟩ := abs_lt.mp h
        have hh₁ : x<n+1 := by exact_mod_cast (show (x:ℝ)<(n:ℝ)+1 by linarith)
        have hh₂ : n<x+1 := by exact_mod_cast (show (n:ℝ)<(x:ℝ)+1 by linarith)
        omega
      · rintro rfl; simp
    change ‖twistCoeff χ n * (if (n:ℝ)≤(x:ℝ) then 1 else 0) -
      twistCoeff χ n * E4RH.perronI 2 T ((x:ℝ)/n)‖ ≤ _
    rw [← mul_sub,norm_mul]
    have h := E4RH.perron_err_n (x:ℝ) T hx' hT n (Nat.pos_of_ne_zero hn)
    rw [if_congr hf rfl rfl] at h
    calc
      _ ≤ vonMangoldt n * (((x:ℝ)/n)^2*((x:ℝ)+1)/(Real.pi*T)+(if n=x then C else 0)) :=
        mul_le_mul (norm_twistCoeff_le χ n) h (norm_nonneg _) vonMangoldt_nonneg
      _ = _ := by
        unfold g₁ g₂
        rw [div_pow,mul_add]
        split_ifs <;> ring
  have h := tsum_of_norm_bounded (hg₁.add hg₂) he
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right (vonMangoldt_le_log (n := x)) hC) _)

end
end DyadicGRH
