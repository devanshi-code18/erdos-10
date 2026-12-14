import E8.Inputs
import E8.Romanoff
import E5.Step1
import Mathlib.NumberTheory.AbelSummation

/-! # Unconditional Vaughan bound on the minor arcs of Section 6 -/
namespace E8
open Finset MeasureTheory ArithmeticFunction
noncomputable section

/-- Arcs modulo integer translates; integer numerators avoid a seam at 0. -/
def onMajorArc (Y P α : ℝ) : Prop :=
  ∃ (q : ℕ+) (a : ℤ), ((q:ℕ):ℝ) ≤ P ∧ Nat.Coprime a.natAbs (q:ℕ) ∧
    |α-(a:ℝ)/((q:ℕ):ℝ)| ≤ 2*P/(((q:ℕ):ℝ)*Y)

lemma minorArc_dirichlet (Y P α : ℝ) (hP : 0<P) (hY : 2*P≤Y) (hminor : ¬onMajorArc Y P α) :
    ∃ (q : ℕ+) (a : ℤ), P < ((q:ℕ):ℝ) ∧ ((q:ℕ):ℝ) ≤ Y/P ∧ Nat.Coprime a.natAbs (q:ℕ) ∧
      |α-(a:ℝ)/((q:ℕ):ℝ)| ≤ ((((q:ℕ):ℝ))^2)⁻¹ := by
  let N := ⌊Y/P⌋₊
  have h2 : (2:ℝ) ≤ Y/P := (le_div_iff₀ hP).2 hY
  have hN : 2 ≤ N := Nat.le_floor (by exact_mod_cast h2)
  have hN' : (N:ℝ) ≤ Y/P := Nat.floor_le (by linarith)
  have hNlo : Y/P ≤ 2*(N:ℝ) := by
    have hN'' : (2:ℝ) ≤ N := by exact_mod_cast hN
    have hf : Y/P < (N:ℝ)+1 := Nat.lt_floor_add_one _
    linarith
  obtain ⟨d, hd, hdN, a, ha, hα⟩ := E5.dirichlet_coprime α N (by omega)
  let q : ℕ+ := ⟨d,by omega⟩
  have hcop : Nat.Coprime a.natAbs d := by exact_mod_cast ha
  have hdR : 0 < (d:ℝ) := by exact_mod_cast (show 0<d by omega)
  have hy : 0<Y := by linarith
  have hx : 1 / ((d:ℝ)*N) ≤ 2*P/((d:ℝ)*Y) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hf := (div_le_iff₀ hP).1 hNlo
    nlinarith [mul_le_mul_of_nonneg_left hf hdR.le]
  refine ⟨q,a,?_,?_,hcop,hα.trans ?_⟩
  · by_contra h
    exact hminor ⟨q,a,le_of_not_gt h,hcop,hα.trans hx⟩
  · exact (by exact_mod_cast hdN : (d:ℝ) ≤ N).trans hN'
  · rw [← one_div, pow_two]
    exact one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hdN) hdR.le)

lemma circleExp_eq (t : ℝ) : circleExp t = E5.ee t := by
  unfold circleExp E5.ee
  push_cast
  ring_nf

/-- Prime-only prefix, used before Abel summation. -/
def primePrefix (α t : ℝ) : ℂ :=
  ∑ n ∈ Icc 0 ⌊t⌋₊, if n.Prime then (Real.log n : ℂ)*circleExp (n*α) else 0

lemma primePrefix_error_bound (α t : ℝ) :
    ‖mangoldtExponentialSum α t - primePrefix α t‖ ≤ Chebyshev.psi t - Chebyshev.theta t := by
  classical
  rw [mangoldtExponentialSum,primePrefix,range_eq_Ico,Ico_add_one_right_eq_Icc,← sum_sub_distrib]
  have hcoef (n : ℕ) : ((vonMangoldt n : ℝ) - (if n.Prime then Real.log n else 0)) ≥ 0 := by
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    · simp [vonMangoldt_nonneg]
  have hterm (n : ℕ) : ‖(vonMangoldt n:ℂ)*circleExp (n*α)-
      (if n.Prime then (Real.log n:ℂ)*circleExp (n*α) else 0)‖ =
       (vonMangoldt n : ℝ)-(if n.Prime then Real.log n else 0) := by
    rw [show (if n.Prime then (Real.log n:ℂ)*circleExp (n*α) else 0) =
      ((if n.Prime then Real.log n else 0 : ℝ):ℂ)*circleExp (n*α) by split_ifs <;> simp,
      ← sub_mul, ← Complex.ofReal_sub, norm_mul, circleExp_eq, E5.norm_ee, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hcoef n)]
  refine (norm_sum_le _ _).trans_eq ?_
  simp_rw [hterm,sum_sub_distrib,← sum_filter]
  rw [Chebyshev.psi,Chebyshev.theta]
  simp only [sum_filter]
  have hs (f : ℕ → ℝ) (hf : f 0=0) : ∑ x ∈ Icc 0 ⌊t⌋₊, f x = ∑ x ∈ Ioc 0 ⌊t⌋₊, f x := by
    rw [Icc_eq_cons_Ioc (Nat.zero_le (⌊t⌋₊)),sum_cons,hf,zero_add]
  rw [hs (fun n => vonMangoldt n) (by simp), hs (fun n => if n.Prime then Real.log n else 0) (by simp)]

/-- Explicit uniform bound at all partial-summation endpoints in the prime window. -/
theorem primePrefix_minorBound (hI : I1) : ∃ C > 0, ∃ B ≥ 0,
    ∀ (Y P α t : ℝ), 2≤Y → 1≤P → 2*P≤Y → P≤Y^(2/5:ℝ) → Y/2≤t → t≤3*Y →
        ¬ onMajorArc Y P α →
        ‖primePrefix α t‖ ≤ C*(Y/Real.sqrt P)*Real.log (6*Y)^4 + B*Real.sqrt Y := by
  obtain ⟨C,hC,hV⟩ := hI
  obtain ⟨B,hB⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hB₀ : 0 ≤ B := by simpa [Chebyshev.psi_eq_zero_of_le_one (by norm_num : (1:ℝ)≤1),
    Chebyshev.theta_eq_zero_of_le_one (by norm_num : (1:ℝ)≤1)] using hB 1
  refine ⟨8*C,by positivity,2*B,by positivity,?_⟩
  intro Y P α t hY hP hPY hPow ht₀ ht₁ hminor
  obtain ⟨q,a,hq,hq',hc,hqapprox⟩ := minorArc_dirichlet Y P α (by linarith) hPY hminor
  have ht : 1≤t := by linarith
  have hV' := hV t α a q ht hc hqapprox
  let qR := ((q:ℕ):ℝ)
  have hQR : 0<qR := by dsimp [qR]; positivity
  have hP' : 0<P := by linarith
  have hY' : 0<Y := by linarith
  have hsqrt : 0<Real.sqrt P := Real.sqrt_pos.2 hP'
  have ha₁ : t/Real.sqrt qR ≤ 3*(Y/Real.sqrt P) := by
    calc
      _ ≤ t/Real.sqrt P := div_le_div_of_nonneg_left (by linarith) hsqrt (Real.sqrt_le_sqrt hq.le)
      _ ≤ _ := by rw [← mul_div_assoc]; gcongr
  have ha₂ : t^(4/5:ℝ) ≤ 3*(Y/Real.sqrt P) := by
    have h₁ : (3*Y)^(4/5:ℝ) ≤ 3*Y^(4/5:ℝ) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by linarith : 0≤Y)]
      gcongr
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤3 by norm_num)
        (show (4/5:ℝ)≤1 by norm_num)
    have h₂ : Real.sqrt P ≤ Y^(1/5:ℝ) := by
      have hs := Real.sqrt_le_sqrt hPow
      rw [Real.sqrt_eq_rpow (Y^(2/5:ℝ)),← Real.rpow_mul hY'.le] at hs
      convert hs using 2 <;> ring
    calc
      _ ≤ (3*Y)^(4/5:ℝ) := Real.rpow_le_rpow (by linarith) ht₁ (by norm_num)
      _ ≤ _ := h₁
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply (le_div_iff₀ hsqrt).2
        calc
          _ ≤ Y^(4/5:ℝ)*Y^(1/5:ℝ) := mul_le_mul_of_nonneg_left h₂ (by positivity)
          _ = Y := by rw [← Real.rpow_add hY',show (4/5:ℝ)+1/5=1 by norm_num,Real.rpow_one]
  have ha₃ : Real.sqrt (t*qR) ≤ 2*(Y/Real.sqrt P) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hq2 := (le_div_iff₀ hP').1 hq'
    have hm := mul_le_mul ht₁ hq2 (by positivity : 0 ≤ qR*P) (by linarith : 0 ≤ 3*Y)
    rw [mul_pow,div_pow,Real.sq_sqrt hP'.le,← mul_div_assoc]
    apply (le_div_iff₀ hP').2
    nlinarith [sq_nonneg Y]
  have hlogs : Real.log (2*t)^4 ≤ Real.log (6*Y)^4 :=
    pow_le_pow_left₀ (Real.log_nonneg (by linarith)) (Real.log_le_log (by linarith) (by linarith)) _
  have hprime : ‖mangoldtExponentialSum α t‖ ≤ 8*C*(Y/Real.sqrt P)*Real.log (6*Y)^4 := by
    refine hV'.trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (show _ ≤ 8*(Y/Real.sqrt P) by linarith [ha₁,ha₂,ha₃]) hC.le)
      hlogs (by positivity) (by positivity)).trans_eq ?_
    ring
  have hpr := primePrefix_error_bound α t
  have H := norm_sub_le (mangoldtExponentialSum α t) (mangoldtExponentialSum α t-primePrefix α t)
  rw [sub_sub_cancel] at H
  have herr : B*Real.sqrt t ≤ (2*B)*Real.sqrt Y := by
    have hroots : Real.sqrt t ≤ 2*Real.sqrt Y := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      rw [mul_pow,Real.sq_sqrt hY'.le]
      linarith
    calc
      _ ≤ B*(2*Real.sqrt Y) := mul_le_mul_of_nonneg_left hroots hB₀
      _ = _ := by ring
  linarith [hpr.trans ((hB t).trans herr)]

/-- Abel summation: the finite taper vanishes at both endpoints and costs only
its bounded derivative times the interval length. -/
theorem tapered_sum_bound (c : ℕ → ℂ) (g : ℝ → ℂ) {a b D M : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hD : 0 ≤ D)
    (hg : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ g t)
    (hgi : IntegrableOn (deriv g) (Set.Icc a b))
    (hga : g a = 0) (hgb : g b = 0)
    (hd : ∀ t ∈ Set.Icc a b, ‖deriv g t‖ ≤ D)
    (hM : ∀ t ∈ Set.Icc a b, ‖∑ j ∈ Icc 0 ⌊t⌋₊, c j‖ ≤ M) :
    ‖∑ j ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, g j*c j‖ ≤ D*M*(b-a) := by
  rw [sum_mul_eq_sub_sub_integral_mul c ha hab hg hgi,hga,hgb,zero_mul,zero_mul,sub_self,zero_sub,norm_neg]
  have hh : ∀ᵐ t ∂volume.restrict (Set.Ioc a b),
      ‖deriv g t * ∑ j ∈ Icc 0 ⌊t⌋₊, c j‖ ≤ D*M := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
    rw [norm_mul]
    have h_t : t ∈ Set.Icc a b := ⟨ht.1.le,ht.2⟩
    exact mul_le_mul (hd t h_t) (hM t h_t) (norm_nonneg _) hD
  have ht := norm_integral_le_of_norm_le_const hh
  simpa [Measure.real,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using ht

/-- Weighted minor-arc prime bound with all analytic inputs limited to I1.
The taper regularity and derivative bounds in the statement are deterministic
bump properties, not statements about primes. -/
theorem tapered_prime_minorBound (hI : I1) : ∃ C > 0, ∃ B ≥ 0,
    ∀ (Y P α D : ℝ) (g : ℝ → ℂ), 2≤Y → 1≤P → 2*P≤Y → P≤Y^(2/5:ℝ) → 0≤D →
      ¬ onMajorArc Y P α →
      (∀ t ∈ Set.Icc (Y/2) (3*Y), DifferentiableAt ℝ g t) →
      IntegrableOn (deriv g) (Set.Icc (Y/2) (3*Y)) → g (Y/2) = 0 → g (3*Y) = 0 →
      (∀ t ∈ Set.Icc (Y/2) (3*Y), ‖deriv g t‖ ≤ D/Y) →
      ‖∑ p ∈ Ioc ⌊Y/2⌋₊ ⌊3*Y⌋₊,
        if p.Prime then g p*(Real.log p:ℂ)*circleExp (p*α) else 0‖ ≤
      (5/2)*D*(C*(Y/Real.sqrt P)*Real.log (6*Y)^4 + B*Real.sqrt Y) := by
  classical
  obtain ⟨C,hC,B,hB,hf⟩ := primePrefix_minorBound hI
  refine ⟨C,hC,B,hB,?_⟩
  intro Y P α D g hY hP hPY hPow hD hminor hg hgi hga hgb hd
  let c : ℕ → ℂ := fun p => if p.Prime then (Real.log p:ℂ)*circleExp (p*α) else 0
  let M := C*(Y/Real.sqrt P)*Real.log (6*Y)^4 + B*Real.sqrt Y
  have hh : ∀ t ∈ Set.Icc (Y/2) (3*Y), ‖∑ j ∈ Icc 0 ⌊t⌋₊, c j‖ ≤ M :=
    fun t ht => hf Y P α t hY hP hPY hPow ht.1 ht.2 hminor
  have hsum := tapered_sum_bound c g (a := Y/2) (b := 3*Y) (D := D/Y) (M := M)
    (by positivity) (by linarith) (by positivity) hg hgi hga hgb hd hh
  have he : (∑ p ∈ Ioc ⌊Y/2⌋₊ ⌊3*Y⌋₊,
      if p.Prime then g p*(Real.log p:ℂ)*circleExp (p*α) else 0) =
      ∑ p ∈ Ioc ⌊Y/2⌋₊ ⌊3*Y⌋₊, g p*c p := by
    apply sum_congr rfl
    intro p _
    unfold c
    split_ifs <;> simp [mul_assoc]
  rw [he]
  refine hsum.trans_eq ?_
  dsimp [M]
  field_simp
  ring

end
end E8
