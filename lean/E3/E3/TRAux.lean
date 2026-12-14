import E3.TRMassEasy

/-! # The mass of the maximal-cardinality sieve nodes -/

namespace E3.R

open Finset Filter Real
open scoped Topology

private lemma sum_recip_primes_le (E : ℕ) (hE : 2 ≤ E) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ E) (B C : ℝ)
    (hBC : |(∑ p ∈ (range (E+1)).filter Nat.Prime, (1:ℝ)/p) - Real.log (Real.log (E:ℝ)) - B| ≤ C/Real.log (E:ℝ))
    (hLog : 1 ≤ Real.log (E:ℝ)) :
    (∑ p ∈ P,(1:ℝ)/p) ≤ Real.log (Real.log (E:ℝ)) + |B| + |C| := by
  have hs : P ⊆ (range (E+1)).filter Nat.Prime := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (hP p hp).2),(hP p hp).1⟩
  have hsum : (∑ p ∈ P,(1:ℝ)/p) ≤ ∑ p ∈ (range (E+1)).filter Nat.Prime,(1:ℝ)/p :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => div_nonneg zero_le_one (Nat.cast_nonneg p))
  have hC := div_le_self (abs_nonneg C) hLog
  have hC' := div_le_div_of_nonneg_right (le_abs_self C) (show 0 ≤ Real.log (E:ℝ) by linarith)
  linarith only [hsum,(abs_le.mp hBC).2,le_abs_self B,hC,hC']

private lemma cardinality_mass_le (P : Finset ℕ) (n : ℕ) (v : ℕ → ℝ) (T : ℝ)
    (hv : ∀ p ∈ P, 0 ≤ v p) (hT : 0 < T) :
    (∑ S ∈ P.powerset.filter (fun S => S.card = n), ∏ p ∈ S, v p)
      ≤ Real.exp (T * (∑ p ∈ P,v p) - n*Real.log T) := by
  classical
  let Sₙ := P.powerset.filter (fun S => S.card = n)
  have hTn : 0 < T^n := pow_pos hT _
  have h1 : T^n*(∑ S ∈ Sₙ,∏ p ∈ S,v p) ≤ ∏ p ∈ P,(T*v p+1) := by
    rw [prod_add_one,Finset.mul_sum]
    calc
      _ = ∑ S ∈ Sₙ, ∏ p ∈ S, T*v p := by
        refine sum_congr rfl fun S hS => ?_
        rw [Finset.prod_mul_distrib,Finset.prod_const,(mem_filter.mp hS).2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun S hS _ =>
        prod_nonneg fun p hp => mul_nonneg hT.le (hv p ((mem_powerset.mp hS) hp))
  have h2 : (∏ p ∈ P,(T*v p+1)) ≤ Real.exp (T*(∑ p ∈ P,v p)) := by
    rw [Finset.mul_sum,Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => by have ht := mul_nonneg hT.le (hv p hp); linarith)
      (fun p _ => Real.add_one_le_exp _)
  have hR : Real.exp (T*(∑ p ∈ P,v p) - (n:ℝ)*Real.log T) * T^n =
      Real.exp (T*(∑ p ∈ P,v p)) := by
    rw [← Real.exp_log hTn,Real.log_pow,← Real.exp_add,sub_add_cancel]
  apply (mul_le_mul_iff_right₀ hTn).1
  rw [mul_comm (T^n) (Real.exp (T*(∑ p ∈ P,v p) - (n:ℝ)*Real.log T)),hR]
  exact h1.trans h2

/-- A positive generating-function parameter bounds the fixed-cardinality mass without a
separate factorial estimate. -/
theorem tail_size_eventually (ε c : ℝ) (hc : 0 < c) (hc' : c ≤ 1/100) : ∀ᶠ E : ℕ in atTop,
    (∑ S ∈ (Ptail E ε c).powerset.filter (fun S => S.card = smaxR E), (1:ℝ)/∏ p ∈ S,(p:ℝ))
      ≤ (Real.log (E:ℝ))^(-(6:ℝ)) := by
  classical
  obtain ⟨B,C,hBC⟩ := E3.mertens2
  let A := |B|+|C|
  let T := Real.exp 2
  have hT : 0<T := Real.exp_pos _
  have hT6 : 6 < T := by
    have h := Real.exp_one_gt_d9
    have ht : T = Real.exp 1 * Real.exp 1 := by dsimp only [T]; rw [← Real.exp_add]; norm_num
    rw [ht]
    nlinarith only [h]
  have hL : Tendsto (fun E : ℕ => Real.log (E:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hLL := Real.tendsto_log_atTop.comp hL
  filter_upwards [hL.eventually_ge_atTop 1,hLL.eventually_ge_atTop (T*A/(T-6)),eventually_ge_atTop (2:ℕ)]
    with E hE₁ hE₂ hE₃
  let L := Real.log (E:ℝ)
  let L₂ := Real.log L
  let P := Ptail E ε c
  have hL0 : 0<L := by linarith
  have hE : (1:ℝ) ≤ E := by exact_mod_cast (show 1 ≤ E by omega)
  have hpE (p : ℕ) (hp : p ∈ P) : p.Prime ∧ p ≤ E := by
    obtain ⟨hp₁,_,hz,_⟩ := tail_spec hp
    have hzE : (E:ℝ)^c ≤ E := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hE (show c≤1 by linarith)
    exact ⟨hp₁,by exact_mod_cast hz.trans hzE⟩
  have hm := hBC (E:ℝ) (by exact_mod_cast hE₃)
  rw [Nat.floor_natCast] at hm
  have hrs := sum_recip_primes_le E hE₃ P hpE B C hm hE₁
  have hs : T*L₂ ≤ (smaxR E:ℝ) := Nat.le_ceil _
  have hLogT : Real.log T = 2 := Real.log_exp _
  have hcut : T*A ≤ (T-6)*L₂ := by
    change T*A/(T-6) ≤ L₂ at hE₂
    have h := (div_le_iff₀ (show 0 < T-6 by linarith)).1 hE₂
    simpa only [mul_comm (T-6) L₂] using h
  have hexp : T*(∑ p ∈ P,(1:ℝ)/p) - (smaxR E:ℝ)*Real.log T ≤ -(6:ℝ)*L₂ := by
    rw [hLogT]
    have h := mul_le_mul_of_nonneg_left hrs hT.le
    change T*(∑ p ∈ P,(1:ℝ)/p) ≤ T*(L₂ + |B| + |C|) at h
    change T*(|B|+|C|) ≤ (T-6)*L₂ at hcut
    nlinarith only [h,hs,hcut]
  have ht := cardinality_mass_le P (smaxR E) (fun p => (1:ℝ)/p) T (fun _ _ => by positivity) hT
  calc
    _ = ∑ S ∈ P.powerset.filter (fun S => S.card = smaxR E), ∏ p ∈ S, (1:ℝ)/p := by
      refine sum_congr rfl fun S _ => ?_
      simp only [one_div,Finset.prod_inv_distrib]
    _ ≤ _ := ht
    _ ≤ Real.exp (-(6:ℝ)*L₂) := Real.exp_le_exp.mpr hexp
    _ = _ := by rw [Real.rpow_def_of_pos hL0,mul_comm (Real.log L)]

/-- Size, Euler-product, and box-length bounds for the pruned tail sieve. -/
theorem trAux : TRAuxR := by
  classical
  intro ε hε hε' c hc hc'
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp (tail_size_eventually ε c hc hc')
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp (tail_euler_eventually ε c hc hc')
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp tail_jlen_eventually
  refine ⟨max (N₁:ℝ) (max (N₂:ℝ) (N₃:ℝ)),fun E hE => ?_⟩
  have hi := max_le_iff.mp hE
  have hj := max_le_iff.mp hi.2
  have hEuler := h₂ E (by exact_mod_cast hj.1)
  exact ⟨h₁ E (by exact_mod_cast hi.1),hEuler.1,hEuler.2,h₃ E (by exact_mod_cast hj.2)⟩

end E3.R
