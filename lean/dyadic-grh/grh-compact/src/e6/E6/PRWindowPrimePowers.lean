import E6.PRWindowTuples

/-! # Removing prime powers in the exact Pintz–Ruzsa window -/

namespace Erdos10.Explicit.Signed
open Finset Filter ArithmeticFunction Asymptotics Erdos10.Uncond
open scoped Classical Topology
noncomputable section

/-- The von Mangoldt weight outside the primes. -/
def nonprimeMangoldt (m : ℕ) : ℝ := if m.Prime then 0 else vonMangoldt m

lemma nonprimeMangoldt_nonneg (m : ℕ) : 0≤nonprimeMangoldt m := by
  unfold nonprimeMangoldt
  split_ifs
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma nonprimeMangoldt_le_log (m : ℕ) : nonprimeMangoldt m≤Real.log (m:ℝ) := by
  unfold nonprimeMangoldt
  split_ifs
  · exact Real.log_natCast_nonneg m
  · exact vonMangoldt_le_log

lemma nonprimeMangoldt_eq_sub (m : ℕ) : nonprimeMangoldt m =
    vonMangoldt m-(if m.Prime then Real.log (m:ℝ) else 0) := by
  by_cases hp : m.Prime
  · simp [nonprimeMangoldt,hp,vonMangoldt_apply_prime hp]
  · simp [nonprimeMangoldt,hp]

lemma Rsum_sub_RPsum_tuple_eq (k : ℕ) (X : ℝ) (n : ℕ) :
    Rsum (tupleShifts k X) n-RPsum (tupleShifts k X) n =
      ∑ a : Fin k→Fin (Lx k X), nonprimeMangoldt (n-sa a) := by
  rw [Rsum_tupleShifts_eq,RPsum_tupleShifts_eq,← sum_sub_distrib]
  exact sum_congr rfl (fun a _ => (nonprimeMangoldt_eq_sub (n-sa a)).symm)

lemma sum_nonprimeMangoldt_sq_le {Y : ℝ} (hY : 1≤Y) :
    (∑ m∈Ioc 0 ⌊Y⌋₊,nonprimeMangoldt m^2)≤2*Real.sqrt Y*(Real.log Y)^2 := by
  have hy : 0≤Y := by linarith
  have hl : 0≤Real.log Y := Real.log_nonneg hY
  have hSum : (∑ m∈Ioc 0 ⌊Y⌋₊,nonprimeMangoldt m)=Chebyshev.psi Y-Chebyshev.theta Y := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
    simp [nonprimeMangoldt,Finset.sum_filter,ite_not]
  calc
    _ ≤ ∑ m∈Ioc 0 ⌊Y⌋₊,Real.log Y*nonprimeMangoldt m := by
      apply sum_le_sum
      intro m hm
      have hm₀ : 0<(m:ℝ) := by exact_mod_cast (mem_Ioc.mp hm).1
      have hm₁ : (m:ℝ)≤Y := (Nat.le_floor_iff hy).mp (mem_Ioc.mp hm).2
      have h := (nonprimeMangoldt_le_log m).trans (Real.log_le_log hm₀ hm₁)
      simpa only [pow_two] using mul_le_mul_of_nonneg_right h (nonprimeMangoldt_nonneg m)
    _ = Real.log Y*(Chebyshev.psi Y-Chebyshev.theta Y) := by rw [← mul_sum,hSum]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Chebyshev.psi_sub_theta_le hY) hl
      nlinarith only [h]

lemma nonprimeMangoldt_sq_small : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    (∑ m∈Ioc 0 ⌊2*X⌋₊,nonprimeMangoldt m^2)≤ε*X := by
  intro ε hε
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0<ε/4 by positivity)
  have ht : Tendsto (fun X : ℝ=>2*X) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually h,eventually_ge_atTop (1:ℝ)] with X h hX
  have hx : 0≤2*X := by linarith
  have hl : 0≤Real.log (2*X) := Real.log_nonneg (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hl _),Real.norm_of_nonneg (Real.rpow_nonneg hx _),
    show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at h
  norm_num at h
  rw [← Real.sqrt_eq_rpow] at h
  refine (sum_nonprimeMangoldt_sq_le (show 1≤2*X by linarith)).trans ?_
  calc
    _ ≤ (2*Real.sqrt (2*X))*(ε/4*Real.sqrt (2*X)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = (ε/2)*(Real.sqrt (2*X))^2 := by ring
    _ = ε*X := by rw [Real.sq_sqrt hx]; ring

lemma nonprimeMangoldt_sq_at_shift {X : ℝ} (hX : 0≤X) {s : ℕ} (hs : (s:ℝ)≤X) :
    (∑ n∈targets X,nonprimeMangoldt (n-s)^2)≤∑ m∈Ioc 0 ⌊2*X⌋₊,nonprimeMangoldt m^2 := by
  have hs' (n : ℕ) (hn : n∈targets X) : s<n := by
    exact_mod_cast hs.trans_lt ((mem_prWindow_targets hX).mp hn).1
  have hi : Set.InjOn (fun n : ℕ=>n-s) (↑(targets X):Set ℕ) := by
    intro n hn m hm he
    change n-s=m-s at he
    have hn' := hs' n hn
    have hm' := hs' m hm
    omega
  rw [← Finset.sum_image (f:=fun m : ℕ=>nonprimeMangoldt m^2) hi]
  apply sum_le_sum_of_subset_of_nonneg _ (fun m _ _=>sq_nonneg _)
  intro m hm
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hm
  have hp := (mem_prWindow_targets hX).mp hn
  refine mem_Ioc.mpr ⟨Nat.sub_pos_of_lt (hs' n hn),?_⟩
  exact (Nat.sub_le _ _).trans ((Nat.le_floor_iff (by linarith : 0≤2*X)).mpr hp.2.1)

/-- Jensen's inequality averages the prime-power error over the ordered tuples. It
costs no factor depending on the number of tuples after division by that number squared. -/
theorem prWindow_power_error {k : ℕ} (hk : 0<k) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
    (∑ n∈targets X,(Rsum (tupleShifts k X) n-RPsum (tupleShifts k X) n)^2)≤
      ε*X*((tupleShifts k X).length:ℝ)^2 := by
  intro ε hε
  filter_upwards [nonprimeMangoldt_sq_small ε hε,eventually_ge_atTop (4*(k:ℝ)),
    eventually_ge_atTop (0:ℝ)] with X hY hX hX₀
  let M : ℝ := (tupleShifts k X).length
  let U := (univ : Finset (Fin k→Fin (Lx k X)))
  let f (a : Fin k→Fin (Lx k X)) (n : ℕ) := nonprimeMangoldt (n-sa a)
  have hM : (U.card:ℝ)=M := by simp [U,M,tupleShifts_length]
  have hM₀ : 0≤M := by positivity
  have hJ (n : ℕ) : (∑ a∈U,f a n)^2≤M*(∑ a∈U,f a n^2) := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq U (fun _=>(1:ℝ)) (fun a=>f a n)
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hM] using hh
  have hY' (a : Fin k→Fin (Lx k X)) : (∑ n∈targets X,f a n^2)≤ε*X :=
    (nonprimeMangoldt_sq_at_shift hX₀ (by linarith [tupleShift_le_quarter hk hX a])).trans hY
  simp_rw [Rsum_sub_RPsum_tuple_eq]
  change (∑ n∈targets X,(∑ a∈U,f a n)^2)≤ε*X*M^2
  calc
    _ ≤ ∑ n∈targets X,M*(∑ a∈U,f a n^2) := sum_le_sum fun n _=>hJ n
    _ = M*(∑ a∈U,∑ n∈targets X,f a n^2) := by rw [← mul_sum,Finset.sum_comm]
    _ ≤ M*(∑ _∈U,ε*X) := mul_le_mul_of_nonneg_left (sum_le_sum fun a _=>hY' a) hM₀
    _ = _ := by rw [sum_const,nsmul_eq_mul,hM]; ring

lemma weighted_square_add_le (a b η : ℝ) (hη : 0<η) :
    (a+b)^2≤(1+η)*a^2+(1+η⁻¹)*b^2 := by
  apply le_of_mul_le_mul_right _ hη
  have h : η⁻¹*η=1 := inv_mul_cancel₀ hη.ne'
  nlinarith only [sq_nonneg (η*a-b),congrArg (fun r : ℝ=>r*b^2) h]

/-- Restore the von Mangoldt weight with arbitrary asymptotic slack. -/
theorem prWindow_vonMangoldt_of_prime {k : ℕ} (hk : 0<k) {A : ℝ} (hA : 0≤A)
    (hp : ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (∑ n∈targets X,RPsum (tupleShifts k X) n^2)≤(A+ε)*X*((tupleShifts k X).length:ℝ)^2) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (∑ n∈targets X,Rsum (tupleShifts k X) n^2)≤(A+ε)*X*((tupleShifts k X).length:ℝ)^2 := by
  intro ε hε
  let η := min 1 (ε/(4*(A+1)))
  have hη : 0<η := lt_min one_pos (by positivity)
  have hη₁ : η≤1 := min_le_left _ _
  have hηε : η*(4*(A+1))≤ε := (le_div_iff₀ (show 0<4*(A+1) by positivity)).mp (min_le_right _ _)
  let δ := ε/(4*(1+η⁻¹))
  have hδ : 0<δ := by dsimp [δ]; positivity
  have hδε : δ*(4*(1+η⁻¹))=ε := div_mul_cancel₀ _ (by positivity)
  have hf : (1+η)*(A+ε/4)+(1+η⁻¹)*δ≤A+ε := by
    have h1 := hη.le
    have h2 := mul_nonneg (sub_nonneg.mpr hη₁) hε.le
    nlinarith only [hηε,hδε,h1,h2]
  filter_upwards [hp (ε/4) (by positivity),prWindow_power_error hk δ hδ,eventually_ge_atTop (0:ℝ)]
    with X hp hpow hX
  let C := X*((tupleShifts k X).length:ℝ)^2
  let f := RPsum (tupleShifts k X)
  let g := Rsum (tupleShifts k X)
  let e (n : ℕ) := g n-f n
  have hpt (n : ℕ) : g n^2≤(1+η)*f n^2+(1+η⁻¹)*e n^2 := by
    have hg : f n+e n=g n := by dsimp [e]; ring
    simpa only [hg] using weighted_square_add_le (f n) (e n) η hη
  have h' : (∑ n∈targets X,f n^2)≤(A+ε/4)*C := by dsimp [f,C]; convert hp using 1 <;> ring
  have h'' : (∑ n∈targets X,e n^2)≤δ*C := by dsimp [e,f,g,C]; convert hpow using 1 <;> ring
  have hC : 0≤C := by dsimp [C]; positivity
  calc
    _ ≤ ∑ n∈targets X,((1+η)*f n^2+(1+η⁻¹)*e n^2) := sum_le_sum (fun n _=>hpt n)
    _ = (1+η)*(∑ n∈targets X,f n^2)+(1+η⁻¹)*(∑ n∈targets X,e n^2) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
    _ ≤ (1+η)*((A+ε/4)*C)+(1+η⁻¹)*(δ*C) :=
      add_le_add (mul_le_mul_of_nonneg_left h' (by positivity)) (mul_le_mul_of_nonneg_left h'' (by positivity))
    _ = ((1+η)*(A+ε/4)+(1+η⁻¹)*δ)*C := by ring
    _ ≤ (A+ε)*C := mul_le_mul_of_nonneg_right hf hC
    _ = _ := by dsimp [C]; ring

end
end Erdos10.Explicit.Signed
