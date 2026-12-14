import E6.SignedParseval
import E6.SignedWitnessCoefficients

/-! # Signed counts and finite Parseval, uniformly in the degree -/

namespace Erdos10.Explicit.Signed
open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Classical Topology
noncomputable section

def polyCount (K : ℕ) (a : ℕ → ℝ) (A : Finset ℕ) (L n : ℕ) : ℝ :=
  ∑ j ∈ range (K+1), a j * count A L j n

def polyDensity (K : ℕ) (a : ℕ → ℝ) (A : Finset ℕ) (L : ℕ) (α : ℝ) : ℝ :=
  ‖primeSpectrum A α‖ ^ 2 * ‖polyEval K a (dyadic L α)‖ ^ 2

lemma count_zero_of_not_rep {A : Finset ℕ} (hA : ∀ p∈A, p.Prime ∧ Odd p)
    {L j k n : ℕ} (hj : j≤k) (hn : ¬ IsRep k n) : count A L j n = 0 := by
  unfold count
  rw [Finset.sum_eq_zero,zero_div]
  intro p hp
  refine Finset.sum_eq_zero fun u _ => if_neg fun he => ?_
  exact hn ((sum_eq_rep u (hA p hp).1 (hA p hp).2 he).mono hj)

lemma polyCount_zero_of_not_rep {A : Finset ℕ} (hA : ∀ p∈A, p.Prime ∧ Odd p)
    {K L n : ℕ} (a : ℕ→ℝ) (hn : ¬ IsRep K n) : polyCount K a A L n = 0 := by
  refine sum_eq_zero fun j hj => ?_
  rw [count_zero_of_not_rep hA (Nat.lt_succ_iff.mp (mem_range.mp hj)) hn, mul_zero]

abbrev PolyFamily (L : ℕ) := (j : ℕ) × (ℕ × (Fin j → Fin L))

def polyFamily (K : ℕ) (A : Finset ℕ) (L : ℕ) : Finset (PolyFamily L) :=
  (range (K+1)).sigma (fun _ => A ×ˢ univ)

def polyFreq {L : ℕ} (i : PolyFamily L) : ℕ := i.2.1 + sa i.2.2

def polyWeight (a : ℕ→ℝ) (L : ℕ) (i : PolyFamily L) : ℝ := a i.1 * Real.log (i.2.1:ℝ)/(L:ℝ)^i.1

lemma polyCount_eq_coeff (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L n : ℕ) :
    polyCount K a A L n = coeff (polyFamily K A L) (polyWeight a L) polyFreq n := by
  unfold polyCount coeff polyFamily
  rw [sum_sigma]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_product]
  unfold count polyWeight polyFreq
  simp_rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun u _ => ?_
  split_ifs <;> ring

lemma polySpectrum_eq (K : ℕ) (a : ℕ→ℝ) (A : Finset ℕ) (L : ℕ) (α : ℝ) :
    (∑ i ∈ polyFamily K A L, (polyWeight a L i : ℂ)*phase ((polyFreq i:ℝ)*α)) =
      primeSpectrum A α * polyEval K a (dyadic L α) := by
  unfold polyFamily polyEval
  rw [sum_sigma,Finset.mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_product,dyadic_pow]
  unfold polyWeight polyFreq primeSpectrum
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast,Complex.ofReal_pow,
    Nat.cast_add,add_mul,phase_eq_ex,ex_add]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun p _ => ?_
  conv_rhs => rw [← mul_assoc, ← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
  refine sum_congr rfl fun u _ => ?_
  ring

theorem polyCount_sq_le_integral (K : ℕ) (a : ℕ→ℝ) (A T : Finset ℕ) (L : ℕ) :
    (∑ n ∈ T, polyCount K a A L n ^ 2) ≤ ∫ α in Set.Icc (0:ℝ) 1, polyDensity K a A L α := by
  simp_rw [polyCount_eq_coeff]
  refine (coeff_parseval_le _ _ _ _).trans_eq ?_
  simp_rw [polySpectrum_eq,norm_mul,mul_pow]
  exact Erdos10.Uncond.intervalIntegral_eq_Icc _

/-- Signed Cauchy--Schwarz requires support, not nonnegative coefficients. -/
lemma cauchy_supported (K : ℕ) (T : Finset ℕ) (f : ℕ→ℝ) (h : ∀ n∈T, ¬ IsRep K n → f n=0) :
    (∑ n∈T,f n)^2 ≤ ((T.filter (IsRep K)).card:ℝ)*(∑ n∈T,f n^2) := by
  have hs : (∑ n∈T.filter (IsRep K),f n) = ∑ n∈T,f n :=
    sum_filter_of_ne (fun n hn hne => by by_contra hnr; exact hne (h n hn hnr))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (T.filter (IsRep K)) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hs] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _)) (Nat.cast_nonneg _))

theorem failures_of_supported_moments (K : ℕ) (w : Layout) (f : ℝ→ℕ→ℝ) (A : ℝ) (hA : 0<A)
    (hsupp : ∀ᶠ X : ℝ in atTop, ∀ n∈outputTargets w X, ¬ IsRep K n → f X n=0)
    (h₁ : ∀ ε>0, ∀ᶠ X : ℝ in atTop, (1-ε)*X≤∑ n∈outputTargets w X,f X n)
    (h₂ : ∀ ε>0, ∀ᶠ X : ℝ in atTop, (∑ n∈outputTargets w X,f X n^2)≤(A+ε)*X) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n => ¬ IsRep K n)).card:ℝ)≤(1-2/A+ε)*(X/2) := by
  intro ε hε
  let g : ℝ → ℝ := fun η => (1-η)^2/(A+η)
  have hg : ContinuousAt g 0 :=
    ContinuousAt.div ((continuousAt_const.sub continuousAt_id).pow 2)
      (continuousAt_const.add continuousAt_id) (by change A+0≠0; rw [add_zero]; exact hA.ne')
  obtain ⟨δ,hδ,hgδ⟩ := Metric.continuousAt_iff.1 hg (ε/4) (by positivity)
  let η := min (δ/2) (1/2)
  have hη0 : 0<η := lt_min (by positivity) (by norm_num)
  have hη1 : η≤1/2 := min_le_right _ _
  have hgη : g 0-ε/4≤g η := by
    have hd : dist η 0 < δ := by
      rw [Real.dist_eq,sub_zero,abs_of_pos hη0]
      exact (min_le_left _ _).trans_lt (by linarith)
    have h := hgδ hd
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  filter_upwards [h₁ η hη0,h₂ η hη0,hsupp,eventually_ge_atTop (8/ε),eventually_ge_atTop (1:ℝ)]
    with X hsum hsquare hsupp hX8 hX1
  have hX : 0<X := by linarith
  let T := outputTargets w X
  let P : ℝ := (T.filter (IsRep K)).card
  have hC := cauchy_supported K T (f X) hsupp
  have hlow : ((1-η)*X)^2≤(∑ n∈T,f X n)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hX.le) hsum _
  have hbig : ((1-η)*X)^2≤P*((A+η)*X) :=
    (hlow.trans hC).trans (mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _))
  have hp : g η*X≤P := by
    apply (le_of_mul_le_mul_right ?_ (show 0<(A+η)*X by positivity))
    change (((1-η)^2/(A+η))*X)*((A+η)*X)≤_
    convert hbig using 1; field_simp
  have hsplit := card_filter_add_card_filter_not (s := T) (IsRep K)
  have hsplit' : (P:ℝ)+((T.filter (fun n=>¬IsRep K n)).card:ℝ)=(T.card:ℝ) := by
    dsimp only [P]
    exact_mod_cast hsplit
  have hg0 : g 0 = 1/A := by simp [g]
  have hεX : ε*X≥8 := by
    have h := (div_le_iff₀ hε).mp hX8
    linarith
  change ((T.filter (fun n=>¬IsRep K n)).card:ℝ)≤_
  have hcard := card_outputTargets_le w hX.le
  have hg' := mul_le_mul_of_nonneg_right hgη hX.le
  rw [hg0] at hg'
  linarith only [hsplit',hcard,hp,hg',hεX,
    show (1-2/A+ε)*(X/2)=X/2-(1/A)*X+ε*X/2 by ring]

lemma sum_polyCount (K : ℕ) (a : ℕ→ℝ) (A T : Finset ℕ) (L : ℕ) :
    (∑ n∈T,polyCount K a A L n) = ∑ j∈range (K+1), a j*(∑ n∈T,count A L j n) := by
  unfold polyCount
  rw [Finset.sum_comm]
  simp_rw [Finset.mul_sum]

lemma poly_first_ratio (K : ℕ) (a : ℕ→ℝ) (A T : ℝ→Finset ℕ) (L : ℝ→ℕ)
    (ha : ∑ j∈range (K+1), a j = 1)
    (hm : ∀ j∈range (K+1), a j≠0 →
      Tendsto (fun X : ℝ => (∑ n∈T X,count (A X) (L X) j n)/X) atTop (nhds 1)) :
    Tendsto (fun X : ℝ => (∑ n∈T X,polyCount K a (A X) (L X) n)/X) atTop (nhds 1) := by
  simp_rw [sum_polyCount,Finset.sum_div,mul_div_assoc]
  rw [← ha]
  apply tendsto_finset_sum
  intro j hj
  by_cases h : a j=0
  · simp [h]
  · simpa only [mul_one] using (tendsto_const_nhds (x := a j)).mul (hm j hj h)

end
end Erdos10.Explicit.Signed
