import E6.SignedInterface
import E6.Uncond325

/-! # The signed count vanishes on failures; finite orthogonality needs no positivity. -/

namespace Erdos10.Explicit.Signed

open Finset Filter MeasureTheory Erdos10.Uncond
open scoped Topology Classical

noncomputable section

inductive Layout where
  | window | prefix
  deriving DecidableEq

def bitLength (X : ℝ) : ℕ := ⌊Real.logb 2 X - Real.sqrt (Real.logb 2 X)⌋₊

def outputTargets (w : Layout) (X : ℝ) : Finset ℕ :=
  match w with
  | .window => targets X
  | .prefix => oddUpTo X

def inputPrimes (w : Layout) (X : ℝ) : Finset ℕ :=
  let B := match w with
    | .window => ⌊2*X⌋₊
    | .prefix => ⌊X⌋₊
  (allPrimes B).filter (fun p => Odd p ∧ match w with
      | .window => X - 10*(2^(bitLength X):ℕ) < (p:ℝ)
      | .prefix => True)

def z (X α : ℝ) : ℂ := dyadic (bitLength X) α

def primeSpectrum (A : Finset ℕ) (α : ℝ) : ℂ :=
  ∑ p ∈ A, (Real.log (p:ℝ):ℂ)*phase ((p:ℝ)*α)

def S (w : Layout) (X α : ℝ) : ℂ := primeSpectrum (inputPrimes w X) α

def count (A : Finset ℕ) (L j n : ℕ) : ℝ :=
  (∑ p ∈ A, ∑ a : Fin j → Fin L, if p+sa a=n then Real.log (p:ℝ) else 0)/(L:ℝ)^j

def signedCount (w : Layout) (X : ℝ) (n : ℕ) : ℝ :=
  (count (inputPrimes w X) (bitLength X) 10 n-
    correction*count (inputPrimes w X) (bitLength X) 9 n)/(1-correction)

lemma inputPrime_odd_prime {w : Layout} {X : ℝ} {p : ℕ} (hp : p∈inputPrimes w X) :
    p.Prime ∧ Odd p :=
  ⟨(mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2.1⟩

lemma good_sa {j L : ℕ} (a : Fin j → Fin L) : GoodShift j (sa a) := by
  refine ⟨List.ofFn (fun i => (a i:ℕ)+1),by simp,?_,?_⟩
  · intro c hc
    simp only [List.mem_ofFn] at hc
    obtain ⟨i,rfl⟩ := hc
    omega
  · rw [List.map_ofFn,List.sum_ofFn]; rfl

lemma sum_eq_rep {j L n p : ℕ} (a : Fin j → Fin L) (hp : p.Prime) (ho : Odd p)
    (hn : p+sa a=n) : IsRep j n := by
  obtain ⟨l,hl,_,hs⟩ := good_sa a
  exact ⟨p,hp,ho,l,hl,by omega⟩

lemma count_eq_zero_of_not_rep {w : Layout} {X : ℝ} {j k n : ℕ}
    (hj : j≤k) (hn : ¬ IsRep k n) : count (inputPrimes w X) (bitLength X) j n=0 := by
  unfold count
  rw [Finset.sum_eq_zero,zero_div]
  intro p hp
  refine Finset.sum_eq_zero fun a _ => if_neg fun he => ?_
  exact hn ((sum_eq_rep a (inputPrime_odd_prime hp).1 (inputPrime_odd_prime hp).2 he).mono hj)

lemma signedCount_eq_zero {w : Layout} {X : ℝ} {n : ℕ} (hn : ¬ IsRep 10 n) : signedCount w X n=0 := by
  rw [signedCount,count_eq_zero_of_not_rep (by norm_num : 10≤10) hn,
      count_eq_zero_of_not_rep (by norm_num : 9≤10) hn]
  simp

lemma card_prefix_le {X : ℝ} (hX : 0≤X) : ((oddUpTo X).card:ℝ)≤X/2+2 := by
  have hi : Set.InjOn (fun n : ℕ => n/2) (oddUpTo X : Set ℕ) := by
    intro n hn m hm he
    have hon := (mem_filter.mp hn).2
    have hom := (mem_filter.mp hm).2
    rcases hon with ⟨i,rfl⟩
    rcases hom with ⟨j,rfl⟩
    dsimp only at he
    omega
  have hs : (oddUpTo X).image (fun n => n/2) ⊆ range (⌊X⌋₊/2+1) := by
    intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    have h := (mem_Icc.mp (mem_filter.mp hm).1).2
    exact mem_range.mpr (by omega)
  have hc := card_le_card hs
  rw [card_image_of_injOn hi,card_range] at hc
  have h : ((⌊X⌋₊/2:ℕ):ℝ)≤(⌊X⌋₊:ℝ)/2 := Nat.cast_div_le
  have hd : (((oddUpTo X).card:ℕ):ℝ)≤((⌊X⌋₊/2+1:ℕ):ℝ) := by exact_mod_cast hc
  push_cast at hd
  linarith [Nat.floor_le hX]

lemma card_outputTargets_le (w : Layout) {X : ℝ} (hX : 0≤X) :
    ((outputTargets w X).card:ℝ)≤X/2+2 := by
  cases w
  · exact card_targets_le hX
  · exact card_prefix_le hX

lemma signed_cauchy (T : Finset ℕ) (f : ℕ→ℝ) (h : ∀ n∈T, ¬ IsRep 10 n → f n=0) :
    (∑ n ∈ T, f n)^2 ≤ ((T.filter (IsRep 10)).card:ℝ)*(∑ n ∈ T, f n^2) := by
  have hs : (∑ n ∈ T.filter (IsRep 10), f n) = ∑ n ∈ T, f n :=
    sum_filter_of_ne (fun n hn hne => by by_contra hnr; exact hne (h n hn hnr))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (T.filter (IsRep 10)) (fun _ => (1:ℝ)) f
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hs] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun n _ _ => sq_nonneg _))
    (Nat.cast_nonneg _))

/-- Asymptotic Cauchy–Schwarz, applicable to a signed count supported on represented targets. -/
theorem failures_of_moments (w : Layout) (A : ℝ) (hA : 0<A)
    (h₁ : ∀ ε>0, ∀ᶠ X : ℝ in atTop, (1-ε)*X≤∑ n∈outputTargets w X,signedCount w X n)
    (h₂ : ∀ ε>0, ∀ᶠ X : ℝ in atTop, (∑ n∈outputTargets w X,signedCount w X n^2)≤(A+ε)*X) :
    ∀ ε>0, ∀ᶠ X : ℝ in atTop,
      (((outputTargets w X).filter (fun n => ¬ IsRep 10 n)).card:ℝ)≤(1-2/A+ε)*(X/2) := by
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
  filter_upwards [h₁ η hη0,h₂ η hη0,eventually_ge_atTop (8/ε),eventually_ge_atTop (1:ℝ)]
    with X hsum hsquare hX8 hX1
  have hX : 0<X := by linarith
  let T := outputTargets w X
  let P : ℝ := (T.filter (IsRep 10)).card
  have hC := signed_cauchy T (signedCount w X) (fun _ _ => signedCount_eq_zero)
  have hlow : ((1-η)*X)^2≤(∑ n∈T,signedCount w X n)^2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith) hX.le) hsum _
  have hbig : ((1-η)*X)^2≤P*((A+η)*X) :=
    (hlow.trans hC).trans (mul_le_mul_of_nonneg_left hsquare (Nat.cast_nonneg _))
  have hp : g η*X≤P := by
    apply (le_of_mul_le_mul_right ?_ (show 0<(A+η)*X by positivity))
    change (((1-η)^2/(A+η))*X)*((A+η)*X)≤_
    convert hbig using 1; field_simp
  have hsplit := card_filter_add_card_filter_not (s := T) (IsRep 10)
  have hsplit' : (P:ℝ)+((T.filter (fun n=>¬IsRep 10 n)).card:ℝ)=(T.card:ℝ) := by
    dsimp only [P]
    exact_mod_cast hsplit
  have hg0 : g 0 = 1/A := by simp [g]
  have hεX : ε*X≥8 := by
    have h := (div_le_iff₀ hε).mp hX8
    linarith
  change ((T.filter (fun n=>¬IsRep 10 n)).card:ℝ)≤_
  have hcard := card_outputTargets_le w hX.le
  have hg' := mul_le_mul_of_nonneg_right hgη hX.le
  rw [hg0] at hg'
  linarith only [hsplit',hcard,hp,hg',hεX,
    show (1-2/A+ε)*(X/2)=X/2-(1/A)*X+ε*X/2 by ring]

end
end Erdos10.Explicit.Signed
