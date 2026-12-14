module
public import E1.ActualVariance
@[expose] public section

open Finset Filter Topology
open scoped BigOperators Classical
noncomputable section
namespace Erdos10.E1

/-- The paper's polylogarithmic prime cutoff. -/
def actualPrimeCutoff (X : ℕ) : ℕ := ⌊(Real.log (X:ℝ))^3⌋₊

/-- A single interval has exactly `X` integers. Passing to the closed
interval costs at most one integer, treated separately. -/
def blockMean (X : ℕ) (f : ℕ→ℝ) : ℝ := (X:ℝ)⁻¹*∑ n∈Finset.Ioc X (2*X),f n

def classMark (m : ℕ) (a : ZMod m) (n : ℕ) : ℝ := if (n:ZMod m)=a then 1 else 0

def unitMark {N : ℕ} (u r : ZMod N) : ℝ := if IsUnit (r-u) then 1 else 0

def pairModel (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (u v : ZMod (Erdos10.Variance.PP Q)) : ℝ :=
  ((Erdos10.Variance.PP Q:ℝ)⁻¹) * ∑ b,unitMark u b*unitMark v b

/-- Specialized fundamental lemma of the combinatorial sieve (e.g.
Halberstam–Richert, *Sieve Methods*, fundamental lemma), at level
`X^(1/2)`, for dimension at most 2 and `z=(log X)^3`.
For a fixed head class, one or two forbidden residue classes per tail prime
are allowed; taking `u=v` gives dimension 1. The right-hand side is exactly
its finite uniform CRT product. The empty tail includes plain head-class
equidistribution. The error is uniform in the two residue shifts, not an
assumption about the final density or its variance. -/
def FundamentalSieve12Input : Prop := ∀ m : ℕ, 0 < m → ∀ η : ℝ, 0 < η →
  ∀ᶠ X : ℕ in atTop, ∀ (Q : Finset ℕ) (hQ : Q⊆oddPrimesLE (actualPrimeCutoff X)),
    Nat.Coprime m (Erdos10.Variance.PP Q) →
    ∀ a : ZMod m, ∀ u v : ZMod (Erdos10.Variance.PP Q),
    let _ : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (oddPrimesLE_spec _ q (hQ hq)).1⟩
    let c := (m:ℝ)⁻¹*pairModel Q u v
    let d := blockMean X (fun n => classMark m a n * (unitMark u (n:ZMod (Erdos10.Variance.PP Q))*unitMark v (n:ZMod (Erdos10.Variance.PP Q))))
    (1-η)*c≤d ∧ d≤(1+η)*c

private lemma blockMean_mul (X : ℕ) (c : ℝ) (f : ℕ→ℝ) : blockMean X (fun n => c*f n)=c*blockMean X f := by
  unfold blockMean
  rw [←Finset.mul_sum]
  ring

private lemma blockMean_sum {A : Type*} [Fintype A] (X : ℕ) (f : A→ℕ→ℝ) :
    blockMean X (fun n => ∑ i,f i n)=∑ i,blockMean X (f i) := by
  unfold blockMean
  rw [Finset.sum_comm,Finset.mul_sum]

private lemma blockMean_sub (X : ℕ) (f g : ℕ→ℝ) : blockMean X (fun n => f n-g n)=blockMean X f-blockMean X g := by
  unfold blockMean
  rw [Finset.sum_sub_distrib,mul_sub]

private lemma blockMean_add (X : ℕ) (f g : ℕ→ℝ) : blockMean X (fun n => f n+g n)=blockMean X f+blockMean X g := by
  unfold blockMean
  rw [Finset.sum_add_distrib,mul_add]

private lemma unitMark_sq {N : ℕ} (u r : ZMod N) : unitMark u r*unitMark u r=unitMark u r := by
  unfold unitMark
  split <;> norm_num

private lemma weightedDens_eq_marks {A : Type*} [Fintype A] (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (b : ZMod (Erdos10.Variance.PP Q)) :
    weightedDens Q w u b=(Erdos10.Variance.VV Q)⁻¹*∑ i,w i*unitMark (u i) b := by
  unfold weightedDens unitMark
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  split <;> simp_all

def observedPair (X m : ℕ) (N : ℕ) (a : ZMod m) (u v : ZMod N) : ℝ :=
  blockMean X (fun n => classMark m a n * (unitMark u (n:ZMod N)*unitMark v (n:ZMod N)))

private lemma sieve_mix {I : Type*} [Fintype I] (X m : ℕ) (a : ZMod m) (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (η : ℝ) (left right : I→ZMod (Erdos10.Variance.PP Q)) (c : I→ℝ) (hc : ∀ i,0≤c i)
    (hobs : ∀ u v,
      (1-η)*((m:ℝ)⁻¹*pairModel Q u v)≤observedPair X m (Erdos10.Variance.PP Q) a u v ∧
      observedPair X m (Erdos10.Variance.PP Q) a u v≤(1+η)*((m:ℝ)⁻¹*pairModel Q u v)) :
    let x := fun n => classMark m a n * ∑ i,c i*(unitMark (left i) (n:ZMod (Erdos10.Variance.PP Q))*unitMark (right i) (n:ZMod (Erdos10.Variance.PP Q)))
    let s := (m:ℝ)⁻¹ * ∑ i,c i*pairModel Q (left i) (right i)
    (1-η)*s≤blockMean X x ∧ blockMean X x≤(1+η)*s := by
  dsimp only
  have hL (n : ℕ) : classMark m a n * (∑ i, c i * (unitMark (left i) (n:ZMod (Erdos10.Variance.PP Q))*unitMark (right i) (n:ZMod (Erdos10.Variance.PP Q)))) =
      ∑ i, c i * (classMark m a n * (unitMark (left i) (n:ZMod (Erdos10.Variance.PP Q))*unitMark (right i) (n:ZMod (Erdos10.Variance.PP Q)))) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [hL,blockMean_sum,blockMean_mul]
  have h1 := Finset.sum_le_sum (fun i (_ : i∈(univ:Finset I)) =>
    mul_le_mul_of_nonneg_left (hobs (left i) (right i)).1 (hc i))
  have h2 := Finset.sum_le_sum (fun i (_ : i∈(univ:Finset I)) =>
    mul_le_mul_of_nonneg_left (hobs (left i) (right i)).2 (hc i))
  unfold observedPair at h1 h2
  simp only [Finset.mul_sum] at h1 h2 ⊢
  constructor
  · refine le_trans (le_of_eq ?_) h1
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · refine h2.trans_eq ?_
    exact Finset.sum_congr rfl (fun _ _ => by ring)

private lemma sieve_mix_model {I : Type*} [Fintype I] (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)]
    (left right : I→ZMod (Erdos10.Variance.PP Q)) (c : I→ℝ) :
    ∑ i,c i*pairModel Q (left i) (right i)=(Erdos10.Variance.PP Q:ℝ)⁻¹*
      ∑ b,∑ i,c i*(unitMark (left i) b*unitMark (right i) b) := by
  unfold pairModel
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro _ _
  apply Finset.sum_congr rfl
  intro _ _
  ring

/-- The raw dimension-1/2 sieve comparison implies the centered moment
comparison for arbitrary finite nonnegative weights, including the conditional
box law. A covered head contributes no error and is handled separately. -/
theorem sieve_centered_tail_moment {A : Type*} [Fintype A]
    (X m : ℕ) (a : ZMod m) (Q : Finset ℕ) [Fact (∀ q∈Q,q.Prime)] (hQ : ∀ q∈Q,q≠2)
    (η V : ℝ) (hη : 0≤η) (w : A→ℝ) (u : A→ZMod (Erdos10.Variance.PP Q)) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1)
    (h0 : blockMean X (classMark m a) ≤ (1+η)*(m:ℝ)⁻¹)
    (hobs : ∀ u v,
      (1-η)*((m:ℝ)⁻¹*pairModel Q u v)≤observedPair X m (Erdos10.Variance.PP Q) a u v ∧
      observedPair X m (Erdos10.Variance.PP Q) a u v≤(1+η)*((m:ℝ)⁻¹*pairModel Q u v))
    (hVar : (Erdos10.Variance.PP Q:ℝ)⁻¹*(∑ b,(weightedDens Q w u b-1)^2)≤V) :
    blockMean X (fun n => classMark m a n * (weightedDens Q w u (n:ZMod (Erdos10.Variance.PP Q))-1)^2)
      ≤ (m:ℝ)⁻¹*(V+η*(4+V)) := by
  let N := Erdos10.Variance.PP Q
  let v := Erdos10.Variance.VV Q
  let D := weightedDens Q w u
  let M1 (b : ZMod N) := D b
  let M2 (b : ZMod N) := (D b)^2
  have hV : 0<v := Erdos10.Variance.VV_pos Q hQ
  let c₁ (i : A) := v⁻¹*w i
  let c₂ (i : A×A) := v⁻¹^2*(w i.1*w i.2)
  have h1 (b : ZMod N) : (∑ i,c₁ i*(unitMark (u i) b*unitMark (u i) b))=M1 b := by
    change _ = weightedDens Q w u b
    rw [weightedDens_eq_marks]
    simp only [unitMark_sq,c₁,Finset.mul_sum,mul_assoc]
    rfl
  have h2 (b : ZMod N) : (∑ i : A×A,c₂ i*(unitMark (u i.1) b*unitMark (u i.2) b))=M2 b := by
    change _=(weightedDens Q w u b)^2
    rw [weightedDens_eq_marks,mul_pow,Fintype.sum_prod_type]
    simp only [pow_two,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    dsimp [c₂]
    ring
  have b1 := (sieve_mix X m a Q η u u c₁ (fun i => mul_nonneg (inv_nonneg.mpr hV.le) (hw i)) hobs).1
  have b2 := (sieve_mix X m a Q η (fun x : A×A => u x.1) (fun x : A×A => u x.2) c₂
    (fun i => mul_nonneg (sq_nonneg _) (mul_nonneg (hw i.1) (hw i.2))) hobs).2
  rw [sieve_mix_model Q u u c₁] at b1
  rw [sieve_mix_model Q (fun x : A×A => u x.1) (fun x : A×A => u x.2) c₂] at b2
  simp only [h1] at b1
  simp only [h2] at b2
  have hu := weighted_density_mean Q hQ w u hs
  change (N:ℝ)⁻¹*(∑ b,M1 b)=1 at hu
  rw [hu,mul_one] at b1
  have hTwo : (N:ℝ)⁻¹*(∑ b,M2 b)≤1+V := by
    have hIdentity (b : ZMod N) : (D b-1)^2=M2 b-2*M1 b+1 := by dsimp [M2,M1]; ring
    change (N:ℝ)⁻¹*(∑ b,(D b-1)^2)≤V at hVar
    simp_rw [hIdentity,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at hVar
    simp only [Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one] at hVar
    have hN : (N:ℝ)≠0 := by exact_mod_cast Erdos10.Variance.PP_ne_zero Q
    have hI := inv_mul_cancel₀ hN
    nlinarith only [hVar,hu,hI]
  have hTwo' := b2.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hTwo (by positivity : 0≤(m:ℝ)⁻¹)) (by positivity : 0≤1+η))
  have hExpand (n : ℕ) : classMark m a n*(D (n:ZMod N)-1)^2 =
    (classMark m a n*M2 (n:ZMod N)-2*(classMark m a n*M1 (n:ZMod N))) + classMark m a n := by dsimp [M2,M1]; ring
  change blockMean X (fun n => classMark m a n*(D (n:ZMod N)-1)^2)≤_
  simp_rw [hExpand]
  rw [blockMean_add,blockMean_sub,blockMean_mul]
  nlinarith only [h0,b1,hTwo']

lemma actual_class_equidistribution_upper (hS : FundamentalSieve12Input) (m : ℕ) (hm : 0 < m) (η : ℝ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, ∀ a : ZMod m, blockMean X (classMark m a) ≤ (1+η)*(m:ℝ)⁻¹ := by
  filter_upwards [hS m hm η hη] with X hX
  intro a
  have h := (hX ∅ (by simp) (by simp [Erdos10.Variance.PP]) a 0 0).2
  let _ : Fact (∀ q∈(∅:Finset ℕ),q.Prime) := ⟨by simp⟩
  have hMark (b : ZMod (Erdos10.Variance.PP ∅)) : unitMark 0 b=1 := by
    let _ : Subsingleton (ZMod (Erdos10.Variance.PP ∅)) := by
      rw [show Erdos10.Variance.PP ∅=1 by simp [Erdos10.Variance.PP]]
      infer_instance
    have h1 : b-0=1 := Subsingleton.elim _ _
    unfold unitMark
    rw [h1,ite_eq_left isUnit_one]
  have hPair : pairModel (∅:Finset ℕ) 0 0=1 := by
    have hh : (∑ b : ZMod (Erdos10.Variance.PP ∅),unitMark 0 b*unitMark 0 b)=(Erdos10.Variance.PP ∅:ℝ) := by
      simp only [hMark,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul,mul_one]
    rw [pairModel,hh]
    norm_num [Erdos10.Variance.PP]
  change observedPair X m (Erdos10.Variance.PP ∅) a 0 0≤(1+η)*((m:ℝ)⁻¹*pairModel (∅:Finset ℕ) 0 0) at h
  simpa only [observedPair,hMark,one_mul,mul_one,hPair] using h

/-- Partition over an actual integer's head residue without discarding any
arithmetic dependence between the residue and the quantity being averaged. -/
lemma blockMean_class_partition (X m : ℕ) [NeZero m] (f : ZMod m→ℕ→ℝ) :
    blockMean X (fun n => f (n:ZMod m) n)=∑ a,blockMean X (fun n => classMark m a n*f a n) := by
  rw [←blockMean_sum]
  apply congrArg (blockMean X)
  funext n
  symm
  rw [Finset.sum_eq_single (n:ZMod m)]
  · simp [classMark]
  · intro a _ ha
    simp [classMark,Ne.symm ha]
  · simp

/-- Exact count-to-mean identity for a predicate on integers. -/
lemma blockMean_filter_count (X : ℕ) (p : ℕ→Prop) : blockMean X (fun n => if p n then 1 else 0) =
    (((Finset.Ioc X (2*X)).filter p).card:ℝ)/(X:ℝ) := by
  unfold blockMean
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,div_eq_inv_mul]

end Erdos10.E1
