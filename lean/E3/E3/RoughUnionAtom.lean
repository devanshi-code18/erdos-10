import E3.RoughUnionOrbit

/-!
# Averaging a prime hit against a distorted initial-residue law

The loss from replacing a finite progression by a complete relative orbit is additive.
The density factor multiplies the complete atom estimate, not this transport loss.
-/

namespace E3.RoughUnion

open Finset HeadSandwich

/-- Initial residue tuples on which the head law is defined. -/
abbrev Starts (K M : ℕ) := Fin K → Fin M

/-- Whether a function only sees the initial residues modulo a coarser modulus. -/
def DependsOn {K M : ℕ} (g : ℕ) (f : Starts K M → ℝ) : Prop :=
  ∀ β β', (∀ i, (β i).val % g = (β' i).val % g) → f β = f β'

/-- Finite expectation with given probability masses on the initial residues. -/
noncomputable def startMean {K M : ℕ} (ν : Starts K M → ℝ) (f : Starts K M → ℝ) : ℝ := ∑ β, ν β * f β

/-- The one-projection consequence of the head-law density bound. -/
def DensityOn {K M : ℕ} (ν : Starts K M → ℝ) (g : ℕ) (D : ℝ) : Prop :=
  ∀ f : Starts K M → ℝ, (∀ β, 0 ≤ f β) → DependsOn g f →
    startMean ν f ≤ D * (∑ β, f β) / (M : ℝ)^K

/-- The finite hit probability conditional on the initial residues. -/
noncomputable def progressionHit {K M : ℕ} (J s p : ℕ) (t : ℕ → ℕ) (β : Starts K M) : ℝ :=
  MS.cplxMean K J (fun j => hitI p t (onProgression M s (fun i => (β i).val) j))

lemma progressionHit_nonneg {K M : ℕ} (J s p : ℕ) (t : ℕ → ℕ) (β : Starts K M) :
    0 ≤ progressionHit J s p t β := by
  unfold progressionHit MS.cplxMean
  exact div_nonneg (sum_nonneg fun _ _ => hitI_nonneg p t _) (by positivity)

lemma cplxMean_translate {K d s : ℕ} (hd : 0 < d) {f : (Fin K → ℕ) → ℝ}
    (hf : Periodic (fun _ : Fin K => d) f) :
    MS.cplxMean K d (fun x => f (fun i => s+x i)) = MS.cplxMean K d f := by
  let e : (Fin K → Fin d) ≃ (Fin K → Fin d) := Equiv.piCongrRight (fun _ => shiftFin d hd s)
  unfold MS.cplxMean
  congr 1
  apply Fintype.sum_equiv e _ _
  intro x
  apply hf
  funext i
  change (s+(x i).val)%d = ((e x) i).val % d
  have he : ((e x) i).val = ((x i).val + s)%d := shiftFin_value d hd s (x i)
  rw [he, Nat.mod_mod, add_comm s]

lemma cplxMean_hitI_eq_hitProb (K p : ℕ) (t : ℕ → ℕ) :
    MS.cplxMean K (ord2 p) (hitI p t) = hitProb K p t := by
  unfold MS.cplxMean hitProb
  congr 1
  rw [Finset.card_filter]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  unfold hitI hit
  split_ifs <;> norm_num

/-- Averaging over the initial residues and one relative orbit gives exactly the full atom. -/
theorem progressionHit_uniform {K M : ℕ} (hM : 0 < M) (s p : ℕ) (t : ℕ → ℕ)
    (hd : 0 < ord2 p) :
    (∑ β : Starts K M, progressionHit (relPeriod (ord2 p) M) s p t β) / (M:ℝ)^K =
      hitProb K p t := by
  let d := ord2 p
  let T := relPeriod d M
  let f : (Fin K → ℕ) → ℝ := hitI p t
  have hf : Periodic (fun _ : Fin K => d) f := periodic_hitI (dvd_refl _) t
  have htf : Periodic (fun _ : Fin K => d) (fun x => f (fun i => s+x i)) := by
    intro a b hab
    apply hf
    funext i
    exact (show a i ≡ b i [MOD d] from congrFun hab i).add_left s
  change MS.cplxMean K M (fun β => MS.cplxMean K T (fun j => f (onProgression M s β j))) = _
  rw [progression_uniform hM, cplxMean_periodic_change (Nat.mul_pos hM (relPeriod_pos hd)) hd
    (dvd_mul_relPeriod d M) htf, cplxMean_translate hd hf]
  exact cplxMean_hitI_eq_hitProb K p t

/-- The averaged atom bound after finite progression transport, using only the relevant
projection of the head law. `D` is the density bound for `gcd(ord₂(p), M)`. -/
theorem averaged_progression_hit_le {K M J : ℕ} {ν : Starts K M → ℝ} {D : ℝ}
    (hM : 0 < M) (hJ : 0 < J) (hν : ∀ β, 0 ≤ ν β) (hν₁ : ∑ β, ν β = 1)
    (s p : ℕ) (t : ℕ → ℕ) (hd : 0 < ord2 p)
    (hD : DensityOn ν (Nat.gcd (ord2 p) M) D) :
    startMean ν (progressionHit J s p t) ≤ D * hitProb K p t + 2*(K:ℝ)*relPeriod (ord2 p) M/J := by
  let d := ord2 p
  let T := relPeriod d M
  let e := 2*(K:ℝ)*T/J
  have hpt (β : Starts K M) : progressionHit J s p t β ≤ progressionHit T s p t β + e := by
    have h := progression_transport (M := M) (s := s) hJ hd (periodic_hitI (dvd_refl d) t)
      (hitI_bound p t) (fun i => (β i).val)
    have h' := (abs_le.mp h).2
    change progressionHit J s p t β - progressionHit T s p t β ≤ e at h'
    linarith only [h']
  have hDep : DependsOn (Nat.gcd d M) (progressionHit (K := K) (M := M) T s p t) := by
    intro β β' hβ
    exact exactProgression_dependsOn_gcd (s := s) hM hd (periodic_hitI (dvd_refl d) t) β β' hβ
  have hU := hD (progressionHit T s p t) (progressionHit_nonneg T s p t) hDep
  rw [mul_div_assoc,progressionHit_uniform hM s p t hd] at hU
  calc
    _ ≤ ∑ β, ν β * (progressionHit T s p t β + e) :=
      sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hpt β) (hν β)
    _ = startMean ν (progressionHit T s p t) + e := by simp [startMean,mul_add,sum_add_distrib,← sum_mul,hν₁]
    _ ≤ _ := add_le_add_left hU e

/-- The displayed atom input is the existing complete-model subgroup atom lemma. -/
theorem averaged_progression_atom (hAtom : AtomLemma) (A : ℝ) (hA : 2 < A) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ (M J s p : ℕ) (t : ℕ → ℕ),
    0 < M → 0 < J → p.Prime → p ≠ 2 → 2 ≤ ord2 p →
    ∀ (ν : Starts K M → ℝ) (D : ℝ), (∀ β, 0 ≤ ν β) → (∑ β, ν β = 1) →
    0 ≤ D → DensityOn ν (Nat.gcd (ord2 p) M) D →
    startMean ν (progressionHit J s p t) ≤ D*(1/(p:ℝ)+C*(ord2 p:ℝ)^(-A)) +
      2*(K:ℝ)*relPeriod (ord2 p) M/J := by
  obtain ⟨K₀,C,hC⟩ := hitProb_le_atom hAtom A hA
  refine ⟨K₀,max C 0,le_max_right _ _,?_⟩
  intro K hK he M J s p t hM hJ hp hp2 hd ν D hν hν₁ hD0 hD
  refine (averaged_progression_hit_le hM hJ hν hν₁ s p t (by omega : 0 < ord2 p) hD).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ hD0
  exact (hC K hK he p t hp hp2 hd).trans (add_le_add_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) _)

end E3.RoughUnion
