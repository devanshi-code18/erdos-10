import E3.HeadSandwichBazzi
import E3.HeadSandwichRadix

/-!
# Lifting uniform residues to nearly fair Boolean words

All lifts in this file are explicit finite probability laws. Averaging a Walsh monomial over the
lift depends only on the residue blocks containing the bits of the monomial.
-/

namespace E3.HeadSandwich

open Finset

abbrev BitPositions {ι : Type*} (b : ι → ℕ) := Σ i, Fin (b i)
abbrev BlockPoints {ι : Type*} (D : ι → ℕ) := (i : ι) → Fin (D i)
abbrev BlockDecoder {ι : Type*} (b D : ι → ℕ) := (i : ι) → Bits (Fin (b i)) → Fin (D i)

def words {ι : Type*} {b : ι → ℕ} (x : Bits (BitPositions b)) (i : ι) : Bits (Fin (b i)) :=
  fun j => x ⟨i, j⟩

def wordEquiv {ι : Type*} (b : ι → ℕ) : Bits (BitPositions b) ≃ ((i : ι) → Bits (Fin (b i))) where
  toFun := words
  invFun y := fun j => y j.1 j.2
  left_inv _ := by funext j; cases j; rfl
  right_inv _ := rfl

lemma sum_bit_products {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℕ}
    (f : (i : ι) → Bits (Fin (b i)) → ℝ) :
    (∑ x : Bits (BitPositions b), ∏ i, f i (words x i)) = ∏ i, ∑ y, f i y := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (wordEquiv b) _ _ (fun _ => rfl)

open Classical in
/-- The list of words decoding to one prescribed block value. -/
noncomputable def blockFiber {ι : Type*} {b D : ι → ℕ} (dec : BlockDecoder b D)
    (i : ι) (u : Fin (D i)) : Finset (Bits (Fin (b i))) := univ.filter (fun y => dec i y = u)

open Classical in
/-- Uniform on a single block fiber. -/
noncomputable def blockLaw {ι : Type*} {b D : ι → ℕ} (dec : BlockDecoder b D)
    (i : ι) (u : Fin (D i)) (y : Bits (Fin (b i))) : ℝ :=
  if dec i y = u then ((blockFiber dec i u).card : ℝ)⁻¹ else 0

lemma blockLaw_nonneg {ι : Type*} {b D : ι → ℕ} (dec : BlockDecoder b D)
    (i : ι) (u : Fin (D i)) (y : Bits (Fin (b i))) : 0 ≤ blockLaw dec i u y := by
  unfold blockLaw; split_ifs <;> positivity

lemma blockLaw_mass {ι : Type*} {b D : ι → ℕ} (dec : BlockDecoder b D)
    {i : ι} {u : Fin (D i)} (hne : (blockFiber dec i u).Nonempty) : ∑ y, blockLaw dec i u y = 1 := by
  classical
  have hc : (0 : ℝ) < (blockFiber dec i u).card := by exact_mod_cast hne.card_pos
  unfold blockLaw
  rw [Finset.sum_ite]
  simp only [Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  change ((blockFiber dec i u).card : ℝ) * ((blockFiber dec i u).card : ℝ)⁻¹ = 1
  exact mul_inv_cancel₀ hc.ne'

/-- Product of the local uniform fiber laws. -/
noncomputable def liftLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (x : Bits (BitPositions b)) : ℝ :=
  ∏ i, blockLaw dec i (u i) (words x i)

lemma liftLaw_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (x : Bits (BitPositions b)) :
    0 ≤ liftLaw dec u x := Finset.prod_nonneg (fun i _ => blockLaw_nonneg dec i _ _)

lemma liftLaw_mass {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D)
    (hne : ∀ i, (blockFiber dec i (u i)).Nonempty) : ∑ x, liftLaw dec u x = 1 := by
  unfold liftLaw
  rw [sum_bit_products]
  exact Finset.prod_eq_one (fun i _ => blockLaw_mass dec (hne i))

/-- Lifted law is supported on the decoded block assignments. -/
lemma liftLaw_eq_zero_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) {u : BlockPoints D} {x : Bits (BitPositions b)}
    (h : ¬∀ i, dec i (words x i) = u i) : liftLaw dec u x = 0 := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  unfold liftLaw
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp [blockLaw, hi]

/-- Expectation of `f` over the fiber lift. -/
noncomputable def liftValue {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (f : Bits (BitPositions b) → ℝ) : ℝ :=
  expectation (liftLaw dec u) f

lemma liftValue_const_on_fiber {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (f : Bits (BitPositions b) → ℝ) (a : ℝ)
    (hne : ∀ i, (blockFiber dec i (u i)).Nonempty)
    (hf : ∀ x, (∀ i, dec i (words x i) = u i) → f x = a) : liftValue dec u f = a := by
  unfold liftValue expectation
  calc
    _ = ∑ x, liftLaw dec u x * a := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : ∀ i, dec i (words x i) = u i
      · rw [hf x hx]
      · rw [liftLaw_eq_zero_of_ne dec hx]; simp
    _ = a := by rw [← Finset.sum_mul, liftLaw_mass dec u hne, one_mul]

lemma abs_liftValue_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (f : Bits (BitPositions b) → ℝ)
    (hne : ∀ i, (blockFiber dec i (u i)).Nonempty) (hf : ∀ x, |f x| ≤ 1) :
    |liftValue dec u f| ≤ 1 := by
  unfold liftValue expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x, liftLaw dec u x := by
      refine sum_le_sum fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (liftLaw_nonneg dec u x)]
      simpa using mul_le_mul_of_nonneg_left (hf x) (liftLaw_nonneg dec u x)
    _ = 1 := liftLaw_mass dec u hne

/-- The bits of a finite support in the chosen block. -/
def localBits {ι : Type*} [DecidableEq ι] {b : ι → ℕ} (s : Finset (BitPositions b))
    (i : ι) : Finset (Fin (b i)) := univ.filter (fun j => (⟨i, j⟩ : BitPositions b) ∈ s)

/-- Local product for the bits in a fixed block. -/
def localWalsh {ι : Type*} [DecidableEq ι] {b : ι → ℕ} (s : Finset (BitPositions b))
    (i : ι) (y : Bits (Fin (b i))) : ℝ := walsh (localBits s i) y

lemma walsh_eq_local_products {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℕ}
    (s : Finset (BitPositions b)) (x : Bits (BitPositions b)) :
    walsh s x = ∏ i, localWalsh s i (words x i) := by
  classical
  unfold walsh localWalsh
  rw [← Finset.prod_fiberwise s (fun j => j.1) (fun j => if x j then (-1 : ℝ) else 1)]
  refine prod_congr rfl fun i _ => ?_
  symm
  refine Finset.prod_bij (fun (j : Fin (b i)) _ => (⟨i,j⟩ : BitPositions b)) ?_ ?_ ?_ ?_
  · intro j hj
    simp only [localBits, mem_filter, mem_univ, true_and] at hj
    exact mem_filter.mpr ⟨hj, rfl⟩
  · intro j _ l _ hjl
    exact Fin.ext (congrArg (fun k : BitPositions b => k.2.val) hjl)
  · rintro ⟨p, j⟩ hj
    obtain ⟨hj, hpi⟩ := mem_filter.mp hj
    change p = i at hpi
    subst p
    exact ⟨j, by simp [localBits, hj], rfl⟩
  · intro j _; rfl

lemma liftValue_walsh_eq_prod {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (s : Finset (BitPositions b)) :
    liftValue dec u (walsh s) = ∏ i, ∑ y, blockLaw dec i (u i) y * localWalsh s i y := by
  unfold liftValue expectation liftLaw
  simp_rw [walsh_eq_local_products s, ← Finset.prod_mul_distrib]
  exact sum_bit_products (fun (i : ι) (y : Bits (Fin (b i))) => blockLaw dec i (u i) y * localWalsh s i y)

/-- Walsh moments of the lift see only the selected blocks. -/
lemma liftValue_walsh_congr {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) {u v : BlockPoints D} (s : Finset (BitPositions b))
    (hne : ∀ i z, (blockFiber dec i z).Nonempty)
    (h : ∀ i ∈ s.image Sigma.fst, u i = v i) :
    liftValue dec u (walsh s) = liftValue dec v (walsh s) := by
  classical
  rw [liftValue_walsh_eq_prod, liftValue_walsh_eq_prod]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s.image Sigma.fst
  · rw [h i hi]
  · have he : localBits s i = ∅ := by
      unfold localBits
      refine Finset.filter_eq_empty_iff.mpr fun j _ hj => hi ?_
      exact Finset.mem_image.mpr ⟨⟨i,j⟩, hj, rfl⟩
    simp [localWalsh, he, blockLaw_mass dec (hne i (u i)), blockLaw_mass dec (hne i (v i))]

/-- Uniform mass on a finite type. -/
noncomputable def uniform {T : Type*} [Fintype T] : T → ℝ := fun _ => (Fintype.card T : ℝ)⁻¹

lemma card_blockWords {ι : Type*} [Fintype ι] [DecidableEq ι] (b : ι → ℕ) :
    Fintype.card (Bits (BitPositions b)) = ∏ i, Fintype.card (Bits (Fin (b i))) :=
  (Fintype.card_congr (wordEquiv b)).trans Fintype.card_pi

lemma fair_eq_product {ι : Type*} [Fintype ι] [DecidableEq ι] {b : ι → ℕ}
    (x : Bits (BitPositions b)) :
    fair x = ∏ i, (Fintype.card (Bits (Fin (b i))) : ℝ)⁻¹ := by
  unfold fair
  rw [card_blockWords]
  push_cast
  rw [Finset.prod_inv_distrib]

lemma uniform_blockPoints {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
    (u : BlockPoints D) : uniform u = ∏ i, (D i : ℝ)⁻¹ := by
  unfold uniform
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin, Nat.cast_prod, Finset.prod_inv_distrib]

lemma sum_uniform_liftLaw {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (x : Bits (BitPositions b)) :
    (∑ u : BlockPoints D, uniform u * liftLaw dec u x) =
      ∏ i, (D i : ℝ)⁻¹ * ((blockFiber dec i (dec i (words x i))).card : ℝ)⁻¹ := by
  classical
  simp_rw [uniform_blockPoints, liftLaw, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun i : ι => Fin (D i))
    (fun i z => (D i : ℝ)⁻¹ * blockLaw dec i z (words x i))]
  refine prod_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single (dec i (words x i))]
  · simp [blockLaw]
  · intro z _ hz
    simp [blockLaw, Ne.symm hz]
  · simp

/-- A product lower bound on rounding fiber masses gives domination of the averaged lift. -/
theorem uniform_lift_dominated {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (ρ : ℝ) (hρ : 0 < ρ)
    (hD : ∀ i, 0 < D i)
    (hcard : ∀ i z, ρ * Fintype.card (Bits (Fin (b i))) ≤ (D i : ℝ) * (blockFiber dec i z).card)
    (hρprod : (1 / 2 : ℝ) ≤ ρ ^ Fintype.card ι) (x : Bits (BitPositions b)) :
    (∑ u : BlockPoints D, uniform u * liftLaw dec u x) ≤ 2 * fair x := by
  rw [sum_uniform_liftLaw, fair_eq_product]
  let z (i : ι) := dec i (words x i)
  have hm : ∀ i, (0 : ℝ) < (D i : ℝ) * (blockFiber dec i (z i)).card := fun i =>
    (mul_pos hρ (by positivity)).trans_le (hcard i (z i))
  have hw : ∀ i, (0 : ℝ) < Fintype.card (Bits (Fin (b i))) := fun i => by positivity
  simp_rw [← mul_inv]
  have hh : ∀ i ∈ (Finset.univ : Finset ι), ((D i : ℝ) * (blockFiber dec i (z i)).card)⁻¹ ≤
      (ρ * Fintype.card (Bits (Fin (b i))))⁻¹ := fun i _ =>
    (inv_le_inv₀ (hm i) (mul_pos hρ (hw i))).2 (hcard i (z i))
  refine (Finset.prod_le_prod₀ (fun i _ => inv_nonneg.mpr (hm i).le) hh).trans ?_
  simp_rw [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have h2 : (ρ ^ Fintype.card ι)⁻¹ ≤ 2 := by
    have h := (inv_le_inv₀ (pow_pos hρ _) (by norm_num : (0 : ℝ) < 1 / 2)).2 hρprod
    norm_num at h ⊢
    exact h
  exact mul_le_mul_of_nonneg_right (by simpa only [inv_pow] using h2) (by positivity)

lemma liftValue_sum {ι H : Type*} [Fintype ι] [DecidableEq ι] [Fintype H] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (u : BlockPoints D) (c : H → ℝ) (f : H → Bits (BitPositions b) → ℝ) :
    liftValue dec u (fun x => ∑ h, c h * f h x) = ∑ h, c h * liftValue dec u (f h) := by
  unfold liftValue expectation
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun h _ => sum_congr rfl fun x _ => by ring

lemma liftValue_mono {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ} (dec : BlockDecoder b D)
    (u : BlockPoints D) {f g : Bits (BitPositions b) → ℝ} (h : ∀ x, f x ≤ g x) :
    liftValue dec u f ≤ liftValue dec u g := expectation_mono (liftLaw_nonneg dec u) h

lemma liftValue_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ} (dec : BlockDecoder b D)
    (u : BlockPoints D) (f g : Bits (BitPositions b) → ℝ) :
    liftValue dec u (fun x => f x - g x) = liftValue dec u f - liftValue dec u g :=
  expectation_sub _ _ _

lemma expectation_uniform_lift_le {ι : Type*} [Fintype ι] [DecidableEq ι] {b D : ι → ℕ}
    (dec : BlockDecoder b D) (f : Bits (BitPositions b) → ℝ) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ x, (∑ u : BlockPoints D, uniform u * liftLaw dec u x) ≤ 2 * fair x) :
    expectation uniform (fun u => liftValue dec u f) ≤ 2 * expectation fair f := by
  unfold liftValue expectation
  simp_rw [mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x) (hf x)

end E3.HeadSandwich
