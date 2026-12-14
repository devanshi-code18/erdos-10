import ErdosE0.SumProduct

/-!
# `ℓ¹`, `ℓ²` and additive convolution of real functions on `ZMod p`; Parseval

* `conv f g x = ∑_y f y g (x − y)`; `l1`, `l2sq`, `l2 = √l2sq`.
* Minkowski (`l2_add_le`, `l2_sum_le`), Young (`l2_conv_le`: `‖f * g‖₂ ≤ ‖f‖₁ ‖g‖₂`).
* `fhat f t = ∑_x f x e(tx/p)`; `fhat_conv`, Parseval `sum_norm_fhat_sq`.
* `selfConv μ j`: `μ` convolved with itself `2^j` times (`ν₀ = μ`, `ν_{j+1} = ν_j * ν_j`).
-/

namespace Erdos10.E0

open Finset

variable {p : ℕ} [NeZero p]

noncomputable def conv (f g : ZMod p → ℝ) (x : ZMod p) : ℝ := ∑ y, f y * g (x - y)
noncomputable def l1 (f : ZMod p → ℝ) : ℝ := ∑ x, |f x|
noncomputable def l2sq (f : ZMod p → ℝ) : ℝ := ∑ x, f x ^ 2
noncomputable def l2 (f : ZMod p → ℝ) : ℝ := Real.sqrt (l2sq f)

theorem l2sq_nonneg (f : ZMod p → ℝ) : 0 ≤ l2sq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
theorem l2_nonneg (f : ZMod p → ℝ) : 0 ≤ l2 f := Real.sqrt_nonneg _
theorem l2_sq (f : ZMod p → ℝ) : l2 f ^ 2 = l2sq f := Real.sq_sqrt (l2sq_nonneg f)

theorem conv_comm (f g : ZMod p → ℝ) : conv f g = conv g f := by
  funext x
  unfold conv
  exact Fintype.sum_equiv ((Equiv.subLeft x)) _ _ (fun y => by simp [mul_comm])

theorem l2_add_le (f g : ZMod p → ℝ) : l2 (f + g) ≤ l2 f + l2 g := by
  unfold l2
  rw [Real.sqrt_le_left (by positivity)]
  have cs := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ f g
  have e : l2sq (f + g) = l2sq f + 2 * ∑ x, f x * g x + l2sq g := by
    unfold l2sq
    simp only [Pi.add_apply, add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1; exact Finset.sum_congr rfl fun x _ => by ring
  rw [e, add_sq, Real.sq_sqrt (l2sq_nonneg f), Real.sq_sqrt (l2sq_nonneg g)]
  unfold l2sq at *
  nlinarith

theorem l2_smul (c : ℝ) (f : ZMod p → ℝ) : l2 (c • f) = |c| * l2 f := by
  unfold l2 l2sq
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem l2_sum_le {ι : Type*} (s : Finset ι) (F : ι → ZMod p → ℝ) :
    l2 (∑ i ∈ s, F i) ≤ ∑ i ∈ s, l2 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [l2, l2sq]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (l2_add_le _ _).trans (by linarith)

theorem l2_translate (g : ZMod p → ℝ) (y : ZMod p) : l2 (fun x => g (x - y)) = l2 g := by
  unfold l2 l2sq
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => rfl)

/-- **Young's inequality** `‖f * g‖₂ ≤ ‖f‖₁ ‖g‖₂`. -/
theorem l2_conv_le (f g : ZMod p → ℝ) : l2 (conv f g) ≤ l1 f * l2 g := by
  have e : conv f g = ∑ y, f y • (fun x => g (x - y)) := by
    funext x; simp [conv, Finset.sum_apply]
  rw [e]
  refine (l2_sum_le _ _).trans ?_
  simp only [l2_smul, l2_translate]
  rw [l1, Finset.sum_mul]

theorem l2_conv_le' (f g : ZMod p → ℝ) : l2 (conv f g) ≤ l2 f * l1 g := by
  rw [conv_comm, mul_comm]; exact l2_conv_le g f

theorem l1_eq_sum_of_nonneg {f : ZMod p → ℝ} (hf : ∀ x, 0 ≤ f x) : l1 f = ∑ x, f x := by
  unfold l1; exact Finset.sum_congr rfl fun x _ => abs_of_nonneg (hf x)

theorem conv_nonneg {f g : ZMod p → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (x : ZMod p) :
    0 ≤ conv f g x := Finset.sum_nonneg fun y _ => mul_nonneg (hf y) (hg _)

theorem sum_conv (f g : ZMod p → ℝ) : ∑ x, conv f g x = (∑ x, f x) * (∑ x, g x) := by
  unfold conv
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => rfl)

theorem conv_le_of_le {f g : ZMod p → ℝ} (hf : ∀ x, 0 ≤ f x) {c : ℝ} (hg : ∀ x, g x ≤ c)
    (x : ZMod p) : conv f g x ≤ (∑ y, f y) * c := by
  unfold conv
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hg _) (hf y)

/-- Fourier transform `f̂(t) = ∑_x f x e(tx/p)`. -/
noncomputable def fhat (f : ZMod p → ℝ) (t : ZMod p) : ℂ := ∑ x, (f x : ℂ) * ZMod.stdAddChar (t * x)

theorem fhat_conv (f g : ZMod p → ℝ) (t : ZMod p) : fhat (conv f g) t = fhat f t * fhat g t := by
  unfold fhat conv
  rw [Finset.sum_mul_sum]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight y) _ _ (fun x => ?_)
  simp only [Equiv.subRight_apply]
  rw [show t * x = t * y + t * (x - y) by ring, AddChar.map_add_eq_mul]
  ring

theorem norm_sq_eq_mul_conj (z : ℂ) : (‖z‖ : ℂ) ^ 2 = z * (starRingEnd ℂ) z := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring

theorem conj_stdAddChar (a : ZMod p) :
    (starRingEnd ℂ) (ZMod.stdAddChar a) = ZMod.stdAddChar (-a) := by
  have h1 : ‖(ZMod.stdAddChar a : ℂ)‖ = 1 := by rw [ZMod.stdAddChar_apply, Circle.norm_coe]
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj h1]

/-- **Parseval**: `∑_t |f̂(t)|² = p ∑_x f(x)²`. -/
theorem sum_norm_fhat_sq (f : ZMod p → ℝ) : ∑ t, ‖fhat f t‖ ^ 2 = p * l2sq f := by
  have key : ∀ t, ((‖fhat f t‖ ^ 2 : ℝ) : ℂ) =
      ∑ x, ∑ y, (f x : ℂ) * f y * ZMod.stdAddChar (t * (x - y)) := by
    intro t
    push_cast
    rw [norm_sq_eq_mul_conj, fhat, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have e : (ZMod.stdAddChar (t * (x - y)) : ℂ) =
        ZMod.stdAddChar (t * x) * ZMod.stdAddChar (-(t * y)) := by
      rw [← AddChar.map_add_eq_mul]; ring_nf
    rw [e, (starRingEnd ℂ).map_mul, Complex.conj_ofReal, conj_stdAddChar]
    ring
  have hsum : ∀ x y : ZMod p, ∑ t : ZMod p, (ZMod.stdAddChar (t * (x - y)) : ℂ) =
      if x = y then (p : ℂ) else 0 := by
    intro x y
    have h := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod p) ℂ)) (x - y)
      (ZMod.isPrimitive_stdAddChar p)
    rw [ZMod.card] at h
    rw [h]
    by_cases hxy : x = y
    · simp [hxy]
    · simp [hxy, sub_eq_zero]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [key]
  calc ∑ t, ∑ x, ∑ y, (f x : ℂ) * f y * ZMod.stdAddChar (t * (x - y))
      = ∑ x, ∑ t, ∑ y, (f x : ℂ) * f y * ZMod.stdAddChar (t * (x - y)) := Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ t, (f x : ℂ) * f y * ZMod.stdAddChar (t * (x - y)) :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ y, (f x : ℂ) * f y * ∑ t, ZMod.stdAddChar (t * (x - y)) := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum]
    _ = ∑ x, (f x : ℂ) * f x * p := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [hsum, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    _ = ((p * l2sq f : ℝ) : ℂ) := by
        unfold l2sq
        push_cast
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

/-- `μ` convolved with itself `2^j` times. -/
noncomputable def selfConv (μ : ZMod p → ℝ) : ℕ → ZMod p → ℝ
  | 0 => μ
  | j + 1 => conv (selfConv μ j) (selfConv μ j)

theorem fhat_selfConv (μ : ZMod p → ℝ) (j : ℕ) (t : ZMod p) :
    fhat (selfConv μ j) t = fhat μ t ^ (2 ^ j) := by
  induction j with
  | zero => simp [selfConv]
  | succ j ih => rw [selfConv, fhat_conv, ih, ← sq, ← pow_mul, pow_succ]

end Erdos10.E0
