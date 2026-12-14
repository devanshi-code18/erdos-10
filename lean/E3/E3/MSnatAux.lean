import E3.MSnatPieces
import E3.Discharged
import E3.NCKMertens
import E3.NCKMain

/-!
# Theorem 10.31 assembly: auxiliary lemmas
-/

namespace E3

namespace MS

open Finset Real

/-! ### Uniformity of the head constants in `K` -/

lemma headProb_add_bounds (K m : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (c C V : ℝ)
    (h : ∀ t : ℕ → ℕ, c * V ≤ headProb K P t ∧ headProb K P t ≤ C * V) (t : ℕ → ℕ) :
    c * V ≤ headProb (K + m) P t ∧ headProb (K + m) P t ≤ C * V := by
  set L := lcmOrd P
  have hL : 0 < L := lcmOrd_pos P hP
  have hLR : (0 : ℝ) < L := by exact_mod_cast hL
  set ts : (Fin m → Fin L) → (ℕ → ℕ) := fun y p => (((t p : ZMod p) - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p)).val)
  have hsum : headProb (K + m) P t = (∑ y : Fin m → Fin L, headProb K P (ts y)) / (L : ℝ) ^ m := by
    unfold headProb
    rw [completeAvoid_add K m L P t (fun p hp => (hP p hp).1.ne_zero), Nat.cast_sum, Finset.sum_div,
      Finset.sum_div]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [pow_add, div_div]
  have hcard : (Finset.univ : Finset (Fin m → Fin L)).card = L ^ m := by simp
  rw [hsum]
  have hLm : (0 : ℝ) < (L : ℝ) ^ m := by positivity
  constructor
  · rw [le_div_iff₀ hLm]
    calc c * V * (L : ℝ) ^ m = ∑ _y : Fin m → Fin L, c * V := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring
      _ ≤ _ := sum_le_sum (fun y _ => (h (ts y)).1)
  · rw [div_le_iff₀ hLm]
    calc ∑ y : Fin m → Fin L, headProb K P (ts y) ≤ ∑ _y : Fin m → Fin L, C * V := sum_le_sum (fun y _ => (h (ts y)).2)
      _ = C * V * (L : ℝ) ^ m := by rw [Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; ring

/-- Head constants uniform in even `K ≥ K₁'`. -/
lemma headDimOne_uniform (h : HeadDimOne) :
    ∃ K₁ : ℕ, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ K : ℕ, K₁ ≤ K → ∀ z : ℝ, 2 ≤ z → ∀ (P : Finset ℕ) (t : ℕ → ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      c * Vprod P ≤ headProb K P t ∧ headProb K P t ≤ C * Vprod P := by
  obtain ⟨K₁, hK₁⟩ := h
  obtain ⟨c, C, hc, hC, hH⟩ := hK₁ (2 * K₁) (by omega) (even_two_mul K₁)
  refine ⟨2 * K₁, c, C, hc, hC, fun K hK z hz P t hP => ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  exact headProb_add_bounds (2 * K₁) m P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) c C (Vprod P)
    (fun t' => hH z hz P t' hP) t

/-! ### Linearity and positivity of the box law -/

lemma boxMean_wsum (K H : ℕ) (w : SieveWeight) (t : ℕ → ℕ) (g : (Fin K → ℕ) → ℝ) :
    boxMean K H (fun x => g x * w.eval t x) = ∑ S ∈ w.supp, w.coef S * boxMean K H (fun x => g x * xS S t x) := by
  unfold boxMean SieveWeight.eval
  have e : ∀ i : Fin K → ℕ, g i * ∑ S ∈ w.supp, w.coef S * xS S t i
      = ∑ S ∈ w.supp, w.coef S * (g i * xS S t i) := fun i => by
    rw [Finset.mul_sum]; exact sum_congr rfl (fun S _ => by ring)
  simp_rw [e]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl (fun S _ => ?_)
  rw [← Finset.mul_sum, mul_div_assoc]

lemma boxMean_wsum' (K H : ℕ) (w : SieveWeight) (t : ℕ → ℕ) (g h : (Fin K → ℕ) → ℝ) :
    boxMean K H (fun x => g x * w.eval t x * h x)
      = ∑ S ∈ w.supp, w.coef S * boxMean K H (fun x => g x * xS S t x * h x) := by
  unfold boxMean SieveWeight.eval
  have e : ∀ i : Fin K → ℕ, g i * (∑ S ∈ w.supp, w.coef S * xS S t i) * h i
      = ∑ S ∈ w.supp, w.coef S * (g i * xS S t i * h i) := fun i => by
    rw [Finset.mul_sum, Finset.sum_mul]; exact sum_congr rfl (fun S _ => by ring)
  simp_rw [e]
  rw [Finset.sum_comm, Finset.sum_div]
  refine sum_congr rfl (fun S _ => ?_)
  rw [← Finset.mul_sum, mul_div_assoc]

lemma boxMean_mono (K H : ℕ) (f g : (Fin K → ℕ) → ℝ) (h : ∀ x, f x ≤ g x) :
    boxMean K H f ≤ boxMean K H g := by
  unfold boxMean
  exact div_le_div_of_nonneg_right (sum_le_sum (fun x _ => h x)) (by positivity)

lemma boxMean_nonneg (K H : ℕ) (f : (Fin K → ℕ) → ℝ) (h : ∀ x, 0 ≤ f x) : 0 ≤ boxMean K H f := by
  unfold boxMean; exact div_nonneg (sum_nonneg (fun x _ => h x)) (by positivity)

lemma hitI_mem (K q : ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : 0 ≤ hitI q t x ∧ hitI q t x ≤ 1 := by
  unfold hitI; split_ifs <;> norm_num

lemma xS_mem (K : ℕ) (S : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : 0 ≤ xS S t x ∧ xS S t x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun q _ => (hitI_mem K q t x).1),
   Finset.prod_le_one₀ (fun q _ => (hitI_mem K q t x).1) (fun q _ => (hitI_mem K q t x).2)⟩

lemma avoidI_mem (K : ℕ) (P : Finset ℕ) (t : ℕ → ℕ) (x : Fin K → ℕ) : 0 ≤ avoidI P t x ∧ avoidI P t x ≤ 1 :=
  ⟨Finset.prod_nonneg (fun q _ => by have := hitI_mem K q t x; linarith),
   Finset.prod_le_one₀ (fun q _ => by have := hitI_mem K q t x; linarith)
     (fun q _ => by have := hitI_mem K q t x; linarith)⟩

lemma cellBox_triv (K H : ℕ) : cellBox K H (fun _ => 1) (fun _ => 0) = box K H := by
  unfold cellBox; ext x; simp [Nat.mod_one]

lemma card_box (K H : ℕ) : ((box K H).card : ℝ) = (H : ℝ) ^ K := by
  unfold box; rw [Fintype.card_piFinset]; simp

lemma cellBoxMean_triv (K H : ℕ) (f : (Fin K → ℕ) → ℝ) :
    cellBoxMean K H (fun _ => 1) (fun _ => 0) f = boxMean K H f := by
  unfold cellBoxMean boxMean; rw [cellBox_triv, card_box]

/-! ### Counting supports -/

lemma card_supp_le (F : Finset (Finset ℕ)) (X : ℝ) (hX : 0 ≤ X)
    (hF : ∀ S ∈ F, (∀ q ∈ S, q.Prime) ∧ (∏ q ∈ S, (q : ℝ)) ≤ X) : (F.card : ℝ) ≤ X := by
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ q ∈ S, q) F := by
    intro S hS T hT h
    simp only at h
    rw [← Nat.primeFactors_prod (hF S hS).1, ← Nat.primeFactors_prod (hF T hT).1, h]
  have hsub : F.image (fun S : Finset ℕ => ∏ q ∈ S, q) ⊆ Finset.Icc 1 ⌊X⌋₊ := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := Finset.mem_image.1 hn
    rw [Finset.mem_Icc]
    refine ⟨Finset.one_le_prod' (fun q hq => (hF S hS).1 q hq |>.one_lt.le), Nat.le_floor ?_⟩
    push_cast; exact (hF S hS).2
  have h1 := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc] at h1
  calc (F.card : ℝ) ≤ ((⌊X⌋₊ + 1 - 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (⌊X⌋₊ : ℝ) := by norm_num
    _ ≤ X := Nat.floor_le hX

end MS

end E3
