import ErdosE0.Flatten1

/-!
# Lemma 9.1, sparse case: Step 3 (many good dilates)

`U` is invariant under multiplication by `H`, `B ⊆ U` is nonempty with `n = |B|`. Then at least
`d n / (2|U|)` nonzero scalars `s` (elements of `H`) have `|B − sB| ≤ 2 |B − B|² |U| / n²`.
-/

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem card_dilate_units (B : Finset (ZMod p)) (h : (ZMod p)ˣ) : ((h : ZMod p) • B).card = B.card :=
  card_smul_of_ne_zero B (Units.ne_zero h)

/-- `|hB ∩ h'B| = |B ∩ (h⁻¹h')B|`. -/
theorem card_inter_dilate (B : Finset (ZMod p)) (h h' : (ZMod p)ˣ) :
    ((h : ZMod p) • B ∩ (h' : ZMod p) • B).card = (B ∩ ((h⁻¹ * h' : (ZMod p)ˣ) : ZMod p) • B).card := by
  have e : (h : ZMod p) • B ∩ (h' : ZMod p) • B = (h : ZMod p) • (B ∩ ((h⁻¹ * h' : (ZMod p)ˣ) : ZMod p) • B) := by
    have hinj : Function.Injective (fun x : ZMod p => (h : ZMod p) * x) :=
      mul_right_injective₀ (Units.ne_zero h)
    have hdist : ∀ C D : Finset (ZMod p), (h : ZMod p) • (C ∩ D) = (h : ZMod p) • C ∩ (h : ZMod p) • D := by
      intro C D
      simp only [Finset.smul_finset_def, smul_eq_mul]
      exact Finset.image_inter _ _ hinj
    rw [hdist]
    congr 1
    rw [smul_smul, Units.val_mul, ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  rw [e, card_smul_of_ne_zero _ (Units.ne_zero h)]

theorem mem_subFinset {H : Subgroup (ZMod p)ˣ} {h : (ZMod p)ˣ} : h ∈ subFinset H ↔ h ∈ H := by
  classical
  simp [subFinset]

theorem sum_boole_dilate (U S : Finset (ZMod p)) :
    ∑ x ∈ U, (if x ∈ S then (1 : ℝ) else 0) = ((U ∩ S).card : ℝ) := by
  rw [Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Double counting: `∑_{x∈U} r(x) = d n` and `∑_{x∈U} r(x)² = d ∑_{g∈H} |B ∩ gB|`, then
Cauchy–Schwarz: `∑_{g∈H} |B ∩ gB| ≥ d n² / |U|`. -/
theorem sum_inter_ge (H : Subgroup (ZMod p)ˣ) (U B : Finset (ZMod p))
    (hdil : ∀ h ∈ H, (h : ZMod p) • B ⊆ U) (hUpos : 0 < U.card) :
    (Nat.card H : ℝ) * (B.card : ℝ) ^ 2 / U.card ≤
      ∑ g ∈ subFinset H, ((B ∩ (g : ZMod p) • B).card : ℝ) := by
  classical
  set Hs := subFinset H
  have hd' : (Nat.card H : ℝ) = Hs.card := by rw [card_subFinset]
  set r : ZMod p → ℝ := fun x => ∑ h ∈ Hs, (if x ∈ (h : ZMod p) • B then (1 : ℝ) else 0)
  have hsum1 : ∑ x ∈ U, r x = Hs.card * B.card := by
    simp only [r]
    rw [Finset.sum_comm]
    have : ∀ h ∈ Hs, ∑ x ∈ U, (if x ∈ (h : ZMod p) • B then (1 : ℝ) else 0) = B.card := by
      intro h hh
      rw [sum_boole_dilate, Finset.inter_eq_right.2 (hdil h (mem_subFinset.1 hh)),
        card_dilate_units]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hsum2 : ∑ x ∈ U, r x ^ 2 = Hs.card * ∑ g ∈ Hs, ((B ∩ (g : ZMod p) • B).card : ℝ) := by
    have e1 : ∀ x, r x ^ 2 = ∑ h ∈ Hs, ∑ h' ∈ Hs,
        (if x ∈ (h : ZMod p) • B ∩ (h' : ZMod p) • B then (1 : ℝ) else 0) := by
      intro x
      simp only [r, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun h' _ => ?_
      by_cases h1 : x ∈ (h : ZMod p) • B <;> by_cases h2 : x ∈ (h' : ZMod p) • B <;>
        simp [h1, h2, Finset.mem_inter]
    simp only [e1]
    rw [Finset.sum_comm]
    have e2 : ∀ h ∈ Hs, ∑ x ∈ U, ∑ h' ∈ Hs,
        (if x ∈ (h : ZMod p) • B ∩ (h' : ZMod p) • B then (1 : ℝ) else 0) =
          ∑ g ∈ Hs, ((B ∩ (g : ZMod p) • B).card : ℝ) := by
      intro h hh
      rw [Finset.sum_comm]
      have e3 : ∀ h' ∈ Hs, ∑ x ∈ U, (if x ∈ (h : ZMod p) • B ∩ (h' : ZMod p) • B then (1 : ℝ) else 0) =
          ((B ∩ ((h⁻¹ * h' : (ZMod p)ˣ) : ZMod p) • B).card : ℝ) := by
        intro h' _
        rw [sum_boole_dilate, ← card_inter_dilate]
        congr 2
        exact Finset.inter_eq_right.2
          (fun x hx => hdil h (mem_subFinset.1 hh) (Finset.mem_inter.1 hx).1)
      rw [Finset.sum_congr rfl e3]
      apply Finset.sum_nbij' (fun h' => h⁻¹ * h') (fun g => h * g)
      · intro h' hh'
        exact mem_subFinset.2 (H.mul_mem (H.inv_mem (mem_subFinset.1 hh))
          (mem_subFinset.1 hh'))
      · intro g hg
        exact mem_subFinset.2 (H.mul_mem (mem_subFinset.1 hh) (mem_subFinset.1 hg))
      · intro h' _; simp
      · intro g _; simp
      · intro h' _; rfl
    rw [Finset.sum_congr rfl e2, Finset.sum_const, nsmul_eq_mul]
  have hcs := sq_sum_le_card_mul_sum_sq (s := U) (f := r)
  rw [hsum1, hsum2] at hcs
  have hdpos : (0 : ℝ) < Hs.card := by rw [← hd']; exact_mod_cast Nat.card_pos
  have hupos : (0 : ℝ) < U.card := by exact_mod_cast hUpos
  rw [hd', div_le_iff₀ hupos]
  have : (Hs.card : ℝ) * ((Hs.card : ℝ) * (B.card : ℝ) ^ 2) ≤
      (Hs.card : ℝ) * ((∑ g ∈ Hs, ((B ∩ (g : ZMod p) • B).card : ℝ)) * U.card) := by
    nlinarith
  exact le_of_mul_le_mul_left this hdpos

/-- Ruzsa triangle step: `|B − gB| · |B ∩ gB| ≤ |B − B|²`. -/
theorem ruzsa_dilate (B : Finset (ZMod p)) (g : (ZMod p)ˣ) :
    ((B - (g : ZMod p) • B).card : ℝ) * (B ∩ (g : ZMod p) • B).card ≤ ((B - B).card : ℝ) ^ 2 := by
  set X := B ∩ (g : ZMod p) • B
  have htri := Finset.ruzsa_triangle_inequality_sub_sub_sub B X ((g : ZMod p) • B)
  have h1 : (B - X).card ≤ (B - B).card :=
    Finset.card_le_card (Finset.sub_subset_sub_left Finset.inter_subset_left)
  have h2 : ((g : ZMod p) • B - X).card ≤ (B - B).card := by
    calc ((g : ZMod p) • B - X).card ≤ ((g : ZMod p) • B - (g : ZMod p) • B).card :=
          Finset.card_le_card (Finset.sub_subset_sub_left Finset.inter_subset_right)
      _ = (B - B).card := by rw [← smul_sub_finset, card_dilate_units]
  have := htri.trans (Nat.mul_le_mul h1 h2)
  rw [sq]; exact_mod_cast this

/-- **Step 3**. -/
theorem step3 (H : Subgroup (ZMod p)ˣ) (U B : Finset (ZMod p))
    (hU : ∀ h ∈ H, ∀ x ∈ U, (h : ZMod p) * x ∈ U) (hBU : B ⊆ U) (hB : B.Nonempty) :
    ∃ S : Finset (ZMod p), (Nat.card H : ℝ) * B.card / (2 * U.card) ≤ S.card ∧
      ∀ s ∈ S, s ≠ 0 ∧
        ((B - s • B).card : ℝ) ≤ 2 * ((B - B).card : ℝ) ^ 2 * U.card / (B.card : ℝ) ^ 2 := by
  classical
  have hUne : U.Nonempty := hB.mono hBU
  have hdil : ∀ h ∈ H, (h : ZMod p) • B ⊆ U := by
    intro h hh x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hx
    exact hU h hh y (hBU hy)
  have hT := sum_inter_ge H U B hdil hUne.card_pos
  have hnpos : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have hupos : (0 : ℝ) < U.card := by exact_mod_cast hUne.card_pos
  have hdpos : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  set c : ℝ := (B.card : ℝ) ^ 2 / (2 * U.card) with hc
  set G' := (subFinset H).filter (fun g : (ZMod p)ˣ => c ≤ ((B ∩ (g : ZMod p) • B).card : ℝ))
  have hsplit := Finset.sum_filter_add_sum_filter_not (subFinset H)
    (fun g : (ZMod p)ˣ => c ≤ ((B ∩ (g : ZMod p) • B).card : ℝ)) (fun g : (ZMod p)ˣ => ((B ∩ (g : ZMod p) • B).card : ℝ))
  have hA : ∑ g ∈ G', ((B ∩ (g : ZMod p) • B).card : ℝ) ≤ G'.card * B.card := by
    calc ∑ g ∈ G', ((B ∩ (g : ZMod p) • B).card : ℝ) ≤ ∑ g ∈ G', (B.card : ℝ) :=
          Finset.sum_le_sum fun g _ => by exact_mod_cast Finset.card_le_card Finset.inter_subset_left
      _ = G'.card * B.card := by rw [Finset.sum_const, nsmul_eq_mul]
  have hB' : ∑ g ∈ (subFinset H).filter (fun g : (ZMod p)ˣ => ¬ c ≤ ((B ∩ (g : ZMod p) • B).card : ℝ)),
      ((B ∩ (g : ZMod p) • B).card : ℝ) ≤ Nat.card H * c := by
    calc _ ≤ ∑ g ∈ (subFinset H).filter (fun g : (ZMod p)ˣ => ¬ c ≤ ((B ∩ (g : ZMod p) • B).card : ℝ)), c :=
          Finset.sum_le_sum fun g hg => (not_le.1 (Finset.mem_filter.1 hg).2).le
      _ ≤ ∑ g ∈ subFinset H, c := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = Nat.card H * c := by rw [Finset.sum_const, nsmul_eq_mul, card_subFinset]
  have hG'n : (Nat.card H : ℝ) * c ≤ G'.card * B.card := by
    have h2 : (Nat.card H : ℝ) * (B.card : ℝ) ^ 2 / U.card = 2 * (Nat.card H * c) := by
      rw [hc]; field_simp
    linarith
  refine ⟨G'.image (fun g : (ZMod p)ˣ => (g : ZMod p)), ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun a b h => Units.ext h)]
    rw [div_le_iff₀ (by positivity)]
    have : (Nat.card H : ℝ) * c * (2 * U.card) = Nat.card H * B.card * B.card := by
      rw [hc]; field_simp
    nlinarith
  · intro s hs
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hs
    refine ⟨Units.ne_zero g, ?_⟩
    have hgX : c ≤ ((B ∩ (g : ZMod p) • B).card : ℝ) := (Finset.mem_filter.1 hg).2
    have h3 := ruzsa_dilate B g
    have h4 : ((B - (g : ZMod p) • B).card : ℝ) * c ≤ ((B - B).card : ℝ) ^ 2 :=
      le_trans (mul_le_mul_of_nonneg_left hgX (by positivity)) h3
    rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)] at h4
    rw [le_div_iff₀ (by positivity)]
    linarith

end Erdos10.E0
