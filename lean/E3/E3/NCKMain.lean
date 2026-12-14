import E3.NCKPoint

/-!
# NC_K: the deterministic main inequality (Bonferroni against the MS♮ weights)
-/

namespace E3

open Finset Real

variable {K : ℕ}

lemma boxMean_eq (H : ℕ) (hH : 0 < H) (f : (Fin K → ℕ) → ℝ) :
    ∑ a ∈ box K H, f a = (H : ℝ) ^ K * boxMean K H f := by
  unfold boxMean
  have : (0 : ℝ) < (H : ℝ) ^ K := by positivity
  field_simp

lemma boxMean_sub (H : ℕ) (f g : (Fin K → ℕ) → ℝ) :
    boxMean K H (fun a => f a - g a) = boxMean K H f - boxMean K H g := by
  unfold boxMean; rw [Finset.sum_sub_distrib, sub_div]

lemma sum_hitI (H q : ℕ) (r : ℕ → ℕ) :
    ∑ a ∈ box K H, hitI q r a = (((box K H).filter (hit q r)).card : ℝ) := by
  unfold hitI; rw [Finset.sum_boole]

lemma prod_inv_eq (J : Finset ℕ) : ∏ p ∈ J, (1 / (p : ℝ)) = 1 / ∏ p ∈ J, (p : ℝ) := by
  rw [Finset.prod_div_distrib, Finset.prod_const_one]

/-- The per-depth weight: `w^-` at even depths, `w^+` at odd depths. -/
def wSel (J : Finset ℕ) (wm wp : SieveWeight) : SieveWeight := if Even J.card then wm else wp

lemma wAt_eval (J : Finset ℕ) (wm wp : SieveWeight) (t : ℕ → ℕ) (a : Fin K → ℕ) :
    wAt J.card (wm.eval t a) (wp.eval t a) = (wSel J wm wp).eval t a := by
  unfold wAt wSel; split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
/-- **NC_K, deterministic form.** Survivors in `[0,H)^K` are at least
`H^K Π (c f_r - κ A_odd - ε S) - ∑_{p∈Rem} #hits(p)`, where `f_r` is the Bonferroni truncation of
`∏_{p∈T}(1-1/p)` at odd depth `r`, `A_odd` its odd part and `S` its absolute sum. -/
theorem nck_main (H : ℕ) (hH : 0 < H) (P P₀ Qd T Rem : Finset ℕ) (r : ℕ → ℕ)
    (hcov : P ⊆ P₀ ∪ Qd ∪ T ∪ Rem) (wm wp : SieveWeight) (dep : ℕ) (hdep : Odd dep)
    (c κ ε Pi0 : ℝ) (hc : 0 ≤ c) (hκ : 0 ≤ κ) (hε : 0 ≤ ε) (hPi0 : 0 ≤ Pi0)
    (hsand : ∀ x : Fin K → ℕ, wm.eval r x ≤ avoidI Qd r x ∧ avoidI Qd r x ≤ wp.eval r x)
    (hlow : c * Pi0 ≤ boxMean K H (fun x => avoidI P₀ r x * wm.eval r x))
    (hgap : boxMean K H (fun x => avoidI P₀ r x * (wp.eval r x - wm.eval r x)) ≤ κ * Pi0)
    (hmix : ∀ J ⊆ T, J.card ≤ dep → ∀ w ∈ [wm, wp],
      |boxMean K H (fun x => avoidI P₀ r x * w.eval r x * xS J r x)
        - boxMean K H (fun x => avoidI P₀ r x * w.eval r x) / (∏ p ∈ J, (p : ℝ))|
        ≤ ε * Pi0 / (∏ p ∈ J, (p : ℝ)))
    (hTpos : ∀ p ∈ T, 1 ≤ p)
    (hbonf : 0 ≤ bonf dep T (fun p => 1 / (p : ℝ))) :
    (H : ℝ) ^ K * (c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ))
        - κ * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0)
        - ε * Pi0 * (∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0))
      - ∑ p ∈ Rem, (((box K H).filter (hit p r)).card : ℝ)
      ≤ boxSurvivors K H P r := by
  -- per-J quantities
  have hNpos : ∀ J ⊆ T, 0 < ∏ p ∈ J, (p : ℝ) := fun J hJ =>
    Finset.prod_pos (fun p hp => by have := hTpos p (hJ hp); exact_mod_cast (show 0 < p by omega))
  set Wm := boxMean K H (fun x => avoidI P₀ r x * wm.eval r x) with hWm
  set Wp := boxMean K H (fun x => avoidI P₀ r x * wp.eval r x) with hWp
  set M : Finset ℕ → ℝ := fun J => boxMean K H (fun x => avoidI P₀ r x * (wSel J wm wp).eval r x * xS J r x) with hM
  -- step 1: pointwise lower bound for the avoidance indicator
  have hpt : ∀ a : Fin K → ℕ,
      avoidI P₀ r a * (∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * (wSel J wm wp).eval r a * xS J r a else 0)
        - ∑ p ∈ Rem, hitI p r a ≤ avoidI P r a := by
    intro a
    have hY0 := avoidI_nonneg Qd r a
    have hpb := pointwise_bonf T dep hdep (avoidI Qd r a) (wm.eval r a) (wp.eval r a) hY0
      (hsand a).1 (hsand a).2 (fun p => hitI p r a) (fun p _ => ⟨hitI_nonneg p r a, hitI_le_one p r a⟩)
    have hsum_eq : (∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * (wSel J wm wp).eval r a * xS J r a else 0)
        = ∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * wAt J.card (wm.eval r a) (wp.eval r a) * ∏ p ∈ J, hitI p r a else 0 := by
      refine sum_congr rfl (fun J _ => ?_)
      rw [wAt_eval]; rfl
    rw [hsum_eq]
    have hZ : ∏ p ∈ T, (1 - hitI p r a) = avoidI T r a := rfl
    rw [hZ] at hpb
    have hF0 : 0 ≤ avoidI P₀ r a := avoidI_nonneg P₀ r a
    have h1 : avoidI P₀ r a * (∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * wAt J.card (wm.eval r a) (wp.eval r a) * ∏ p ∈ J, hitI p r a else 0)
        ≤ avoidI P₀ r a * (avoidI Qd r a * avoidI T r a) := mul_le_mul_of_nonneg_left hpb hF0
    -- F Y Z (1 - Σ) ≤ avoid P
    have h2 : avoidI P₀ r a * avoidI Qd r a * avoidI T r a * avoidI Rem r a ≤ avoidI P r a := by
      calc avoidI P₀ r a * avoidI Qd r a * avoidI T r a * avoidI Rem r a
          ≤ avoidI (P₀ ∪ Qd) r a * avoidI T r a * avoidI Rem r a := by
            have := avoidI_mul_le P₀ Qd r a
            have h0 := avoidI_nonneg T r a
            have h0' := avoidI_nonneg Rem r a
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h0) h0'
        _ ≤ avoidI (P₀ ∪ Qd ∪ T) r a * avoidI Rem r a :=
            mul_le_mul_of_nonneg_right (avoidI_mul_le _ T r a) (avoidI_nonneg Rem r a)
        _ ≤ avoidI (P₀ ∪ Qd ∪ T ∪ Rem) r a := avoidI_mul_le _ Rem r a
        _ ≤ avoidI P r a := avoidI_anti hcov r a
    have h3 := avoidI_ge Rem r a
    have hFYZ0 : 0 ≤ avoidI P₀ r a * avoidI Qd r a * avoidI T r a :=
      mul_nonneg (mul_nonneg hF0 hY0) (avoidI_nonneg T r a)
    have hFYZ1 : avoidI P₀ r a * avoidI Qd r a * avoidI T r a ≤ 1 := by
      have := avoidI_le_one P₀ r a
      have := avoidI_le_one Qd r a
      have := avoidI_le_one T r a
      have := avoidI_nonneg T r a
      calc avoidI P₀ r a * avoidI Qd r a * avoidI T r a ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    have hS0 : 0 ≤ ∑ p ∈ Rem, hitI p r a := Finset.sum_nonneg (fun p _ => hitI_nonneg p r a)
    have h4 : avoidI P₀ r a * avoidI Qd r a * avoidI T r a - ∑ p ∈ Rem, hitI p r a
        ≤ avoidI P₀ r a * avoidI Qd r a * avoidI T r a * avoidI Rem r a := by nlinarith
    nlinarith
  -- step 2: sum over the box
  have hsum : ∑ a ∈ box K H, (avoidI P₀ r a * (∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * (wSel J wm wp).eval r a * xS J r a else 0)
        - ∑ p ∈ Rem, hitI p r a)
      = (H : ℝ) ^ K * (∑ J ∈ T.powerset, if J.card ≤ dep then (-1) ^ J.card * M J else 0)
        - ∑ p ∈ Rem, (((box K H).filter (hit p r)).card : ℝ) := by
    rw [Finset.sum_sub_distrib, Finset.sum_comm (s := box K H) (t := Rem)]
    congr 1
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine sum_congr rfl (fun J _ => ?_)
      split_ifs
      · rw [hM]
        simp only
        rw [mul_left_comm, ← boxMean_eq H hH, Finset.mul_sum]
        refine sum_congr rfl (fun a _ => ?_)
        ring
      · simp
    · refine sum_congr rfl (fun p _ => sum_hitI H p r)
  -- step 3: the mixed means
  have hJ : ∀ J ∈ T.powerset, J.card ≤ dep →
      (-1) ^ J.card * boxMean K H (fun x => avoidI P₀ r x * (wSel J wm wp).eval r x) / (∏ p ∈ J, (p : ℝ)) - ε * Pi0 / (∏ p ∈ J, (p : ℝ))
        ≤ (-1) ^ J.card * M J := by
    intro J hJT hJd
    have hJT' := Finset.mem_powerset.1 hJT
    have hmem : wSel J wm wp ∈ [wm, wp] := by unfold wSel; split_ifs <;> simp
    have h := hmix J hJT' hJd _ hmem
    have hNp := hNpos J hJT'
    rw [abs_le] at h
    rcases neg_one_pow_eq_or ℝ J.card with h1 | h1
    · rw [h1]; simp only [one_mul]; rw [hM]; simp only; linarith [h.1]
    · rw [h1]; simp only [neg_one_mul, neg_div]; rw [hM]; simp only; linarith [h.2]
  -- step 4: the weights' means
  have hWsel : ∀ J, boxMean K H (fun x => avoidI P₀ r x * (wSel J wm wp).eval r x) = if Even J.card then Wm else Wp := by
    intro J; unfold wSel; split_ifs <;> rfl
  have hgap' : Wp - Wm ≤ κ * Pi0 := by
    rw [hWp, hWm, ← boxMean_sub]
    convert hgap using 2; ext x; ring
  set Ao := ∑ J ∈ T.powerset, if J.card ≤ dep ∧ ¬ Even J.card then 1 / ∏ p ∈ J, (p : ℝ) else 0 with hAo
  set Sall := ∑ J ∈ T.powerset, if J.card ≤ dep then 1 / ∏ p ∈ J, (p : ℝ) else 0 with hSall
  have hAo0 : 0 ≤ Ao := Finset.sum_nonneg (fun J hJ => by
    split_ifs
    · exact div_nonneg zero_le_one (hNpos J (Finset.mem_powerset.1 hJ)).le
    · exact le_rfl)
  have hexp : (∑ J ∈ T.powerset, if J.card ≤ dep then
        (-1) ^ J.card * boxMean K H (fun x => avoidI P₀ r x * (wSel J wm wp).eval r x) / (∏ p ∈ J, (p : ℝ)) - ε * Pi0 / (∏ p ∈ J, (p : ℝ)) else 0)
      = Wm * bonf dep T (fun p => 1 / (p : ℝ)) - (Wp - Wm) * Ao - ε * Pi0 * Sall := by
    unfold bonf
    rw [hAo, hSall, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine sum_congr rfl (fun J _ => ?_)
    rw [hWsel, prod_inv_eq]
    by_cases hd : J.card ≤ dep
    · by_cases he : Even J.card
      · simp only [hd, he, if_true, not_true_eq_false, and_false, if_false, he.neg_one_pow]
        ring
      · simp only [hd, he, if_true, if_false, not_false_eq_true, and_self,
          (Nat.not_even_iff_odd.1 he).neg_one_pow]
        ring
    · simp [hd]
  have hmain : Wm * bonf dep T (fun p => 1 / (p : ℝ)) - (Wp - Wm) * Ao - ε * Pi0 * Sall
      ≤ ∑ J ∈ T.powerset, if J.card ≤ dep then (-1) ^ J.card * M J else 0 := by
    rw [← hexp]
    refine sum_le_sum (fun J hJT => ?_)
    split_ifs with hd
    · exact hJ J hJT hd
    · exact le_rfl
  have hlow' : c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ)) ≤ Wm * bonf dep T (fun p => 1 / (p : ℝ)) :=
    mul_le_mul_of_nonneg_right hlow hbonf
  have hgap'' : (Wp - Wm) * Ao ≤ κ * Pi0 * Ao := mul_le_mul_of_nonneg_right hgap' hAo0
  have hfin : c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ)) - κ * Pi0 * Ao - ε * Pi0 * Sall
      ≤ ∑ J ∈ T.powerset, if J.card ≤ dep then (-1) ^ J.card * M J else 0 := by linarith
  have hHK : (0 : ℝ) ≤ (H : ℝ) ^ K := by positivity
  rw [boxSurvivors_eq_sum]
  calc (H : ℝ) ^ K * (c * Pi0 * bonf dep T (fun p => 1 / (p : ℝ)) - κ * Pi0 * Ao - ε * Pi0 * Sall)
        - ∑ p ∈ Rem, (((box K H).filter (hit p r)).card : ℝ)
      ≤ (H : ℝ) ^ K * (∑ J ∈ T.powerset, if J.card ≤ dep then (-1) ^ J.card * M J else 0)
        - ∑ p ∈ Rem, (((box K H).filter (hit p r)).card : ℝ) := by
        have := mul_le_mul_of_nonneg_left hfin hHK; linarith
    _ = ∑ a ∈ box K H, (avoidI P₀ r a * (∑ J ∈ T.powerset, if J.card ≤ dep then
          (-1) ^ J.card * (wSel J wm wp).eval r a * xS J r a else 0)
        - ∑ p ∈ Rem, hitI p r a) := hsum.symm
    _ ≤ ∑ a ∈ box K H, avoidI P r a := sum_le_sum (fun a _ => hpt a)

end E3
