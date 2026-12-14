import ErdosE0.SurvivalBT

/-!
# Survival bound (5) (= (9.3), `eq:cong-survival`): entropy of the distorted law

`ent_bound`: `D(ν‖U) ≤ log c₀ + 2 c₀ B₁ ∑_{p dense, d(p) not Q-smooth} θ(d(p))/p`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

theorem log_inv_one_sub_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) : Real.log (1 / (1 - t)) ≤ 2 * t := by
  have h1 : 0 < 1 - t := by linarith
  have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - t) by positivity)
  have h2 : 1 / (1 - t) - 1 ≤ 2 * t := by
    rw [div_sub_one h1.ne', div_le_iff₀ h1]; nlinarith
  linarith

/-- Maximum of the layer kernel. -/
theorem layerKernel_le_min {V : Type*} [DecidableEq V] (S' : ℕ → Finset V) (j : ℕ)
    (bad' : (Fin j → V) → V → Prop) [∀ h, DecidablePred (bad' h)] {δ' : ℝ} (hδ0 : 0 < δ')
    (hδ1 : δ' < 1) (h : Fin j → V) (v : V) :
    layerKernel S' j bad' δ' h v ≤ 1 / (1 - min (alpha S' j bad' h) δ') := by
  have ha0 := alpha_nonneg S' j bad' h
  unfold layerKernel
  by_cases h1 : alpha S' j bad' h ≤ δ'
  · rw [if_pos h1, min_eq_left h1]
    split_ifs
    · have : 0 < 1 - alpha S' j bad' h := by linarith
      positivity
    · exact le_rfl
  · rw [if_neg h1, min_eq_right (le_of_lt (not_le.1 h1))]
    push_neg at h1
    have hapos : 0 < alpha S' j bad' h := by linarith
    split_ifs
    · rw [div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    · exact le_rfl

/-- **Entropy bound** for the distorted law of Theorem 9.4. -/
theorem ent_bound (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    {B1 : ℝ} (hB1 : 0 ≤ B1)
    (hsingle : ∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ,
      (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H → ∀ c : ZMod p,
        (cnt H (fun _ : Fin K => (1 : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤ B1 / p) :
    ent (S P Q K) (κ P Pc Q K r) (nb P Q + 1) ≤
      Real.log (cdom P Pc Q K r 0) + 2 * cdom P Pc Q K r 0 * B1 *
        ∑ p ∈ Pc.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)), theta Q (ordTwo p) / p := by
  have hκ := isKernel (r := r) (Pc := Pc) hQ hG
  have hS : ∀ j, (S P Q K j).Nonempty := fun j => S_nonempty j
  set c0 := cdom P Pc Q K r 0
  have hc0 : 0 ≤ c0 := le_trans zero_le_one (cdom_ge_one hQ hG 0)
  rw [ent_eq_sum hκ hS, Finset.sum_range_succ']
  -- block 0
  have h0 : Enu (S P Q K) (κ P Pc Q K r) 0 (blockEnt (S P Q K) (κ P Pc Q K r) 0) ≤ Real.log c0 := by
    unfold Enu
    rw [Ω_zero, Finset.sum_singleton]
    simp only [nu, one_mul]
    exact blockEnt_le hκ hS 0 _ (by rw [Ω_zero]; exact Finset.mem_singleton_self _) c0
      (fun v _ => κ_le_cdom hQ 0 _ v)
  -- blocks j ≥ 1
  have hj : ∀ j ∈ Finset.range (nb P Q), Enu (S P Q K) (κ P Pc Q K r) (j + 1)
      (blockEnt (S P Q K) (κ P Pc Q K r) (j + 1)) ≤
      2 * c0 * B1 * ∑ p ∈ layer P Pc Q (j + 1), theta Q (ordTwo p) / p := by
    intro j _
    obtain ⟨hδ0, hδ1⟩ := δ_pos_lt (P := P) hQ (j + 1)
    have hstep1 : Enu (S P Q K) (κ P Pc Q K r) (j + 1) (blockEnt (S P Q K) (κ P Pc Q K r) (j + 1)) ≤
        Enu (S P Q K) (κ P Pc Q K r) (j + 1)
          (fun h => 2 * ∑ p ∈ layer P Pc Q (j + 1), fP P Q K r p (j + 1) h) := by
      apply Enu_mono hκ
      intro h hh
      have hmin0 : 0 ≤ min (alpha (S P Q K) (j + 1) (bad P Pc Q K r (j + 1)) h) (δ P Q (j + 1)) :=
        le_min (alpha_nonneg _ _ _ _) hδ0.le
      have hmin1 : min (alpha (S P Q K) (j + 1) (bad P Pc Q K r (j + 1)) h) (δ P Q (j + 1)) ≤ 1 / 2 :=
        (min_le_right _ _).trans hδ1
      have hb := blockEnt_le hκ hS (j + 1) h hh
        (1 / (1 - min (alpha (S P Q K) (j + 1) (bad P Pc Q K r (j + 1)) h) (δ P Q (j + 1))))
        (fun v _ => by
          unfold κ; rw [if_neg (Nat.succ_ne_zero j)]
          exact layerKernel_le_min _ _ _ hδ0 (by linarith) h v)
      refine hb.trans ((log_inv_one_sub_le hmin0 hmin1).trans ?_)
      have := alpha_le_sum (Pc := Pc) (r := r) (Q := Q) (j + 1) h
      have := min_le_left (alpha (S P Q K) (j + 1) (bad P Pc Q K r (j + 1)) h) (δ P Q (j + 1))
      linarith
    refine hstep1.trans ?_
    rw [Enu_smul, Enu_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpPc, hd, hns, htop⟩ := Finset.mem_filter.1 hp
    have hpP := hPc hpPc
    haveI : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hp2 := (hP p hpP).2
    have hdom := Enu_le_dom hκ hS (cdom P Pc Q K r) (fun i h _ v _ => κ_le_cdom hQ i h v)
      (meets P Q p) (j + 1) (fP P Q K r p (j + 1)) (fun h _ => fP_nonneg _ _ _)
      (fun h hh h' hh' hag => fP_depOn hP hp2 hpP (j + 1) subset_rfl hh hh' hag)
    have hprod := prod_cdom_meets (r := r) (Pc := Pc) (K := K) hP hQ hG hpP
      ((meets P Q p).filter (· < j + 1)) (Finset.filter_subset _ _)
    have hEU := EU_fP_le (Q := Q) (r := r) hP hsingle hp2 hpP hd
    rw [htop] at hEU
    have hEU0 : 0 ≤ EU (S P Q K) (j + 1) (fP P Q K r p (j + 1)) := EU_nonneg _ _ (fun h _ => fP_nonneg _ _ _)
    have hθ := theta_nonneg Q (ordTwo p)
    calc 2 * Enu (S P Q K) (κ P Pc Q K r) (j + 1) (fP P Q K r p (j + 1))
        ≤ 2 * ((∏ i ∈ (meets P Q p).filter (· < j + 1), cdom P Pc Q K r i) *
            EU (S P Q K) (j + 1) (fP P Q K r p (j + 1))) := by linarith
      _ ≤ 2 * ((c0 * theta Q (ordTwo p)) * (B1 / p)) := by
          have := mul_le_mul hprod hEU hEU0 (mul_nonneg hc0 hθ)
          linarith
      _ = 2 * c0 * B1 * (theta Q (ordTwo p) / p) := by ring
  -- sum the layers
  have hlayers : ∑ j ∈ Finset.range (nb P Q), ∑ p ∈ layer P Pc Q (j + 1), theta Q (ordTwo p) / p =
      ∑ p ∈ Pc.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)), theta Q (ordTwo p) / p := by
    symm
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => topBlock P Q p - 1)
      (t := Finset.range (nb P Q))]
    · refine Finset.sum_congr rfl fun j hj => ?_
      congr 1
      ext p
      simp only [Finset.mem_filter, layer]
      constructor
      · rintro ⟨⟨hpPc, hd, hns⟩, hk⟩
        have hpP := hPc hpPc
        have : topBlock P Q p ≠ 0 := fun h => hns ((topBlock_eq_zero_iff hP hpP).1 h)
        exact ⟨hpPc, hd, hns, by omega⟩
      · rintro ⟨hpPc, hd, hns, htop⟩
        exact ⟨⟨hpPc, hd, hns⟩, by omega⟩
    · intro p hp
      obtain ⟨hpPc, hd, hns⟩ := Finset.mem_filter.1 hp
      have hpP := hPc hpPc
      have h1 : topBlock P Q p ≠ 0 := fun h => hns ((topBlock_eq_zero_iff hP hpP).1 h)
      have h2 := topBlock_le_nb (Q := Q) hP hpP
      exact Finset.mem_range.2 (by omega)
  calc ∑ j ∈ Finset.range (nb P Q), Enu (S P Q K) (κ P Pc Q K r) (j + 1)
          (blockEnt (S P Q K) (κ P Pc Q K r) (j + 1)) +
        Enu (S P Q K) (κ P Pc Q K r) 0 (blockEnt (S P Q K) (κ P Pc Q K r) 0)
      ≤ ∑ j ∈ Finset.range (nb P Q), 2 * c0 * B1 * ∑ p ∈ layer P Pc Q (j + 1), theta Q (ordTwo p) / p +
          Real.log c0 := add_le_add (Finset.sum_le_sum hj) h0
    _ = Real.log c0 + 2 * c0 * B1 *
          ∑ p ∈ Pc.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)), theta Q (ordTwo p) / p := by
        rw [← Finset.mul_sum, hlayers]; ring

end Erdos10.E0.Avoid
