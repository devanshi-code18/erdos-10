import E2.WG6

/-!
# Proposition 6.16(ii), part 7: the exceptional prefix mass

`0 ≤ H2 δ ≤ 1`; for odd `k`, `s ≤ r ≤ s + 1`, `0 < δ < β < 1/2`, `y = β/(1−β)`, the prefixes
`u < 2^r` with `n − u` odd whose frequency has at most `δ s` bit changes carry
`Σ y^{wt u} ≤ 9 (1+y)^{r−1} 2^{−(r−1) D2(δ‖β)}` (`bad_mass`). Kernel proofs.
-/

open Finset Real

namespace Erdos10.E2.WG

open Erdos10.E2.Weight

theorem H2_nonneg (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) : 0 ≤ H2 δ := by
  unfold H2
  apply div_nonneg _ log2_pos.le
  have a : δ * log δ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0.le (log_nonpos h0.le h1.le)
  have b : (1 - δ) * log (1 - δ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (log_nonpos (by linarith) (by linarith))
  linarith

theorem H2_le_one (δ : ℝ) (h0 : 0 < δ) (h1 : δ < 1) : H2 δ ≤ 1 := by
  unfold H2
  rw [div_le_one log2_pos]
  have h1δ : 0 < 1 - δ := by linarith
  have a : δ * log (1 / (2 * δ)) ≤ δ * (1 / (2 * δ) - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) h0.le
  have b : (1 - δ) * log (1 / (2 * (1 - δ))) ≤ (1 - δ) * (1 / (2 * (1 - δ)) - 1) :=
    mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by positivity)) h1δ.le
  rw [log_div one_ne_zero (by positivity), log_one, log_mul two_ne_zero h0.ne'] at a
  rw [log_div one_ne_zero (by positivity), log_one, log_mul two_ne_zero h1δ.ne'] at b
  have e : δ * (1 / (2 * δ) - 1) + (1 - δ) * (1 / (2 * (1 - δ)) - 1) = 0 := by field_simp; ring
  nlinarith

theorem wt_half_le (u : ℕ) : wt (u / 2) ≤ wt u := by rw [wt_eq u]; omega

/-- **The exceptional prefix mass.** -/
theorem bad_mass (n r s k : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) (hrs : r ≤ s + 1) (hk : ¬ 2 ∣ k)
    (δ β : ℝ) (hδ : 0 < δ) (hδβ : δ < β) (hβ : β < 1 / 2) :
    ∑ u ∈ (range (2 ^ r)).filter (fun u : ℕ => ¬ 2 ∣ ((n : ℤ) - (u : ℤ)) ∧
        (trans s (freq (r + s) s k ((n : ℤ) - (u : ℤ))) : ℝ) ≤ δ * s), (β / (1 - β)) ^ wt u ≤
      9 * ((1 + β / (1 - β)) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β))) := by
  set y := β / (1 - β) with hydef
  have hβ0 : 0 < β := lt_trans hδ hδβ
  have h1β : 0 < 1 - β := by linarith
  have hy0 : 0 < y := by positivity
  have hy1 : y < 1 := by rw [hydef, div_lt_one h1β]; linarith
  set m := r - 1 with hm
  set Ub := (range (2 ^ r)).filter (fun u : ℕ => ¬ 2 ∣ ((n : ℤ) - (u : ℤ)) ∧
        (trans s (freq (r + s) s k ((n : ℤ) - (u : ℤ))) : ℝ) ≤ δ * s) with hUb
  -- all of `Ub` has the parity of `n + 1`
  have hpar : ∀ u ∈ Ub, u % 2 = (n + 1) % 2 := by
    intro u hu
    simp only [hUb, mem_filter] at hu
    have := hu.2.1; omega
  have hhalf_inj : Set.InjOn (fun u => u / 2) (Ub : Set ℕ) := by
    intro a ha b hb hab
    have h1 := hpar a ha; have h2 := hpar b hb
    simp only at hab; omega
  have hhalf_lt : ∀ u ∈ Ub, u / 2 < 2 ^ m := by
    intro u hu
    simp only [hUb, mem_filter, mem_range] at hu
    have : 2 ^ r = 2 * 2 ^ m := by rw [hm, ← pow_succ']; congr 1; omega
    omega
  -- step 1: `y^{wt u} ≤ y^{wt (u/2)}`
  have step1 : ∑ u ∈ Ub, y ^ wt u ≤ ∑ u ∈ Ub, y ^ wt (u / 2) :=
    Finset.sum_le_sum (fun u _ => pow_le_pow_of_le_one hy0.le hy1.le (wt_half_le u))
  -- split
  set A := Ub.filter (fun u => (wt (u / 2) : ℝ) ≤ δ * m)
  set A' := Ub.filter (fun u => ¬ (wt (u / 2) : ℝ) ≤ δ * m)
  have hsplit : ∑ u ∈ Ub, y ^ wt (u / 2) = ∑ u ∈ A, y ^ wt (u / 2) + ∑ u ∈ A', y ^ wt (u / 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  -- part A: Chernoff
  have hA : ∑ u ∈ A, y ^ wt (u / 2) ≤ (1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β)) := by
    have hinj : Set.InjOn (fun u => u / 2) (A : Set ℕ) :=
      hhalf_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [← Finset.sum_image (f := fun v => y ^ wt v) hinj]
    refine le_trans ?_ (chernoff m δ β hδ hδβ (by linarith))
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro v hv
      simp only [mem_image, A, mem_filter] at hv
      obtain ⟨u, ⟨hu, hw⟩, rfl⟩ := hv
      simp only [mem_filter, mem_range]
      exact ⟨hhalf_lt u hu, hw⟩
    · intro v _ _; positivity
  -- the number of exceptional prefixes
  have hcard : (Ub.card : ℝ) ≤ 4 * (2 : ℝ) ^ (s * H2 δ) := by
    set F := (range (2 ^ s)).filter (fun ℓ => (trans s ℓ : ℝ) ≤ δ * s)
    have hmaps : ∀ u ∈ Ub, freq (r + s) s k ((n : ℤ) - u) ∈ F := by
      intro u hu
      simp only [hUb, mem_filter] at hu
      simp only [F, mem_filter, mem_range]
      exact ⟨freq_lt _ _ _ _, hu.2.2⟩
    have hfib : ∀ ℓ ∈ F, (Ub.filter (fun u : ℕ => freq (r + s) s k ((n : ℤ) - (u : ℤ)) = ℓ)).card ≤ 2 := by
      intro ℓ _
      calc (Ub.filter (fun u : ℕ => freq (r + s) s k ((n : ℤ) - (u : ℤ)) = ℓ)).card ≤ (range 2).card := by
            apply Finset.card_le_card_of_injOn (fun u => u / 2 ^ s)
            · intro u hu
              simp only [coe_filter, hUb, mem_filter, mem_range, Set.mem_setOf_eq] at hu
              simp only [coe_range, Set.mem_Iio]
              rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]
              exact lt_of_lt_of_le hu.1.1 (Nat.pow_le_pow_right (by norm_num) hrs)
            · intro a ha b hb hab
              simp only [coe_filter, hUb, mem_filter, mem_range, Set.mem_setOf_eq] at ha hb
              simp only at hab
              have hd := freq_inj r s k hk _ _ ha.1.2.1 hb.1.2.1 (ha.2.trans hb.2.symm)
              have hd' : (2 ^ s : ℤ) ∣ (b : ℤ) - a := by
                have : ((n : ℤ) - a) - ((n : ℤ) - b) = (b : ℤ) - a := by ring
                rwa [this] at hd
              have hmod : a % 2 ^ s = b % 2 ^ s := by
                have h3 : ((a % 2 ^ s : ℕ) : ℤ) = ((b % 2 ^ s : ℕ) : ℤ) := by
                  push_cast
                  exact Int.modEq_iff_dvd.mpr hd'
                exact_mod_cast h3
              have := Nat.div_add_mod a (2 ^ s); have := Nat.div_add_mod b (2 ^ s)
              rw [hab] at *; omega
        _ = 2 := Finset.card_range 2
    have h1 := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
    have hF := few_trans_card s δ hδ (by linarith)
    have : (Ub.card : ℝ) ≤ 2 * F.card := by exact_mod_cast h1
    linarith
  -- part A': atoms
  have hA' : ∑ u ∈ A', y ^ wt (u / 2) ≤ 8 * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β))) := by
    have hatom : ∀ u ∈ A', y ^ wt (u / 2) ≤ y ^ (δ * m) := by
      intro u hu
      simp only [A', mem_filter, not_le] at hu
      rw [← rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge hy0 hy1.le hu.2.le
    have hA'card : (A'.card : ℝ) ≤ Ub.card := by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    calc ∑ u ∈ A', y ^ wt (u / 2) ≤ ∑ _u ∈ A', y ^ (δ * m) := Finset.sum_le_sum hatom
      _ = A'.card * y ^ (δ * m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (4 * (2 : ℝ) ^ (s * H2 δ)) * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * (H2 δ + D2 δ β)))) := by
          rw [← atom_eq m δ β hδ hδβ (by linarith)]
          exact mul_le_mul_of_nonneg_right (hA'card.trans hcard) (by positivity)
      _ ≤ 8 * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β))) := by
          have hH0 := H2_nonneg δ hδ (by linarith)
          have hH1 := H2_le_one δ hδ (by linarith)
          have hsm : (s : ℝ) ≤ m + 1 := by rw [hm]; push_cast [show 1 ≤ r by omega]; linarith [show (s:ℝ) ≤ r by exact_mod_cast hsr]
          have e : (2 : ℝ) ^ (s * H2 δ) * (2 : ℝ) ^ (-(m * (H2 δ + D2 δ β))) =
              (2 : ℝ) ^ ((s - m) * H2 δ) * (2 : ℝ) ^ (-(m * D2 δ β)) := by
            rw [← rpow_add (by norm_num), ← rpow_add (by norm_num)]; congr 1; ring
          have h2 : (2 : ℝ) ^ ((s - m) * H2 δ) ≤ 2 := by
            calc (2 : ℝ) ^ ((s - m) * H2 δ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
              _ = 2 := rpow_one 2
          calc 4 * (2 : ℝ) ^ (s * H2 δ) * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * (H2 δ + D2 δ β))))
              = 4 * ((1 + y) ^ m * ((2 : ℝ) ^ (s * H2 δ) * (2 : ℝ) ^ (-(m * (H2 δ + D2 δ β))))) := by ring
            _ = 4 * ((2 : ℝ) ^ ((s - m) * H2 δ) * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β)))) := by
                rw [e]; ring
            _ ≤ 4 * (2 * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β)))) := by gcongr
            _ = 8 * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β))) := by ring
  calc ∑ u ∈ Ub, y ^ wt u ≤ ∑ u ∈ Ub, y ^ wt (u / 2) := step1
    _ = ∑ u ∈ A, y ^ wt (u / 2) + ∑ u ∈ A', y ^ wt (u / 2) := hsplit
    _ ≤ (1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β)) + 8 * ((1 + y) ^ m * (2 : ℝ) ^ (-(m * D2 δ β))) :=
        add_le_add hA hA'
    _ = 9 * ((1 + y) ^ (r - 1) * (2 : ℝ) ^ (-((r - 1 : ℕ) * D2 δ β))) := by rw [hm]; ring

end Erdos10.E2.WG
