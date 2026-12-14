import E2.PPowerOdd

/-!
# Theorem 9.7: the two-draw bound in the Jacobi regime `p < t^{4/3}`

`H = ⟨2⟩ ⊆ 𝔽_p^*` of order `t`, index `m = (p−1)/t`. The characters trivial on `H` (Mathlib's dual
subgroup `X`, `#X = m`) give `1_H = m⁻¹ Σ_{χ ∈ X} χ`, so for `c ≠ 0`
`m² N₂(c) = Σ_{χ, ψ ∈ X} χψ(c) J(χ, ψ)`. With `J(1,1) = p − 2` and `|J(χ, ψ)| ≤ √p` otherwise
(`J(1, ψ) = −1`, `J(χ, χ⁻¹) = −χ(−1)`, and `J(χ, ψ) J(χ⁻¹, ψ⁻¹) = p` with `J(χ⁻¹, ψ⁻¹) = conj J(χ, ψ)`):
`N₂(c) ≤ (p−2)/m² + √p ≤ t²/p + √p` (`jacobi_bound`), hence `N₂(c) ≤ t²/p + 4t^{2/3}` when
`p < t^{4/3}` (`twoDraw_jacobi`). Kernel proofs.
-/

open Finset Complex

namespace Erdos10.E2.PPower

open Erdos10.E2.Cong

variable {p : ℕ} [hp : Fact p.Prime]

theorem char_norm_le (χ : MulChar (ZMod p) ℂ) (a : ZMod p) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    have h := Complex.norm_eq_one_of_mem_rootsOfUnity (χ.apply_mem_rootsOfUnity u)
    rw [MulChar.coe_equivToUnitHom] at h
    rw [h]
  · rw [χ.map_nonunit ha]; simp

theorem jacobi_conj (χ ψ : MulChar (ZMod p) ℂ) :
    jacobiSum χ⁻¹ ψ⁻¹ = (starRingEnd ℂ) (jacobiSum χ ψ) := by
  unfold jacobiSum
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, ← MulChar.star_apply', ← MulChar.star_apply']
  rfl

theorem one_le_sqrt_p : (1 : ℝ) ≤ Real.sqrt p := by
  rw [Real.one_le_sqrt]; exact_mod_cast hp.out.one_lt.le

theorem jacobi_norm_le (χ ψ : MulChar (ZMod p) ℂ) (h : ¬ (χ = 1 ∧ ψ = 1)) :
    ‖jacobiSum χ ψ‖ ≤ Real.sqrt p := by
  have h1 := one_le_sqrt_p (p := p)
  by_cases hχ : χ = 1
  · have hψ : ψ ≠ 1 := fun h' => h ⟨hχ, h'⟩
    rw [hχ, jacobiSum_one_nontrivial hψ]; simpa using h1
  by_cases hψ : ψ = 1
  · rw [hψ, jacobiSum_comm, jacobiSum_one_nontrivial hχ]; simpa using h1
  by_cases hχψ : χ * ψ = 1
  · have : ψ = χ⁻¹ := (eq_inv_of_mul_eq_one_right hχψ)
    rw [this, jacobiSum_nontrivial_inv hχ, norm_neg]
    exact (char_norm_le χ _).trans h1
  · have hJ := jacobiSum_mul_jacobiSum_inv (F := ZMod p) (F' := ℂ)
      (by rw [ringChar.eq ℂ 0, ZMod.ringChar_zmod_n]; exact (hp.out.pos).ne) hχ hψ hχψ
    rw [jacobi_conj, Complex.mul_conj, ZMod.card] at hJ
    have : ‖jacobiSum χ ψ‖ ^ 2 = p := by
      have := congrArg Complex.re hJ
      simp only [Complex.ofReal_re, Complex.natCast_re] at this
      rw [Complex.normSq_eq_norm_sq] at this
      exact this
    rw [← Real.sqrt_sq (norm_nonneg (jacobiSum χ ψ)), this]

/-! ## Characters trivial on `⟨2⟩` -/

noncomputable instance : Fintype (MulChar (ZMod p) ℂ) := Fintype.ofFinite _

/-- The unit `2`. -/
noncomputable def u2 (hp2 : p ≠ 2) : (ZMod p)ˣ := Units.mk0 2 (two_ne_zero_of_odd p hp2)

/-- `H = ⟨2⟩`. -/
noncomputable def Hs (hp2 : p ≠ 2) : Subgroup (ZMod p)ˣ := Subgroup.zpowers (u2 hp2)

/-- The characters trivial on `H`. -/
noncomputable def Xs (hp2 : p ≠ 2) : Subgroup (MulChar (ZMod p) ℂ) :=
  (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ (Hs hp2)).ofDual

open Classical in
/-- `X` as a `Finset`. -/
noncomputable def Xf (hp2 : p ≠ 2) : Finset (MulChar (ZMod p) ℂ) := univ.filter (· ∈ Xs hp2)

theorem mem_Xf (hp2 : p ≠ 2) (χ : MulChar (ZMod p) ℂ) : χ ∈ Xf hp2 ↔ ∀ u ∈ Hs hp2, χ u = 1 := by
  classical
  unfold Xf
  rw [Finset.mem_filter]
  exact ⟨fun h => (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff (M := ZMod p) (R := ℂ)).mp h.2,
    fun h => ⟨Finset.mem_univ _,
      (MulChar.mem_subgroupOrderIsoSubgroupMulChar_iff (M := ZMod p) (R := ℂ)).mpr h⟩⟩

theorem sep_Xf (hp2 : p ≠ 2) (u : (ZMod p)ˣ) (hu : u ∉ Hs hp2) : ∃ χ ∈ Xf hp2, χ u ≠ 1 := by
  by_contra h
  push Not at h
  apply hu
  have key : u ∈ (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ).symm
      (OrderDual.toDual (Xs hp2)) := by
    refine (MulChar.mem_subgroupOrderIsoSubgroupMulChar_symm_iff (M := ZMod p) (R := ℂ)).mpr ?_
    intro χ hχ
    classical
    exact h χ (by simp [Xf, hχ])
  have e : (MulChar.subgroupOrderIsoSubgroupMulChar (ZMod p) ℂ).symm (OrderDual.toDual (Xs hp2)) =
      Hs hp2 := by
    simp only [Xs, OrderDual.toDual_ofDual, OrderIso.symm_apply_apply]
  rwa [e] at key

theorem orderOf_u2 (hp2 : p ≠ 2) : orderOf (u2 hp2) = tt p := by
  unfold tt u2
  rw [← orderOf_units]; rfl

theorem card_Xf (hp2 : p ≠ 2) : (Xf hp2).card * tt p = p - 1 := by
  classical
  have h1 : (Xf hp2).card = Nat.card (Xs hp2) := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun χ => by simp [Xf])
  have h2 : Nat.card (Xs hp2) = (Hs hp2).index := by
    rw [Xs, MulChar.card_subgroupOrderIsoSubgroupMulChar, Subgroup.index_eq_card]
  have h3 : Nat.card (Hs hp2) = tt p := by
    rw [Hs, Nat.card_zpowers, orderOf_u2]
  have h4 := (Hs hp2).index_mul_card
  rw [h3, Nat.card_eq_fintype_card, ZMod.card_units] at h4
  rw [h1, h2, h4]

/-- The image of `i ↦ 2^i`, `i < t`. -/
noncomputable def Hset (p : ℕ) : Finset (ZMod p) := univ.image (fun i : Fin (tt p) => (2 : ZMod p) ^ (i : ℕ))

theorem unit_mem_Hs (hp2 : p ≠ 2) (u : (ZMod p)ˣ) : u ∈ Hs hp2 ↔ (u : ZMod p) ∈ Hset p := by
  classical
  rw [Hs, mem_zpowers_iff_mem_range_orderOf, orderOf_u2]
  simp only [Finset.mem_image, Finset.mem_range, Hset, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨⟨i, hi⟩, by simp [u2]⟩
  · rintro ⟨i, hi⟩
    refine ⟨i, i.isLt, ?_⟩
    apply Units.ext
    simp [u2, hi]

theorem zero_not_mem_Hset (hp2 : p ≠ 2) : (0 : ZMod p) ∉ Hset p := by
  simp only [Hset, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
  intro i h
  exact pow_ne_zero _ (two_ne_zero_of_odd p hp2) h

/-- `Σ_{χ ∈ X} χ(x) = m · 1_H(x)`. -/
theorem sum_X (hp2 : p ≠ 2) (x : ZMod p) :
    ∑ χ ∈ Xf hp2, χ x = if x ∈ Hset p then ((Xf hp2).card : ℂ) else 0 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    by_cases hu : u ∈ Hs hp2
    · rw [if_pos ((unit_mem_Hs hp2 u).mp hu)]
      rw [Finset.sum_congr rfl (fun χ hχ => (mem_Xf hp2 χ).mp hχ u hu)]
      simp
    · rw [if_neg (fun h => hu ((unit_mem_Hs hp2 u).mpr h))]
      obtain ⟨χ₀, hχ₀, hne⟩ := sep_Xf hp2 u hu
      have hshift : ∑ χ ∈ Xf hp2, χ (u : ZMod p) = ∑ χ ∈ Xf hp2, (χ₀ * χ) (u : ZMod p) := by
        apply Finset.sum_nbij' (fun χ => χ₀⁻¹ * χ) (fun χ => χ₀ * χ)
        · intro χ hχ
          rw [mem_Xf] at hχ ⊢
          intro v hv
          rw [MulChar.mul_apply, hχ v hv, mul_one, MulChar.inv_apply',
            ← Units.val_inv_eq_inv_val v,
            (mem_Xf hp2 χ₀).mp hχ₀ _ (inv_mem hv)]
        · intro χ hχ
          rw [mem_Xf] at hχ ⊢
          intro v hv
          rw [MulChar.mul_apply, hχ v hv, (mem_Xf hp2 χ₀).mp hχ₀ v hv, mul_one]
        · intro χ _; simp
        · intro χ _; simp
        · intro χ _; simp
      have : ∑ χ ∈ Xf hp2, (χ₀ * χ) (u : ZMod p) = χ₀ u * ∑ χ ∈ Xf hp2, χ (u : ZMod p) := by
        rw [Finset.mul_sum]; rfl
      rw [this] at hshift
      have h0 : (1 - χ₀ u) * ∑ χ ∈ Xf hp2, χ (u : ZMod p) = 0 := by linear_combination hshift
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd (by linear_combination -h) hne
      · exact h
  · rw [if_neg (fun h => by
      have : (0 : ZMod p) = x := by
        by_contra hne
        exact hx (Ne.isUnit (Ne.symm hne))
      subst this; exact zero_not_mem_Hset hp2 h)]
    exact Finset.sum_eq_zero (fun χ _ => χ.map_nonunit hx)

/-! ## The character expansion of `N₂` -/

theorem N2_eq_card (c : ZMod p) :
    N2 p c = (univ.filter fun x : ZMod p => x ∈ Hset p ∧ c - x ∈ Hset p).card := by
  unfold N2
  apply Finset.card_bij (fun k _ => (2 : ZMod p) ^ (k.1 : ℕ))
  · intro k hk
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    refine ⟨Finset.mem_image.mpr ⟨k.1, Finset.mem_univ _, rfl⟩,
      Finset.mem_image.mpr ⟨k.2, Finset.mem_univ _, ?_⟩⟩
    linear_combination hk
  · intro k hk k' hk' h
    simp only [mem_filter, mem_univ, true_and] at hk hk'
    have h1 := pow_inj_tt p _ _ h
    have h2 : (2 : ZMod p) ^ (k.2 : ℕ) = 2 ^ (k'.2 : ℕ) := by
      rw [h] at hk; linear_combination hk - hk'
    exact Prod.ext h1 (pow_inj_tt p _ _ h2)
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, Hset, Finset.mem_image] at hx
    obtain ⟨⟨i, rfl⟩, ⟨j, hj⟩⟩ := hx
    exact ⟨(i, j), by simp only [mem_filter, mem_univ, true_and]; linear_combination hj, rfl⟩

theorem sum_shift (χ ψ : MulChar (ZMod p) ℂ) (c : ZMod p) (hc : c ≠ 0) :
    ∑ x : ZMod p, χ x * ψ (c - x) = χ c * ψ c * jacobiSum χ ψ := by
  unfold jacobiSum
  rw [Finset.mul_sum]
  symm
  apply Fintype.sum_bijective (fun u => c * u) (mulLeft_bijective₀ c hc)
  intro u
  rw [show c - c * u = c * (1 - u) by ring, map_mul, map_mul]
  ring

theorem expand_N2 (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    ((Xf hp2).card : ℂ) ^ 2 * (N2 p c : ℂ) =
      ∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, χ c * ψ c * jacobiSum χ ψ := by
  rw [N2_eq_card, Finset.card_filter]
  push_cast
  rw [Finset.mul_sum]
  have hterm : ∀ x : ZMod p, ((Xf hp2).card : ℂ) ^ 2 *
      (if x ∈ Hset p ∧ c - x ∈ Hset p then (1 : ℂ) else 0) =
      (∑ χ ∈ Xf hp2, χ x) * (∑ ψ ∈ Xf hp2, ψ (c - x)) := by
    intro x
    rw [sum_X, sum_X]
    by_cases h1 : x ∈ Hset p <;> by_cases h2 : c - x ∈ Hset p <;> simp [h1, h2, sq]
  rw [Finset.sum_congr rfl (fun x _ => hterm x)]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro χ _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ψ _
  rw [← sum_shift χ ψ c hc]

theorem jacobi_bound (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0) :
    (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + Real.sqrt p := by
  have hm := card_Xf hp2
  set m := (Xf hp2).card
  have hp3 : 3 ≤ p := by have := hp.out.two_le; omega
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, zero_mul] at hm; omega
    · exact h
  have hsq := one_le_sqrt_p (p := p)
  -- the norm bound on the right-hand side of `expand_N2`
  have hJ : ∀ χ ψ : MulChar (ZMod p) ℂ, ‖jacobiSum χ ψ‖ ≤
      (if χ = 1 ∧ ψ = 1 then ((p : ℝ) - 2) else 0) + Real.sqrt p := by
    intro χ ψ
    by_cases h : χ = 1 ∧ ψ = 1
    · rw [if_pos h, h.1, h.2, jacobiSum_one_one, ZMod.card]
      have : ((p : ℂ) - 2) = (((p : ℝ) - 2 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by
        have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
        linarith)]
      linarith
    · rw [if_neg h, zero_add]; exact jacobi_norm_le χ ψ h
  have hbound : ‖∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, χ c * ψ c * jacobiSum χ ψ‖ ≤
      ((p : ℝ) - 2) + (m : ℝ) ^ 2 * Real.sqrt p := by
    calc ‖∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, χ c * ψ c * jacobiSum χ ψ‖
        ≤ ∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, ‖χ c * ψ c * jacobiSum χ ψ‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun χ _ => norm_sum_le _ _))
      _ ≤ ∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2,
            ((if χ = 1 ∧ ψ = 1 then ((p : ℝ) - 2) else 0) + Real.sqrt p) := by
          apply Finset.sum_le_sum; intro χ _
          apply Finset.sum_le_sum; intro ψ _
          rw [norm_mul, norm_mul]
          have h1 := char_norm_le χ c
          have h2 := char_norm_le ψ c
          have h3 := hJ χ ψ
          have h4 := norm_nonneg (jacobiSum χ ψ)
          calc ‖χ c‖ * ‖ψ c‖ * ‖jacobiSum χ ψ‖ ≤ 1 * 1 * ‖jacobiSum χ ψ‖ := by gcongr
            _ ≤ _ := by linarith
      _ ≤ ((p : ℝ) - 2) + (m : ℝ) ^ 2 * Real.sqrt p := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          have hone : ∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, (if χ = 1 ∧ ψ = 1 then ((p : ℝ) - 2) else 0) ≤
              (p : ℝ) - 2 := by
            have hp2r : (0 : ℝ) ≤ (p : ℝ) - 2 := by
              have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
              linarith
            calc ∑ χ ∈ Xf hp2, ∑ ψ ∈ Xf hp2, (if χ = 1 ∧ ψ = 1 then ((p : ℝ) - 2) else 0)
                ≤ ∑ χ ∈ Xf hp2, (if χ = 1 then ((p : ℝ) - 2) else 0) := by
                  apply Finset.sum_le_sum; intro χ _
                  by_cases hχ : χ = 1
                  · simp only [hχ, true_and, if_true]
                    rw [Finset.sum_ite_eq']
                    split_ifs <;> linarith
                  · simp [hχ]
              _ ≤ (p : ℝ) - 2 := by
                  rw [Finset.sum_ite_eq']; split_ifs <;> linarith
          have : (m : ℝ) * ((m : ℝ) * Real.sqrt p) = (m : ℝ) ^ 2 * Real.sqrt p := by ring
          linarith
  have hexp := expand_N2 hp2 c hc
  have hnorm : (m : ℝ) ^ 2 * (N2 p c : ℝ) ≤ ((p : ℝ) - 2) + (m : ℝ) ^ 2 * Real.sqrt p := by
    have : ‖((m : ℂ) ^ 2 * (N2 p c : ℂ))‖ = (m : ℝ) ^ 2 * (N2 p c : ℝ) := by
      rw [show ((m : ℂ) ^ 2 * (N2 p c : ℂ)) = (((m : ℝ) ^ 2 * (N2 p c : ℝ) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← this, hexp]; exact hbound
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm0
  have hmt : (m : ℝ) * tt p = p - 1 := by
    have : ((m * tt p : ℕ) : ℝ) = ((p - 1 : ℕ) : ℝ) := by rw [hm]
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this; linarith
  have hpp : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  -- `(p − 2)/m² ≤ t²/p`
  have hkey : ((p : ℝ) - 2) ≤ (m : ℝ) ^ 2 * ((tt p : ℝ) ^ 2 / p) := by
    rw [mul_div_assoc', le_div_iff₀ hpp]
    have : (m : ℝ) ^ 2 * (tt p : ℝ) ^ 2 = ((p : ℝ) - 1) ^ 2 := by rw [← hmt]; ring
    rw [this]; nlinarith
  have : (m : ℝ) ^ 2 * (N2 p c : ℝ) ≤ (m : ℝ) ^ 2 * ((tt p : ℝ) ^ 2 / p + Real.sqrt p) := by
    rw [mul_add]; linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- **The two-draw bound, Jacobi regime**: if `√p ≤ t^{2/3}` (i.e. `p ≤ t^{4/3}`), then
`N₂(c) ≤ t²/p + 4 t^{2/3}`. -/
theorem twoDraw_jacobi (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (c : ZMod p) (hc : c ≠ 0)
    (hreg : Real.sqrt p ≤ (tt p : ℝ) ^ ((2 : ℝ) / 3)) :
    (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := jacobi_bound hp2 c hc
  have h0 : 0 ≤ (tt p : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  linarith

/-- The remaining (Stepanov) regime of the two-draw bound: `t > 64` and `√p > t^{2/3}`. -/
def TwoDrawStepanov : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ c : ZMod p, c ≠ 0 → 64 < tt p →
    (tt p : ℝ) ^ ((2 : ℝ) / 3) < Real.sqrt p →
    (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3)

/-- `t ≤ 64`: the trivial bound `N₂ ≤ t ≤ 4 t^{2/3}`. -/
theorem twoDraw_small (p : ℕ) (c : ZMod p) (ht : tt p ≤ 64) :
    (N2 p c : ℝ) ≤ (tt p : ℝ) ^ 2 / p + 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) := by
  have h1 : (N2 p c : ℝ) ≤ tt p := by exact_mod_cast N2_le_tt p c
  have h2 : (tt p : ℝ) ≤ 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) := by
    rcases Nat.eq_zero_or_pos (tt p) with h0 | h0
    · rw [h0]; simp
    have ht0 : (0 : ℝ) < tt p := by exact_mod_cast h0
    have hsplit : (tt p : ℝ) = (tt p : ℝ) ^ ((2 : ℝ) / 3) * (tt p : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_add ht0]; norm_num
    have h3 : (tt p : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 := by
      have : (tt p : ℝ) ≤ 4 ^ (3 : ℝ) := by norm_num; exact_mod_cast ht
      calc (tt p : ℝ) ^ ((1 : ℝ) / 3) ≤ (4 ^ (3 : ℝ)) ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow ht0.le this (by norm_num)
        _ = 4 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
    have hA := Real.rpow_pos_of_pos ht0 ((2 : ℝ) / 3)
    calc (tt p : ℝ) = (tt p : ℝ) ^ ((2 : ℝ) / 3) * (tt p : ℝ) ^ ((1 : ℝ) / 3) := hsplit
      _ ≤ (tt p : ℝ) ^ ((2 : ℝ) / 3) * 4 := mul_le_mul_of_nonneg_left h3 hA.le
      _ = 4 * (tt p : ℝ) ^ ((2 : ℝ) / 3) := by ring
  have h4 : 0 ≤ (tt p : ℝ) ^ 2 / p := by positivity
  linarith

/-- **`TwoDraw` from its Stepanov regime** (the Jacobi regime and `t ≤ 64` are proved). -/
theorem twoDraw_of_stepanov (h : TwoDrawStepanov) : TwoDraw := by
  intro p hp hp2 c hc
  by_cases ht : tt p ≤ 64
  · exact twoDraw_small p c ht
  by_cases hreg : Real.sqrt p ≤ (tt p : ℝ) ^ ((2 : ℝ) / 3)
  · exact twoDraw_jacobi p hp hp2 c hc hreg
  · exact h p hp hp2 c hc (by omega) (lt_of_not_ge hreg)

end Erdos10.E2.PPower
