import E7.NearbyRest

/-!
# E7 / Theorem 9.11: the shift construction

`expSet lo hi T a₀ = {e ∈ [lo, hi] : e ≡ a₀ (mod T)}`, `shiftSet = {Σ_{e∈E} 2^e : E ⊆ expSet, |E| = d}`.
* `shift_sumPows`, `shift_dvd`, `shift_le`: each shift is a sum of `d` powers, a multiple of `2^lo`, `≤ d·2^hi`;
* `card_shiftSet`: `|𝒮| = C(|A|, d)` (binary expansion); `card_expSet_ge`: `|A| ≥ (hi + 1 − lo)/T`;
* `pow_modEq`: for `M = 2^v M_o` (`M_o` odd), `T = ord_{M_o}(2)`, exponents `≥ v` congruent mod `T` give
  `2^e ≡ 2^{a₀} (mod M)`; `shift_modEq`: every shift is `≡ d·2^{a₀} (mod M)`.
-/

open Finset

namespace E7.Nearby

/-- the admissible exponents -/
def expSet (lo hi T a0 : ℕ) : Finset ℕ := (Icc lo hi).filter (fun e => e % T = a0 % T)

/-- the shifts -/
def shiftSet (lo hi T a0 d : ℕ) : Finset ℕ :=
  ((expSet lo hi T a0).powersetCard d).image (fun E => ∑ e ∈ E, 2 ^ e)

lemma sum_sort_map (E : Finset ℕ) : ((E.sort).map (fun e => 2 ^ e)).sum = ∑ e ∈ E, 2 ^ e := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, sort_eq]; rfl

lemma pow_sum_inj : Function.Injective (fun E : Finset ℕ => ∑ e ∈ E, 2 ^ e) := by
  intro E E' h
  simp only at h
  have h1 := Nat.bitIndices_sum_map_two_pow (sortedLT_sort E)
  have h2 := Nat.bitIndices_sum_map_two_pow (sortedLT_sort E')
  rw [sum_sort_map] at h1 h2
  rw [h] at h1
  have : E.sort = E'.sort := h1.symm.trans h2
  rw [← sort_toFinset E (· ≤ ·), ← sort_toFinset E' (· ≤ ·)]
  exact congrArg List.toFinset this

theorem card_shiftSet (lo hi T a0 d : ℕ) :
    (shiftSet lo hi T a0 d).card = ((expSet lo hi T a0).card).choose d := by
  unfold shiftSet
  rw [card_image_of_injective _ pow_sum_inj, card_powersetCard]

lemma mem_shiftSet {lo hi T a0 d s : ℕ} (hs : s ∈ shiftSet lo hi T a0 d) :
    ∃ E ⊆ expSet lo hi T a0, E.card = d ∧ s = ∑ e ∈ E, 2 ^ e := by
  unfold shiftSet at hs
  obtain ⟨E, hE, rfl⟩ := mem_image.mp hs
  rw [mem_powersetCard] at hE
  exact ⟨E, hE.1, hE.2, rfl⟩

theorem shift_sumPows {lo hi T a0 d s : ℕ} (hs : s ∈ shiftSet lo hi T a0 d) : SumPows d s := by
  obtain ⟨E, _, hEc, rfl⟩ := mem_shiftSet hs
  exact ⟨E.sort, by rw [length_sort]; omega, sum_sort_map E⟩

theorem shift_dvd {lo hi T a0 d s : ℕ} (hs : s ∈ shiftSet lo hi T a0 d) : 2 ^ lo ∣ s := by
  obtain ⟨E, hE, _, rfl⟩ := mem_shiftSet hs
  apply dvd_sum; intro e he
  have := hE he
  unfold expSet at this; rw [mem_filter, mem_Icc] at this
  exact pow_dvd_pow 2 this.1.1

theorem shift_le {lo hi T a0 d s : ℕ} (hs : s ∈ shiftSet lo hi T a0 d) : s ≤ d * 2 ^ hi := by
  obtain ⟨E, hE, hEc, rfl⟩ := mem_shiftSet hs
  calc ∑ e ∈ E, 2 ^ e ≤ ∑ _e ∈ E, 2 ^ hi := by
        apply sum_le_sum; intro e he
        have := hE he
        unfold expSet at this; rw [mem_filter, mem_Icc] at this
        exact Nat.pow_le_pow_right (by norm_num) this.1.2
    _ = d * 2 ^ hi := by rw [sum_const, hEc, smul_eq_mul]

/-- `|A| ≥ (hi + 1 − lo)/T` -/
theorem card_expSet_ge (lo hi T a0 : ℕ) (hT : 0 < T) : (hi + 1 - lo) / T ≤ (expSet lo hi T a0).card := by
  set δ := (a0 % T + T - lo % T) % T
  have hδ : δ < T := Nat.mod_lt _ hT
  have hρ : lo % T < T := Nat.mod_lt _ hT
  have hcong : ∀ j, (lo + δ + j * T) % T = a0 % T := by
    intro j
    have h1 : δ ≡ a0 % T + T - lo % T [MOD T] := Nat.mod_modEq _ _
    have h2 : lo ≡ lo % T [MOD T] := (Nat.mod_modEq lo T).symm
    have h3 : lo + δ ≡ lo % T + (a0 % T + T - lo % T) [MOD T] := h2.add h1
    rw [show lo % T + (a0 % T + T - lo % T) = a0 % T + T by omega] at h3
    have h4 : a0 % T + T ≡ a0 [MOD T] := (Nat.add_modEq_right).trans (Nat.mod_modEq a0 T)
    have h5 : lo + δ + j * T ≡ lo + δ [MOD T] := by
      unfold Nat.ModEq; rw [Nat.add_mul_mod_self_right]
    exact h5.trans (h3.trans h4)
  calc (hi + 1 - lo) / T = (range ((hi + 1 - lo) / T)).card := by simp
    _ ≤ (expSet lo hi T a0).card := by
        apply card_le_card_of_injOn (fun j => lo + δ + j * T)
        · intro j hj
          rw [mem_coe, mem_range] at hj
          rw [mem_coe]
          unfold expSet; rw [mem_filter, mem_Icc]
          refine ⟨⟨le_trans (Nat.le_add_right lo δ) (Nat.le_add_right _ _), ?_⟩, hcong j⟩
          show lo + δ + j * T ≤ hi
          have hj' : (j + 1) * T ≤ (hi + 1 - lo) / T * T := Nat.mul_le_mul_right T hj
          have hd := Nat.div_mul_le_self (hi + 1 - lo) T
          have e : (j + 1) * T = j * T + T := by ring
          rw [e] at hj'
          generalize j * T = P at *
          generalize (hi + 1 - lo) / T * T = Q at *
          omega
        · intro j _ j' _ h
          have h' : lo + δ + j * T = lo + δ + j' * T := h
          have : j * T = j' * T := by omega
          exact Nat.eq_of_mul_eq_mul_right hT this

/-- `2^e ≡ 2^{a₀} (mod M)` for `e, a₀ ≥ v`, `e ≡ a₀ (mod T)`, `M = 2^v M_o`, `T = ord_{M_o}(2)` -/
theorem pow_modEq (v Mo e a0 : ℕ) (hMo : Odd Mo) (he : v ≤ e) (ha : v ≤ a0)
    (hea : e % orderOf (2 : ZMod Mo) = a0 % orderOf (2 : ZMod Mo)) :
    2 ^ e ≡ 2 ^ a0 [MOD 2 ^ v * Mo] := by
  have hcop : Nat.Coprime (2 ^ v) Mo := Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hMo)
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  constructor
  · exact (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 he)).trans (Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 ha)).symm
  · rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [← pow_mod_orderOf, hea, pow_mod_orderOf]

/-- every shift is `≡ d·2^{a₀} (mod M)` -/
theorem shift_modEq (v Mo lo hi a0 d s : ℕ) (hMo : Odd Mo) (hlo : v ≤ lo) (ha : v ≤ a0)
    (hs : s ∈ shiftSet lo hi (orderOf (2 : ZMod Mo)) a0 d) : s ≡ d * 2 ^ a0 [MOD 2 ^ v * Mo] := by
  obtain ⟨E, hE, hEc, rfl⟩ := mem_shiftSet hs
  rw [← hEc]
  have : ∀ e ∈ E, 2 ^ e ≡ 2 ^ a0 [MOD 2 ^ v * Mo] := by
    intro e he
    have := hE he
    unfold expSet at this; rw [mem_filter, mem_Icc] at this
    exact pow_modEq v Mo e a0 hMo (hlo.trans this.1.1) ha this.2
  calc ∑ e ∈ E, 2 ^ e ≡ ∑ _e ∈ E, 2 ^ a0 [MOD 2 ^ v * Mo] := by
        rw [Nat.ModEq, Finset.sum_nat_mod, Finset.sum_nat_mod (s := E) (f := fun _ => 2 ^ a0)]
        congr 1; apply sum_congr rfl; intro e he; exact this e he
    _ = E.card * 2 ^ a0 := by rw [sum_const, smul_eq_mul]

end E7.Nearby
