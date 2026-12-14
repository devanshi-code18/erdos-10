import E7.NearbyW3

/-!
# E7 / Theorem 9.11: the second moment (modulo Selberg's sieve and `MertensIII`)

* `SelbergPairs` (named input; Selberg's upper-bound sieve, e.g. Halberstam–Richert, *Sieve Methods*, Thm 3.11):
  `#{p ≤ x : p, p + D prime} ≤ C x/(log x)² · W(D)` uniformly in even `D > 0`;
* `second_moment_pairs`: `Σ_{n∈I} R(n)² ≤ |𝒮||P| + Σ_{s ≠ s'} π₂(2X; |s − s'|)`;
* `pair_W_sum` (`MertensIII`): `Σ_{s ≠ s' ∈ 𝒮} W(|s − s'|) ≤ C(|A|,d−1) C(|A|,d) · C (hi + log N)`.
-/

open Finset

namespace E7.Nearby

/-- `π₂(x; D) = #{p ≤ x : p, p + D prime}` -/
def pi2 (x D : ℕ) : ℕ := ((Icc 1 x).filter (fun p => p.Prime ∧ (p + D).Prime)).card

/-- **named input**: Selberg's upper-bound sieve for prime pairs, uniformly in the even shift -/
def SelbergPairs : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℕ, 2 ≤ x → ∀ D : ℕ, 0 < D → Even D →
    (pi2 x D : ℝ) ≤ C * x / Real.log x ^ 2 * Wf D

open Classical in
/-- **the second moment, combinatorial part** -/
theorem second_moment_pairs (X t : ℕ) (S P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 1 ≤ p ∧ p ≤ 2 * X) :
    ∑ n ∈ Icc X (2 * X), ((S.filter (fun s => n - t - s ∈ P)).card : ℝ) ^ 2 ≤
      S.card * P.card + ∑ s ∈ S, ∑ s' ∈ S.erase s, (pi2 (2 * X) (max s s' - min s s') : ℝ) := by
  set I := Icc X (2 * X)
  -- expand the square
  have hexp : ∀ n, ((S.filter (fun s => n - t - s ∈ P)).card : ℝ) ^ 2 =
      ∑ s ∈ S, ∑ s' ∈ S, (if n - t - s ∈ P ∧ n - t - s' ∈ P then (1 : ℝ) else 0) := by
    intro n
    rw [card_filter, Nat.cast_sum, sq, sum_mul_sum]
    apply sum_congr rfl; intro s _; apply sum_congr rfl; intro s' _
    by_cases h1 : n - t - s ∈ P <;> by_cases h2 : n - t - s' ∈ P <;> simp [h1, h2]
  simp_rw [hexp]
  rw [sum_comm]
  rw [show S.card * (P.card : ℝ) = ∑ _s ∈ S, (P.card : ℝ) by rw [sum_const, nsmul_eq_mul]]
  rw [← sum_add_distrib]
  apply sum_le_sum; intro s hs
  rw [sum_comm, ← add_sum_erase _ _ hs]
  apply add_le_add
  · -- diagonal
    simp only [and_self]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    apply card_le_card_of_injOn (fun n => n - t - s)
    · intro n hn; rw [mem_coe, mem_filter] at hn; exact hn.2
    · intro n hn n' hn' h
      rw [mem_coe, mem_filter] at hn hn'
      have h1 := (hP _ hn.2).2.1
      have h2 := (hP _ hn'.2).2.1
      have h' : n - t - s = n' - t - s := h
      omega
  · apply sum_le_sum; intro s' hs'
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    unfold pi2
    apply card_le_card_of_injOn (fun n => n - t - max s s')
    · intro n hn
      rw [mem_coe, mem_filter] at hn
      obtain ⟨hp1, hp1a, hp1b⟩ := hP _ hn.2.1
      obtain ⟨hp2, hp2a, hp2b⟩ := hP _ hn.2.2
      rw [mem_coe, mem_filter, mem_Icc]
      rcases le_total s s' with h | h
      · rw [max_eq_right h, min_eq_left h]
        refine ⟨⟨hp2a, hp2b⟩, hp2, ?_⟩
        rw [show n - t - s' + (s' - s) = n - t - s by omega]; exact hp1
      · rw [max_eq_left h, min_eq_right h]
        refine ⟨⟨hp1a, hp1b⟩, hp1, ?_⟩
        rw [show n - t - s + (s - s') = n - t - s' by omega]; exact hp2
    · intro n hn n' hn' h
      rw [mem_coe, mem_filter] at hn hn'
      have a1 := (hP _ hn.2.1).2.1
      have a2 := (hP _ hn.2.2).2.1
      have a3 := (hP _ hn'.2.1).2.1
      have a4 := (hP _ hn'.2.2).2.1
      have h' : n - t - max s s' = n' - t - max s s' := h
      rcases le_total s s' with hh | hh
      · rw [max_eq_right hh] at h'; omega
      · rw [max_eq_left hh] at h'; omega

lemma sum_pow_le_of_sub {lo hi T a0 : ℕ} {E : Finset ℕ} (hE : E ⊆ expSet lo hi T a0) :
    ∑ e ∈ E, 2 ^ e ≤ E.card * 2 ^ hi := by
  calc ∑ e ∈ E, 2 ^ e ≤ ∑ _e ∈ E, 2 ^ hi := by
        apply sum_le_sum; intro e he
        have := hE he
        unfold expSet at this; rw [mem_filter, mem_Icc] at this
        exact Nat.pow_le_pow_right (by norm_num) this.1.2
    _ = E.card * 2 ^ hi := by rw [sum_const, smul_eq_mul]

lemma maxmin_eq (s s' : ℕ) : max s s' - min s s' = ((s : ℤ) - s').natAbs := by
  rcases le_total s s' with h | h
  · rw [max_eq_right h, min_eq_left h]; omega
  · rw [max_eq_left h, min_eq_right h]; omega

/-- **the pair `W`-sum** (`MertensIII`) -/
theorem pair_W_sum (hM : E7.Scale.MertensIII) :
    ∃ C : ℝ, 0 < C ∧ ∀ (lo hi T a0 d N : ℕ), 1 ≤ d → 256 ≤ N → 2 * d * 2 ^ hi ≤ N →
      ∑ s ∈ shiftSet lo hi T a0 d, ∑ s' ∈ (shiftSet lo hi T a0 d).erase s, Wf (max s s' - min s s') ≤
        ((expSet lo hi T a0).card.choose (d - 1) * (expSet lo hi T a0).card.choose d : ℕ) *
          (C * (hi + Real.log N)) := by
  classical
  obtain ⟨C, hC0, hC⟩ := W_average hM
  refine ⟨C, hC0, fun lo hi T a0 d N hd hN hNd => ?_⟩
  set A := expSet lo hi T a0
  set σ : Finset ℕ → ℕ := fun E => ∑ e ∈ E, 2 ^ e
  have hσ : Function.Injective σ := pow_sum_inj
  set g : (Finset ℕ × Finset ℕ) × ℕ → ℝ := fun q =>
    if (2 : ℤ) ^ q.2 + ((σ q.1.1 : ℤ) - σ q.1.2) = 0 then 0
    else Wf ((2 : ℤ) ^ q.2 + ((σ q.1.1 : ℤ) - σ q.1.2)).natAbs
  have hg0 : ∀ q, 0 ≤ g q := by
    intro q; simp only [g]; split_ifs
    · exact le_rfl
    · unfold Wf; apply prod_nonneg; intro ℓ hℓ
      simp only [mem_filter, Nat.mem_primeFactors] at hℓ
      linarith [one_le_factor ℓ hℓ.1.1 hℓ.2]
  -- reindex the left side over pairs of exponent sets
  set D := ((A.powersetCard d) ×ˢ (A.powersetCard d)).filter (fun p => p.1 ≠ p.2)
  have hL : ∑ s ∈ shiftSet lo hi T a0 d, ∑ s' ∈ (shiftSet lo hi T a0 d).erase s, Wf (max s s' - min s s') =
      ∑ p ∈ D, Wf (max (σ p.1) (σ p.2) - min (σ p.1) (σ p.2)) := by
    unfold shiftSet
    rw [sum_image (fun E _ E' _ h => hσ h)]
    have hin : ∀ E ∈ A.powersetCard d,
        ∑ s' ∈ ((A.powersetCard d).image σ).erase (σ E), Wf (max (σ E) s' - min (σ E) s') =
          ∑ E' ∈ A.powersetCard d, (if E ≠ E' then Wf (max (σ E) (σ E') - min (σ E) (σ E')) else 0) := by
      intro E hE
      rw [← image_erase hσ, sum_image (fun x _ y _ h => hσ h), ← filter_ne', sum_filter]
      apply sum_congr rfl; intro E' _
      by_cases h : E = E' <;> simp [h, eq_comm]
    rw [sum_congr rfl hin, ← sum_product' (f := fun E E' =>
      if E ≠ E' then Wf (max (σ E) (σ E') - min (σ E) (σ E')) else 0), ← sum_filter]
  rw [hL]
  -- the injection `(E, E') ↦ ((E \ {e*}, E'), e*)`
  have hne : ∀ p ∈ D, (p.1 \ p.2).Nonempty := by
    intro p hp
    simp only [D, mem_filter, mem_product, mem_powersetCard] at hp
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at h
    exact hp.2 (eq_of_subset_of_card_le h (by rw [hp.1.1.2, hp.1.2.2]))
  set estar : Finset ℕ × Finset ℕ → ℕ := fun p => if h : (p.1 \ p.2).Nonempty then (p.1 \ p.2).max' h else 0
  set φ : Finset ℕ × Finset ℕ → (Finset ℕ × Finset ℕ) × ℕ := fun p => ((p.1.erase (estar p), p.2), estar p)
  have hmem : ∀ p ∈ D, estar p ∈ p.1 ∧ estar p ∉ p.2 := by
    intro p hp
    simp only [estar, dif_pos (hne p hp)]
    have := max'_mem _ (hne p hp)
    rw [mem_sdiff] at this; exact this
  have hval : ∀ p ∈ D, Wf (max (σ p.1) (σ p.2) - min (σ p.1) (σ p.2)) = g (φ p) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hmem p hp
    have hs : (σ p.1 : ℤ) = 2 ^ estar p + σ (p.1.erase (estar p)) := by
      simp only [σ]; rw [← add_sum_erase _ _ h1]; push_cast; ring
    have hne' : σ p.1 ≠ σ p.2 := by
      intro h; apply (mem_filter.mp hp).2; exact hσ h
    simp only [g, φ]
    rw [maxmin_eq]
    have e : (2 : ℤ) ^ estar p + ((σ (p.1.erase (estar p)) : ℤ) - σ p.2) = (σ p.1 : ℤ) - σ p.2 := by rw [hs]; ring
    rw [e, if_neg (by intro h; apply hne'; exact_mod_cast (sub_eq_zero.mp h))]
  have hinj : Set.InjOn φ D := by
    intro p hp p' hp' h
    simp only [φ, Prod.mk.injEq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have m1 := (hmem p hp).1
    have m2 := (hmem p' hp').1
    apply Prod.ext
    · rw [← insert_erase m1, ← insert_erase m2, h1, h3]
    · exact h2
  set Q := ((A.powersetCard (d - 1)) ×ˢ (A.powersetCard d)) ×ˢ range (hi + 1)
  have hsub : D.image φ ⊆ Q := by
    intro q hq
    rw [mem_image] at hq
    obtain ⟨p, hp, rfl⟩ := hq
    have hp' := hp
    simp only [D, mem_filter, mem_product, mem_powersetCard] at hp'
    obtain ⟨h1, h2⟩ := hmem p hp
    simp only [Q, φ, mem_product, mem_powersetCard, mem_range]
    refine ⟨⟨⟨(erase_subset _ _).trans hp'.1.1.1, by rw [card_erase_of_mem h1, hp'.1.1.2]⟩, hp'.1.2⟩, ?_⟩
    have := hp'.1.1.1 h1
    unfold A expSet at this; rw [mem_filter, mem_Icc] at this; omega
  calc ∑ p ∈ D, Wf (max (σ p.1) (σ p.2) - min (σ p.1) (σ p.2)) = ∑ p ∈ D, g (φ p) := sum_congr rfl hval
    _ = ∑ q ∈ D.image φ, g q := (sum_image hinj).symm
    _ ≤ ∑ q ∈ Q, g q := sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => hg0 q)
    _ = ∑ FE ∈ (A.powersetCard (d - 1)) ×ˢ (A.powersetCard d), ∑ a ∈ range (hi + 1), g (FE, a) := sum_product _ _ _
    _ ≤ ∑ _FE ∈ (A.powersetCard (d - 1)) ×ˢ (A.powersetCard d), C * (hi + Real.log N) := by
        apply sum_le_sum; intro FE hFE
        simp only [mem_product, mem_powersetCard] at hFE
        have hb : ∀ a ≤ hi, |(2 : ℤ) ^ a + ((σ FE.1 : ℤ) - σ FE.2)| ≤ N := by
          intro a ha
          have e1 := sum_pow_le_of_sub hFE.1.1
          have e2 := sum_pow_le_of_sub hFE.2.1
          rw [hFE.1.2] at e1; rw [hFE.2.2] at e2
          have e3 : 2 ^ a ≤ 2 ^ hi := Nat.pow_le_pow_right (by norm_num) ha
          have e4 : (d - 1) * 2 ^ hi + 2 ^ hi = d * 2 ^ hi := by
            rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hd]
          have hle : 2 ^ a + σ FE.1 + σ FE.2 ≤ N := by
            have : 2 ^ a + σ FE.1 + σ FE.2 ≤ 2 * d * 2 ^ hi := by
              simp only [σ]; nlinarith
            omega
          rw [abs_le]; constructor <;> push_cast <;> [skip; skip] <;>
            · have : ((2 ^ a + σ FE.1 + σ FE.2 : ℕ) : ℤ) ≤ N := by exact_mod_cast hle
              push_cast at this
              have : (0 : ℤ) ≤ 2 ^ a := by positivity
              have : (0 : ℤ) ≤ σ FE.1 := by positivity
              have : (0 : ℤ) ≤ σ FE.2 := by positivity
              linarith
        exact hC N hN hi _ hb
    _ = ((A.card.choose (d - 1) * A.card.choose d : ℕ) : ℝ) * (C * (hi + Real.log N)) := by
        rw [sum_const, nsmul_eq_mul, card_product, card_powersetCard, card_powersetCard]

end E7.Nearby
