import E3.HUIter

/-!
# Theorem 10.20 (3b), upper half: the deterministic upper inequality

For `z`, `B`, a finite set `P` of odd primes with orders `≤ z`, and targets `t`, with
`Y = (log z)^B`, `X = z^{10}`, the old sparse tests of order `> Y` (`Sold`), the good new primes
`Good = newPart ∖ badPart`:

`U(G_z) ≤ ∏_{q∈Good} (1 - α_q) · (U(G_0) + ∑_{p∈Sold} U(B_p)) + ∑_{q∈Good} e_q`,

`α_q = 1/q - C_F/q²`, `e_q = (4/q) |I(q)| C_T (1 + log log X)/(Y - 1)`.
-/

namespace E3

namespace HU

open Finset

/-- The old sparse tests of order `> Y`. -/
noncomputable def sparseOld (P : Finset ℕ) (z Y : ℝ) : Finset ℕ :=
  (oldPart P z).filter (fun p => (ord2 p : ℝ) ^ 10 ≤ p ∧ Y < ord2 p)

/-- The good new primes. -/
noncomputable def goodNew (B z : ℝ) (P : Finset ℕ) : Finset ℕ := newPart P z \ badPart B z (newPart P z)

lemma mem_goodNew {B z : ℝ} {P : Finset ℕ} {q : ℕ} :
    q ∈ goodNew B z P ↔ q ∈ newPart P z ∧ GoodNew B z q := by
  classical
  unfold goodNew badPart
  simp only [mem_sdiff, mem_filter, not_and, not_not]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, h2 h1⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun _ => h2⟩

lemma probC_mono {K M : ℕ} [NeZero M] (E F : Cplx K M → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ a, E a → F a) : probC E ≤ probC F := by
  unfold probC cntC
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (fun a ha => by
    simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact h a ha)

lemma dense_of_good {B z : ℝ} {q : ℕ} (h : GoodNew B z q) : (q : ℝ) < (ord2 q : ℝ) ^ 10 := h.1

lemma rough_of_good {B z : ℝ} {q : ℕ} (hq : 1 ≤ q) (h : GoodNew B z q) :
    (q : ℝ) ^ (1 / 20 : ℝ) ≤ roughPart (Real.log z ^ B) (ord2 q) := by
  have h1 := rpow_tenth_lt_ord h.1
  have h0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have h2 : (q : ℝ) ^ (1 / 20 : ℝ) = Real.sqrt ((q : ℝ) ^ (1 / 10 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul h0]; norm_num
  rw [h2]
  exact (Real.sqrt_le_sqrt h1.le).trans h.2

/-- **Deterministic upper inequality.** -/
theorem det_upper (hB : BourgainArbitrary) (hFH : FibreHit) (hTW : TouchWeight) :
    ∃ K₁ : ℕ, ∃ C_F C_T : ℝ, 0 ≤ C_F ∧ 0 ≤ C_T ∧ ∀ K : ℕ, K₁ ≤ K → ∀ (B z : ℝ) (P : Finset ℕ) (t : ℕ → ℕ),
      1 < Real.log z ^ B → 3 ≤ z ^ 10 → C_F ≤ Real.exp (Real.sqrt (Real.log z)) →
      (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
      headProb K P t ≤ (∏ q ∈ goodNew B z P, (1 - (1 / (q : ℝ) - C_F / (q : ℝ) ^ 2)))
          * (headProb K (oldPart P z) t + ∑ p ∈ sparseOld P z (Real.log z ^ B), hitProb K p t)
        + ∑ q ∈ goodNew B z P, 4 / (q : ℝ) * ((bigPrimes (Real.log z ^ B) q).card *
            (C_T * (1 + Real.log (Real.log (z ^ 10))) / (Real.log z ^ B - 1))) := by
  obtain ⟨K₂, h2p⟩ := card_box_two_hit_le hB
  obtain ⟨KF, C_F, hCF, hfib⟩ := hFH
  obtain ⟨C_T, hCT, htouch⟩ := touch_sum_le hTW
  refine ⟨max K₂ KF, C_F, C_T, hCF, hCT, fun K hK B z P t hY hX hz₀ hP => ?_⟩
  classical
  set Y := Real.log z ^ B with hYdef
  set M := lcmOrd P with hMdef
  have hPodd : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hM0 : 0 < M := HU.lcmOrd_pos P hPodd
  haveI : NeZero M := ⟨hM0.ne'⟩
  have hordM : ∀ p ∈ P, ord2 p ∣ M := fun p hp => ord2_dvd_lcmOrd hp
  set Old := oldPart P z with hOlddef
  set New := newPart P z with hNewdef
  set Sold := sparseOld P z Y with hSolddef
  set Old' := Old \ Sold with hOld'def
  set Good := goodNew B z P with hGooddef
  have hOldP : Old ⊆ P := filter_subset _ _
  have hNewP : New ⊆ P := filter_subset _ _
  have hGoodNew : Good ⊆ New := sdiff_subset
  have hSoldOld : Sold ⊆ Old := filter_subset _ _
  have hOld'P : Old' ⊆ P := sdiff_subset.trans hOldP
  have hGoodP : Good ⊆ P := hGoodNew.trans hNewP
  set x : Finset ℕ → ℝ := fun T => probC (avoidC (K := K) (M := M) (Old' ∪ T) t) with hxdef
  set α : ℕ → ℝ := fun q => 1 / (q : ℝ) - C_F / (q : ℝ) ^ 2 with hαdef
  set W : ℝ := C_T * (1 + Real.log (Real.log (z ^ 10))) / (Y - 1) with hWdef
  set e : ℕ → ℝ := fun q => 4 / (q : ℝ) * ((bigPrimes Y q).card * W) with hedef
  have hY1 : 0 < Y - 1 := by linarith
  have hlogX : 0 < 1 + Real.log (Real.log (z ^ 10)) := by
    have h1 : 1 < Real.log (z ^ 10) := by
      rw [Real.lt_log_iff_exp_lt (by linarith)]
      have := Real.exp_one_lt_d9; linarith
    have := Real.log_pos h1
    linarith
  have hW0 : 0 ≤ W := by positivity
  -- good primes
  have hgood : ∀ q ∈ Good, q.Prime ∧ q ≠ 2 ∧ GoodNew B z q ∧ Real.exp (Real.sqrt (Real.log z)) < ord2 q := by
    intro q hq
    rw [hGooddef, mem_goodNew] at hq
    have hqP := hNewP hq.1
    refine ⟨(hP q hqP).1, (hP q hqP).2.1, hq.2, ?_⟩
    have := (mem_filter.1 hq.1).2
    push_neg at this; exact this
  have hq_big : ∀ q ∈ Good, (ord2 q : ℝ) < q := by
    intro q hq
    obtain ⟨hqp, hq2, _, _⟩ := hgood q hq
    have h1 := Nat.le_of_dvd (by have := hqp.two_le; omega) (ord2_dvd_sub_one hqp hq2)
    have : ord2 q < q := by have := hqp.two_le; omega
    exact_mod_cast this
  have hqCF : ∀ q ∈ Good, C_F ≤ (q : ℝ) := fun q hq =>
    le_of_lt (lt_of_le_of_lt hz₀ ((hgood q hq).2.2.2.trans (hq_big q hq)))
  have hα0 : ∀ q ∈ Good, 0 ≤ α q := by
    intro q hq
    have hq1 : (0 : ℝ) < q := by exact_mod_cast (hgood q hq).1.pos
    simp only [hαdef]
    rw [show 1 / (q : ℝ) - C_F / (q : ℝ) ^ 2 = ((q : ℝ) - C_F) / (q : ℝ) ^ 2 by field_simp]
    exact div_nonneg (by linarith [hqCF q hq]) (by positivity)
  have hα1 : ∀ q ∈ Good, α q ≤ 1 := by
    intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hgood q hq).1.one_le
    simp only [hαdef]
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact hq1
    have : 0 ≤ C_F / (q : ℝ) ^ 2 := by positivity
    linarith
  -- (i)
  have hi : headProb K P t ≤ x Good := by
    rw [← probC_avoidC_eq_headProb K M P t hPodd (dvd_refl _)]
    apply probC_mono
    intro a ha p hp
    exact ha p ((union_subset hOld'P hGoodP) hp)
  -- (iii)
  have hiii : x ∅ ≤ headProb K Old t + ∑ p ∈ Sold, hitProb K p t := by
    have hOlddvd : lcmOrd Old ∣ M := Finset.lcm_mono hOldP
    rw [← probC_avoidC_eq_headProb K M Old t (fun p hp => hPodd p (hOldP hp)) hOlddvd]
    have hhit : ∀ p ∈ Sold, hitProb K p t = probC (hitC (K := K) (M := M) p t) := fun p hp =>
      (probC_hitC_eq_hitProb K M p (hPodd p (hOldP (hSoldOld hp))).1 (hPodd p (hOldP (hSoldOld hp))).2 t
        (hordM p (hOldP (hSoldOld hp)))).symm
    rw [sum_congr rfl hhit]
    simp only [hxdef, union_empty]
    unfold probC cntC
    rw [← sum_div, ← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have hsub : univ.filter (avoidC (K := K) (M := M) Old' t) ⊆
        univ.filter (avoidC (K := K) (M := M) Old t) ∪ Sold.biUnion (fun p => univ.filter (hitC (K := K) (M := M) p t)) := by
      intro a ha
      simp only [mem_filter, mem_univ, true_and] at ha
      by_cases h : avoidC (K := K) (M := M) Old t a
      · exact mem_union_left _ (by simpa using h)
      · simp only [avoidC, not_forall, not_not] at h
        obtain ⟨p, hp, hhp⟩ := h
        have hpS : p ∈ Sold := by
          by_contra hns
          exact ha p (mem_sdiff.2 ⟨hp, hns⟩) hhp
        exact mem_union_right _ (mem_biUnion.2 ⟨p, hpS, by simpa using hhp⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_biUnion_le (s := Sold) (t := fun p => univ.filter (hitC (K := K) (M := M) p t))
    have : (univ.filter (avoidC (K := K) (M := M) Old' t)).card ≤ (univ.filter (avoidC (K := K) (M := M) Old t)).card
        + ∑ p ∈ Sold, (univ.filter (hitC (K := K) (M := M) p t)).card := by omega
    exact_mod_cast this
  -- (ii) the step
  have hstep : ∀ T ⊆ Good, ∀ q ∈ Good, q ∉ T → x (insert q T) ≤ (1 - α q) * x T + e q := by
    intro T hT q hq hqT
    obtain ⟨hqp, hq2, hqg, hqz⟩ := hgood q hq
    have hS : ∀ p ∈ Old' ∪ T, ord2 p ∣ M := fun p hp => hordM p ((union_subset hOld'P (hT.trans hGoodP)) hp)
    have hst := step_count KF C_F hfib K (le_trans (le_max_right _ _) hK) M q hqp hq2 Y
      (rough_of_good hqp.one_le hqg) (hordM q (hGoodP hq)) (Old' ∪ T) hS t (hα0 q hq)
    -- x (insert q T) as a count
    have hins : univ.filter (avoidC (K := K) (M := M) (Old' ∪ insert q T) t)
        = univ.filter (fun a : Cplx K M => avoidC (Old' ∪ T) t a ∧ ¬ hitC q t a) := by
      ext a
      simp only [mem_filter, mem_univ, true_and, avoidC, mem_union, mem_insert]
      constructor
      · intro h; exact ⟨fun p hp => h p (hp.elim Or.inl (fun h' => Or.inr (Or.inr h'))), h q (Or.inr (Or.inl rfl))⟩
      · rintro ⟨h1, h2⟩ p hp
        rcases hp with hp | rfl | hp
        · exact h1 p (Or.inl hp)
        · exact h2
        · exact h1 p (Or.inr hp)
    -- the touching sum
    set D := (Old' ∪ T).filter (touches Y q) with hDdef
    have hDprop : ∀ p ∈ D, p.Prime ∧ p ≠ 2 ∧ (p : ℝ) ≤ z ^ 10 ∧ touches Y q p ∧ p ≠ q ∧
        (p : ℝ) < (ord2 p : ℝ) ^ 10 ∧ ord2 p ∣ M := by
      intro p hp
      rw [hDdef, mem_filter] at hp
      have hpP : p ∈ P := (union_subset hOld'P (hT.trans hGoodP)) hp.1
      obtain ⟨hpp, hp2, hpz⟩ := hP p hpP
      have hdense : (p : ℝ) < (ord2 p : ℝ) ^ 10 := by
        rcases mem_union.1 hp.1 with hpo | hpt
        · obtain ⟨ℓ, hℓ, hℓd⟩ := hp.2
          simp only [bigPrimes, mem_filter, Nat.mem_primeFactors] at hℓ
          haveI : NeZero p := ⟨hpp.ne_zero⟩
          have hdpos := ord2_pos_of_odd (hpp.odd_of_ne_two hp2)
          have hYd : Y < ord2 p := lt_of_lt_of_le hℓ.2 (by exact_mod_cast Nat.le_of_dvd hdpos hℓd)
          have hns := (mem_sdiff.1 hpo).2
          by_contra hcon
          push_neg at hcon
          exact hns (mem_filter.2 ⟨(mem_sdiff.1 hpo).1, hcon, hYd⟩)
        · exact (hgood p (hT hpt)).2.2.1.1
      have hpq : p ≠ q := by
        rintro rfl
        rcases mem_union.1 hp.1 with hpo | hpt
        · have h1 := (mem_filter.1 (mem_sdiff.1 hpo).1).2
          linarith [hqz]
        · exact hqT hpt
      have hz1 : (0 : ℝ) ≤ ord2 p := Nat.cast_nonneg _
      refine ⟨hpp, hp2, ?_, hp.2, hpq, hdense, hordM p hpP⟩
      exact hdense.le.trans (pow_le_pow_left₀ hz1 hpz 10)
    have htwo : ∀ p ∈ D, ((univ.filter (fun a : Cplx K M => hitC p t a ∧ hitC q t a)).card : ℝ)
        ≤ 4 * (M : ℝ) ^ K / (p * q) := by
      intro p hp
      obtain ⟨hpp, hp2, _, _, hpq, hpd, hpM⟩ := hDprop p hp
      have hc := card_cplx_eq_box K M (fun x => (∑ i, 2 ^ x i) % p = t p % p ∧ (∑ i, 2 ^ x i) % q = t q % q)
      have he : univ.filter (fun a : Cplx K M => hitC p t a ∧ hitC q t a)
          = univ.filter (fun a : Cplx K M => (fun x : Fin K → ℕ => (∑ i, 2 ^ x i) % p = t p % p ∧
              (∑ i, 2 ^ x i) % q = t q % q) (fun j => (a j).val)) := rfl
      rw [he, hc]
      exact h2p K (le_trans (le_max_left _ _) hK) p q hpp hqp hp2 hq2 hpq hpd (dense_of_good hqg) M hpM
        (hordM q (hGoodP hq)) t
    have hDsum : ∑ p ∈ D, (1 : ℝ) / p ≤ (bigPrimes Y q).card * W :=
      htouch Y (z ^ 10) q D (by linarith) hX (fun p hp => by
        obtain ⟨h1, h2, h3, h4, _⟩ := hDprop p hp; exact ⟨h1, h2, h3, h4⟩)
    have hMK : (0 : ℝ) < (M : ℝ) ^ K := by
      have : (0 : ℝ) < M := by exact_mod_cast hM0
      positivity
    have hqr : (0 : ℝ) < q := by exact_mod_cast hqp.pos
    have htsum : ∑ p ∈ D, ((univ.filter (fun a : Cplx K M => hitC p t a ∧ hitC q t a)).card : ℝ)
        ≤ (M : ℝ) ^ K * e q := by
      refine (sum_le_sum htwo).trans ?_
      have : ∑ p ∈ D, 4 * (M : ℝ) ^ K / (p * q) = 4 * (M : ℝ) ^ K / q * ∑ p ∈ D, (1 : ℝ) / p := by
        rw [mul_sum]; refine sum_congr rfl (fun p hp => ?_)
        have : (0 : ℝ) < p := by exact_mod_cast (hDprop p hp).1.pos
        field_simp
      rw [this]
      simp only [hedef]
      calc 4 * (M : ℝ) ^ K / q * ∑ p ∈ D, (1 : ℝ) / p ≤ 4 * (M : ℝ) ^ K / q * ((bigPrimes Y q).card * W) :=
            mul_le_mul_of_nonneg_left hDsum (by positivity)
        _ = (M : ℝ) ^ K * (4 / q * ((bigPrimes Y q).card * W)) := by ring
    simp only [hxdef]
    unfold probC cntC
    rw [hins]
    rw [div_le_iff₀ hMK]
    have : (1 - α q) * (((univ.filter (avoidC (K := K) (M := M) (Old' ∪ T) t)).card : ℝ) / (M : ℝ) ^ K)
        * (M : ℝ) ^ K = (1 - α q) * ((univ.filter (avoidC (K := K) (M := M) (Old' ∪ T) t)).card : ℝ) := by
      field_simp
    rw [add_mul, this]
    have := hst
    simp only [hαdef] at this ⊢
    linarith
  -- assemble
  have hit := iterate_upper Good x α e (fun q hq => by linarith [hα1 q hq]) (fun q hq => by linarith [hα0 q hq])
    (fun q hq => by
      have : (0 : ℝ) < q := by exact_mod_cast (hgood q hq).1.pos
      simp only [hedef]; positivity) hstep
  have hProd : 0 ≤ ∏ q ∈ Good, (1 - α q) := prod_nonneg (fun q hq => by linarith [hα1 q hq])
  calc headProb K P t ≤ x Good := hi
    _ ≤ (∏ q ∈ Good, (1 - α q)) * x ∅ + ∑ q ∈ Good, e q := hit
    _ ≤ (∏ q ∈ Good, (1 - α q)) * (headProb K Old t + ∑ p ∈ Sold, hitProb K p t) + ∑ q ∈ Good, e q := by
        gcongr

end HU

end E3
