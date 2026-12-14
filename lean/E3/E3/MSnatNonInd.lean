import E3.MSnatPieces
import E3.HeadNPE2
import E3.HUMertens

/-!
# Theorem 10.31 (MS♮): mass of the non-independent supports (`NonIndMass`, `GraphBadMass`)

* Edges: `∑_{p ~ q} 1/(pq) ≤ (1 + log H^η)^5 / Y`, elementary: group primes by their order
  (`∑_{ord_q 2 = d} 1/q ≤ (1 + log d)/d`), then by a common block prime `ℓ > Y`; no Brun–Titchmarsh.
* Supports containing an edge: `∑ p_S ≤ (∑_{edges} 1/(pq)) ∏_{q ∈ Q}(1 + 1/q)`.
* Bad primes: Rankin on `Y`-smooth parts with `T = √Z₁`, `σ = 1/log Y`.
* Mertens' upper bound: `E3.HU.mertensUpper_proof`.
-/

namespace E3.MS.NI

open Finset Real

/-! ### Reciprocal sums -/

theorem recip_le_orders (P : Finset ℕ) (z : ℝ) (hz : 1 ≤ z)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ 1 ≤ ord2 p ∧ (ord2 p : ℝ) ≤ z) :
    ∑ p ∈ P, (1 : ℝ) / p ≤ (1 + Real.log z) * ∑ d ∈ P.image ord2, (1 : ℝ) / d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ord2) (t := P.image ord2)
    (fun p hp => Finset.mem_image_of_mem _ hp), Finset.mul_sum]
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.1 hd
  have hd1 := (hP p0 hp0).2.2.1
  have h := E3.recip_ord_eq_le P (fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩) (ord2 p0) hd1
  have hdz := (hP p0 hp0).2.2.2
  have hd0 : (0 : ℝ) < ord2 p0 := by exact_mod_cast hd1
  have hlog : Real.log (ord2 p0) ≤ Real.log z := Real.log_le_log hd0 hdz
  calc _ ≤ (1 + Real.log (ord2 p0)) / (ord2 p0) := h
    _ = (1 + Real.log (ord2 p0)) * (1 / (ord2 p0)) := by rw [mul_one_div]
    _ ≤ (1 + Real.log z) * (1 / (ord2 p0)) := by
        apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)

theorem sum_inv_le_log (D : Finset ℕ) (z : ℝ) (hz : 1 ≤ z) (hD : ∀ d ∈ D, 1 ≤ d ∧ (d : ℝ) ≤ z) :
    ∑ d ∈ D, (1 : ℝ) / d ≤ 1 + Real.log z := by
  have h := E3.sum_inv_distinct_le D (fun d hd => (hD d hd).1)
  have hsub : D ⊆ Finset.Icc 1 ⌊z⌋₊ := fun d hd =>
    Finset.mem_Icc.2 ⟨(hD d hd).1, Nat.le_floor (hD d hd).2⟩
  have hcard : (D.card : ℝ) ≤ z := by
    have h1 := Finset.card_le_card hsub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact (by exact_mod_cast h1 : (D.card : ℝ) ≤ ⌊z⌋₊).trans (Nat.floor_le (by linarith))
  have hlz := Real.log_nonneg hz
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]; linarith
  · have : Real.log D.card ≤ Real.log z := Real.log_le_log (by exact_mod_cast h0) hcard
    linarith

theorem sum_inv_multiples (D : Finset ℕ) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (z : ℝ) (hz : 1 ≤ z)
    (hD : ∀ d ∈ D, ℓ ∣ d ∧ 1 ≤ d ∧ (d : ℝ) ≤ z) :
    ∑ d ∈ D, (1 : ℝ) / d ≤ (1 + Real.log z) / ℓ := by
  have hinj : Set.InjOn (fun d => d / ℓ) (D : Set ℕ) := by
    intro d hd d' hd' h
    simp only at h
    have h1 := Nat.div_mul_cancel (hD d hd).1
    have h2 := Nat.div_mul_cancel (hD d' hd').1
    rw [← h1, ← h2, h]
  have hpos : ∀ d ∈ D, 1 ≤ d / ℓ := fun d hd =>
    Nat.div_pos (Nat.le_of_dvd (by have := (hD d hd).2.1; omega) (hD d hd).1) (by omega)
  have hsum : ∑ d ∈ D, (1 : ℝ) / d = (1 / ℓ) * ∑ m ∈ D.image (fun d => d / ℓ), (1 : ℝ) / m := by
    rw [Finset.sum_image hinj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have h1 := Nat.div_mul_cancel (hD d hd).1
    have e : (d : ℝ) = ((d / ℓ : ℕ) : ℝ) * ℓ := by exact_mod_cast h1.symm
    have hm : (0 : ℝ) < ((d / ℓ : ℕ) : ℝ) := by exact_mod_cast hpos d hd
    have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
    rw [e]; field_simp
  have hM : ∀ m ∈ D.image (fun d => d / ℓ), 1 ≤ m ∧ (m : ℝ) ≤ z := by
    intro m hm
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hm
    exact ⟨hpos d hd, le_trans (by exact_mod_cast Nat.div_le_self d ℓ) (hD d hd).2.2⟩
  rw [hsum]
  have h := sum_inv_le_log _ z hz hM
  have hl : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  rw [div_eq_mul_one_div (1 + Real.log z), mul_comm (1 + Real.log z)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-! ### Supports containing an edge -/

theorem pS_nonneg (S : Finset ℕ) : 0 ≤ pS S := Finset.prod_nonneg fun q _ => by positivity

open Classical in
theorem edge_mass (H : ℕ) (Q : Finset ℕ) (A : Finset (Finset ℕ))
    (hA : ∀ S ∈ A, S ⊆ Q ∧ ∃ p ∈ S, ∃ q ∈ S, Edge H p q) :
    ∑ S ∈ A, pS S ≤ (∑ pq ∈ (Q ×ˢ Q).filter (fun pq => Edge H pq.1 pq.2), (1 : ℝ) / pq.1 * (1 / pq.2)) *
      ∏ r ∈ Q, (1 + 1 / (r : ℝ)) := by
  set E := (Q ×ˢ Q).filter (fun pq => Edge H pq.1 pq.2)
  set T := (Q.powerset ×ˢ E).filter (fun t => t.2.1 ∉ t.1 ∧ t.2.2 ∉ t.1)
  set g : Finset ℕ × (ℕ × ℕ) → Finset ℕ := fun t => insert t.2.1 (insert t.2.2 t.1)
  have hsub : A ⊆ T.image g := by
    intro S hS
    obtain ⟨hSQ, p, hp, q, hq, he⟩ := hA S hS
    refine Finset.mem_image.2 ⟨((S.erase p).erase q, (p, q)), ?_, ?_⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, ?_⟩, ?_, ?_⟩
      · exact Finset.mem_powerset.2 fun r hr => hSQ (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hr))
      · exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hSQ hp, hSQ hq⟩, he⟩
      · intro h; exact (Finset.mem_erase.1 (Finset.mem_of_mem_erase h)).1 rfl
      · intro h; exact (Finset.mem_erase.1 h).1 rfl
    · show insert p (insert q ((S.erase p).erase q)) = S
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨fun h => he.1 h.symm, hq⟩), Finset.insert_erase hp]
  have h1 : ∑ S ∈ A, pS S ≤ ∑ S ∈ T.image g, pS S :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun S _ _ => pS_nonneg S)
  have h2 : ∑ S ∈ T.image g, pS S ≤ ∑ t ∈ T, pS (g t) :=
    Finset.sum_image_le_of_nonneg (fun t _ => pS_nonneg _)
  have h3 : ∀ t ∈ T, pS (g t) = (1 / (t.2.1 : ℝ) * (1 / t.2.2)) * pS t.1 := by
    intro t ht
    obtain ⟨hmem, hp, hq⟩ := Finset.mem_filter.1 ht
    have he := (Finset.mem_filter.1 (Finset.mem_product.1 hmem).2).2
    have hpq : t.2.1 ∉ insert t.2.2 t.1 := by
      rw [Finset.mem_insert, not_or]; exact ⟨he.1, hp⟩
    simp only [g, pS]
    rw [Finset.prod_insert hpq, Finset.prod_insert hq]; ring
  have h4 : ∑ t ∈ T, pS (g t) ≤ ∑ t ∈ Q.powerset ×ˢ E, (1 / (t.2.1 : ℝ) * (1 / t.2.2)) * pS t.1 := by
    rw [Finset.sum_congr rfl h3]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun t _ _ => mul_nonneg (by positivity) (pS_nonneg _))
  have h5 : ∑ t ∈ Q.powerset ×ˢ E, (1 / (t.2.1 : ℝ) * (1 / t.2.2)) * pS t.1 =
      (∑ pq ∈ E, (1 : ℝ) / pq.1 * (1 / pq.2)) * ∏ r ∈ Q, (1 + 1 / (r : ℝ)) := by
    rw [Finset.prod_one_add, Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.sum_mul]; rfl
  linarith

/-! ### The edge sum -/

open Classical in
theorem edge_sum_le (H : ℕ) (Q : Finset ℕ) (z : ℝ) (hz : 1 ≤ z) (hY : 0 < Ycut H)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ 1 ≤ ord2 q ∧ (ord2 q : ℝ) ≤ z) :
    ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => Edge H pq.1 pq.2), (1 : ℝ) / pq.1 * (1 / pq.2) ≤
      (1 + Real.log z) ^ 5 / Ycut H := by
  set B := 1 + Real.log z
  have hB1 : 1 ≤ B := by have := Real.log_nonneg hz; simp only [B]; linarith
  set E := (Q ×ˢ Q).filter (fun pq => Edge H pq.1 pq.2)
  set Ls := Q.biUnion (fun q => Ival (Ycut H) q)
  set Qℓ : ℕ → Finset ℕ := fun ℓ => Q.filter (fun q => ℓ ∈ Ival (Ycut H) q)
  set f : ℕ × ℕ → ℝ := fun pq => (1 : ℝ) / pq.1 * (1 / pq.2)
  have hf0 : ∀ pq, 0 ≤ f pq := fun pq => by positivity
  have hmemI : ∀ q ℓ, ℓ ∈ Ival (Ycut H) q → ℓ.Prime ∧ ℓ ∣ ord2 q ∧ Ycut H < ℓ := by
    intro q ℓ h
    simp only [Ival, Finset.mem_filter, Nat.mem_primeFactors] at h
    exact ⟨h.1.1, h.1.2.1, h.2⟩
  -- step a
  have ha : ∑ pq ∈ E, f pq ≤ ∑ ℓ ∈ Ls, ∑ pq ∈ Qℓ ℓ ×ˢ Qℓ ℓ, f pq := by
    have hstep : ∀ pq ∈ E, f pq ≤ ∑ ℓ ∈ Ls,
        (if ℓ ∈ Ival (Ycut H) pq.1 ∧ ℓ ∈ Ival (Ycut H) pq.2 then f pq else 0) := by
      intro pq hpq
      obtain ⟨hmem, he⟩ := Finset.mem_filter.1 hpq
      obtain ⟨ℓ, h1, h2⟩ := Finset.not_disjoint_iff.1 he.2
      have hℓ : ℓ ∈ Ls := Finset.mem_biUnion.2 ⟨pq.1, (Finset.mem_product.1 hmem).1, h1⟩
      have := Finset.single_le_sum (f := fun ℓ =>
        (if ℓ ∈ Ival (Ycut H) pq.1 ∧ ℓ ∈ Ival (Ycut H) pq.2 then f pq else 0))
        (fun ℓ _ => by split_ifs <;> first | exact hf0 pq | exact le_rfl) hℓ
      simp only [h1, h2, and_self, if_true] at this
      exact this
    refine (Finset.sum_le_sum hstep).trans ?_
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro ℓ _
    rw [← Finset.sum_filter]
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun pq _ _ => hf0 pq)
    intro pq hpq
    obtain ⟨hmem, h1, h2⟩ := Finset.mem_filter.1 hpq
    obtain ⟨hp, hq⟩ := Finset.mem_product.1 (Finset.mem_filter.1 hmem).1
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨hp, h1⟩, Finset.mem_filter.2 ⟨hq, h2⟩⟩
  -- step b, c
  have hc : ∀ ℓ ∈ Ls, ∑ pq ∈ Qℓ ℓ ×ˢ Qℓ ℓ, f pq ≤ B ^ 4 * (1 / (ℓ : ℝ) ^ 2) := by
    intro ℓ hℓ
    obtain ⟨q0, hq0, hℓq0⟩ := Finset.mem_biUnion.1 hℓ
    have hℓp := (hmemI q0 ℓ hℓq0).1
    have hℓ1 : 1 ≤ ℓ := hℓp.one_lt.le
    have hb : ∑ pq ∈ Qℓ ℓ ×ˢ Qℓ ℓ, f pq = (∑ q ∈ Qℓ ℓ, (1 : ℝ) / q) ^ 2 := by
      rw [Finset.sum_product, sq, Finset.sum_mul_sum]
    rw [hb]
    have hs : ∑ q ∈ Qℓ ℓ, (1 : ℝ) / q ≤ B * (B / ℓ) := by
      refine (recip_le_orders (Qℓ ℓ) z hz (fun q hq => hQ q (Finset.mem_filter.1 hq).1)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      apply sum_inv_multiples _ ℓ hℓ1 z hz
      intro d hd
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd
      obtain ⟨hqQ, hℓq⟩ := Finset.mem_filter.1 hq
      exact ⟨(hmemI q ℓ hℓq).2.1, (hQ q hqQ).2.2.1, (hQ q hqQ).2.2.2⟩
    have hs0 : 0 ≤ ∑ q ∈ Qℓ ℓ, (1 : ℝ) / q := Finset.sum_nonneg fun q _ => by positivity
    calc (∑ q ∈ Qℓ ℓ, (1 : ℝ) / q) ^ 2 ≤ (B * (B / ℓ)) ^ 2 := pow_le_pow_left₀ hs0 hs 2
      _ = B ^ 4 * (1 / (ℓ : ℝ) ^ 2) := by ring
  -- step d
  have hd : ∑ ℓ ∈ Ls, B ^ 4 * (1 / (ℓ : ℝ) ^ 2) ≤ B ^ 4 * (B / Ycut H) := by
    rw [← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : ∀ ℓ ∈ Ls, 1 / (ℓ : ℝ) ^ 2 ≤ (1 / Ycut H) * (1 / ℓ) := by
      intro ℓ hℓ
      obtain ⟨q0, _, hℓq0⟩ := Finset.mem_biUnion.1 hℓ
      have hYl := (hmemI q0 ℓ hℓq0).2.2
      have hl0 : (0 : ℝ) < ℓ := by linarith
      rw [one_div_mul_one_div, sq]
      exact one_div_le_one_div_of_le (mul_pos hY hl0) (mul_le_mul_of_nonneg_right hYl.le hl0.le)
    have h2 : ∑ ℓ ∈ Ls, (1 : ℝ) / ℓ ≤ B := by
      apply sum_inv_le_log _ z hz
      intro ℓ hℓ
      obtain ⟨q0, hq0, hℓq0⟩ := Finset.mem_biUnion.1 hℓ
      obtain ⟨hp, hdvd, _⟩ := hmemI q0 ℓ hℓq0
      refine ⟨hp.one_lt.le, le_trans ?_ (hQ q0 hq0).2.2.2⟩
      exact_mod_cast Nat.le_of_dvd (by have := (hQ q0 hq0).2.2.1; omega) hdvd
    calc ∑ ℓ ∈ Ls, 1 / (ℓ : ℝ) ^ 2 ≤ ∑ ℓ ∈ Ls, (1 / Ycut H) * (1 / ℓ) := Finset.sum_le_sum h1
      _ = (1 / Ycut H) * ∑ ℓ ∈ Ls, (1 : ℝ) / ℓ := by rw [Finset.mul_sum]
      _ ≤ (1 / Ycut H) * B := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = B / Ycut H := by ring
  calc ∑ pq ∈ E, f pq ≤ ∑ ℓ ∈ Ls, ∑ pq ∈ Qℓ ℓ ×ˢ Qℓ ℓ, f pq := ha
    _ ≤ ∑ ℓ ∈ Ls, B ^ 4 * (1 / (ℓ : ℝ) ^ 2) := Finset.sum_le_sum hc
    _ ≤ B ^ 4 * (B / Ycut H) := hd
    _ = B ^ 5 / Ycut H := by ring

/-! ### Bad primes -/

open Classical in
theorem bad_sum_le (c' η b : ℝ) (H : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, IsMid c' η b H q)
    (z : ℝ) (hz : 1 ≤ z) (hzH : (H : ℝ) ^ η ≤ z) (hZ : 1 ≤ Z1 c' H) (hY1 : 1 < Ycut H)
    (hlogY : 10 ≤ Real.log (Ycut H)) (B' : ℝ)
    (hMU : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Ycut H) →
      ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log (Ycut H)) + B') :
    ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q ≤
      (1 + Real.log z) ^ 2 * (Real.sqrt (Z1 c' H) ^ (-(1 / Real.log (Ycut H))) *
        Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log (Ycut H)) + B'))) := by
  set Y := Ycut H
  set Qb := Q.filter (fun q => ¬ IsGood H q)
  set σ := 1 / Real.log Y
  set T := Real.sqrt (Z1 c' H)
  have hlz := Real.log_nonneg hz
  have hQb : ∀ q ∈ Qb, q.Prime ∧ q ≠ 2 ∧ 1 ≤ ord2 q ∧ (ord2 q : ℝ) ≤ z := by
    intro q hq
    obtain ⟨hp, hp2, hZq, hqH, _⟩ := hQ q (Finset.mem_filter.1 hq).1
    refine ⟨hp, hp2, ?_, hqH.le.trans hzH⟩
    have : (1 : ℝ) < ord2 q := lt_of_le_of_lt hZ hZq
    exact_mod_cast this.le
  have h1 := recip_le_orders Qb z hz hQb
  set Db := Qb.image ord2
  have h2 := E3.sum_recip_split Y z Db (fun d hd => by
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd
    exact ⟨(hQb q hq).2.2.1, (hQb q hq).2.2.2⟩) hz
  have hσ0 : 0 < σ := by simp only [σ]; positivity
  have hσ1 : σ < 1 := by
    simp only [σ]; rw [div_lt_one (by linarith)]; linarith
  have hT1 : 1 ≤ T := by simp only [T]; rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have h3 := E3.rankin_tail ⌊Y⌋₊ σ T hσ0 hσ1 hT1 (Db.image (E3.smoothPart Y)) (by
    intro s hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hd
    obtain ⟨hqQ, hbad⟩ := Finset.mem_filter.1 hq
    obtain ⟨-, -, hZq, -, -⟩ := hQ q hqQ
    have hd1 := (hQb q hq).2.2.1
    have hsr := E3.smooth_mul_rough Y (ord2 q) (by omega)
    set sp := E3.smoothPart Y (ord2 q)
    set r := E3.roughPart Y (ord2 q)
    have hr : (r : ℝ) < Real.sqrt (ord2 q) := lt_of_not_ge hbad
    have hd0 : (0 : ℝ) < ord2 q := by exact_mod_cast hd1
    have hsrR : (sp : ℝ) * r = ord2 q := by exact_mod_cast hsr
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h | h
      · rw [h, mul_zero] at hsr; omega
      · exact h
    have hsq : 0 < Real.sqrt (ord2 q) := Real.sqrt_pos.2 hd0
    have hss : Real.sqrt (ord2 q) * Real.sqrt (ord2 q) = ord2 q := Real.mul_self_sqrt hd0.le
    have hsp : Real.sqrt (ord2 q) < sp := by
      by_contra hcon
      push_neg at hcon
      have hsp0 : (0 : ℝ) ≤ sp := Nat.cast_nonneg _
      have : (sp : ℝ) * r < Real.sqrt (ord2 q) * Real.sqrt (ord2 q) := by
        calc (sp : ℝ) * r ≤ Real.sqrt (ord2 q) * r := mul_le_mul_of_nonneg_right hcon (Nat.cast_nonneg _)
          _ < Real.sqrt (ord2 q) * Real.sqrt (ord2 q) := mul_lt_mul_of_pos_left hr hsq
      linarith
    refine ⟨?_, E3.smoothPart_smooth Y (by linarith) (ord2 q), ?_⟩
    · have : (0 : ℝ) < sp := lt_trans hsq hsp
      exact_mod_cast this
    · calc T = Real.sqrt (Z1 c' H) := rfl
        _ < Real.sqrt (ord2 q) := Real.sqrt_lt_sqrt (by linarith) hZq
        _ < sp := hsp)
  have h4 := E3.euler_prod_le Y σ hY1 hlogY rfl B' hMU
  have hs0 : 0 ≤ ∑ s ∈ Db.image (E3.smoothPart Y), (1 : ℝ) / s := Finset.sum_nonneg fun s _ => by positivity
  have hd0 : 0 ≤ ∑ d ∈ Db, (1 : ℝ) / d := Finset.sum_nonneg fun d _ => by positivity
  have hTσ : 0 ≤ T ^ (-σ) := by positivity
  calc ∑ q ∈ Qb, (1 : ℝ) / q ≤ (1 + Real.log z) * ∑ d ∈ Db, (1 : ℝ) / d := h1
    _ ≤ (1 + Real.log z) * ((∑ s ∈ Db.image (E3.smoothPart Y), (1 : ℝ) / s) * (1 + Real.log z)) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
    _ = (1 + Real.log z) ^ 2 * ∑ s ∈ Db.image (E3.smoothPart Y), (1 : ℝ) / s := by ring
    _ ≤ (1 + Real.log z) ^ 2 * (T ^ (-σ) *
          ∏ ℓ ∈ (Finset.range (⌊Y⌋₊ + 1)).filter Nat.Prime, (1 - (ℓ : ℝ) ^ (σ - 1))⁻¹) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ ≤ (1 + Real.log z) ^ 2 * (T ^ (-σ) *
          Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log Y) + B'))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left h4 hTσ

/-! ### Numerics -/

theorem eventually_big (c' K₁ K₂ : ℝ) (hc : 0 < c') (hK₁ : 0 ≤ K₁) (hK₂ : 0 < K₂) :
    ∃ L₀ : ℝ, 3 ≤ L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
      K₁ ≤ L ^ 2 ∧ K₂ * L ^ 21 ≤ Real.exp (L ^ c' / (40 * Real.log L)) := by
  set A₀ := |Real.log K₂|
  set u₀ := max 1 ((240 * A₀ + 5040) / c' ^ 3)
  refine ⟨max (max 3 (Real.sqrt K₁ + 1)) (Real.exp u₀), le_trans (le_max_left _ _) (le_max_left _ _),
    fun L hL => ?_⟩
  have hL3 : 3 ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLs : Real.sqrt K₁ + 1 ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hLe : Real.exp u₀ ≤ L := le_trans (le_max_right _ _) hL
  have hL0 : 0 < L := by linarith
  constructor
  · have h := Real.sq_sqrt hK₁
    have h0 := Real.sqrt_nonneg K₁
    nlinarith
  · set u := Real.log L
    have hu : u₀ ≤ u := by rw [Real.le_log_iff_exp_le hL0]; exact hLe
    have hu1 : 1 ≤ u := le_trans (le_max_left _ _) hu
    have hu2 : (240 * A₀ + 5040) / c' ^ 3 ≤ u := le_trans (le_max_right _ _) hu
    have hLc : L ^ c' = Real.exp (c' * u) := by rw [Real.rpow_def_of_pos hL0, mul_comm]
    have hexp3 : (c' * u) ^ 3 / 6 ≤ Real.exp (c' * u) := by
      have := Real.pow_div_factorial_le_exp (c' * u) (by positivity) 3
      simpa [Nat.factorial] using this
    have hkey : Real.log K₂ + 21 * u ≤ L ^ c' / (40 * u) := by
      rw [le_div_iff₀ (by positivity), hLc]
      have hA : Real.log K₂ ≤ A₀ := le_abs_self _
      have hA0 : 0 ≤ A₀ := abs_nonneg _
      have hc3 : 0 < c' ^ 3 := by positivity
      have h1 : 240 * A₀ + 5040 ≤ c' ^ 3 * u := by rw [div_le_iff₀ hc3] at hu2; linarith
      have h2 : (Real.log K₂ + 21 * u) * (40 * u) ≤ 40 * u * A₀ + 840 * u ^ 2 := by
        have := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 40 * u)
        nlinarith
      have h3a : 240 * u * A₀ + 5040 * u ^ 2 ≤ (240 * A₀ + 5040) * u ^ 2 := by
        have : u * A₀ ≤ u ^ 2 * A₀ := by
          apply mul_le_mul_of_nonneg_right _ hA0; nlinarith
        nlinarith
      have h3b : (240 * A₀ + 5040) * u ^ 2 ≤ c' ^ 3 * u * u ^ 2 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have e : (c' * u) ^ 3 = c' ^ 3 * u * u ^ 2 := by ring
      nlinarith
    have hexp := Real.exp_le_exp.2 hkey
    rw [Real.exp_add, Real.exp_log hK₂] at hexp
    have h21 : Real.exp (21 * u) = L ^ 21 := by
      rw [show (21 : ℝ) * u = ((21 : ℕ) : ℝ) * Real.log L by push_cast; ring, Real.exp_nat_mul,
        Real.exp_log hL0]
    rw [h21] at hexp
    exact hexp

/-! ### Main bounds -/

theorem sqrt_exp (x : ℝ) : Real.sqrt (Real.exp x) = Real.exp (x / 2) := by
  have h : Real.exp x = Real.exp (x / 2) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h, Real.sqrt_sq (Real.exp_pos _).le]

open Classical in
theorem main_bounds (c' b η : ℝ) (hc : 0 < c') (hb : 2 < b) (hη : 0 < η) (hη1 : η < 1) :
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
      (∀ A : Finset (Finset ℕ), (∀ S ∈ A, S ⊆ Q ∧ ∃ p ∈ S, ∃ q ∈ S, Edge H p q) →
        ∑ S ∈ A, pS S ≤ Real.log H ^ (-12 : ℝ) / 2) ∧
      (∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q) ≤ Real.log H ^ (-12 : ℝ) / 2 := by
  obtain ⟨B', hB', hMU⟩ := E3.HU.mertensUpper_proof
  set K₁ := 64 * (η * b) * Real.exp B'
  set K₂ := 8 * 20 ^ 7 * Real.exp (5 / 2 * Real.exp 1 * B')
  have hK₂ : 0 < K₂ := by positivity
  obtain ⟨L₀, hL₀3, hL₀⟩ := eventually_big c' K₁ K₂ hc (by positivity) hK₂
  set L₁ := max L₀ (2 / (η * b))
  have hηb : 0 < η * b := by nlinarith
  refine ⟨Real.exp L₁, fun H hH Q hQ => ?_⟩
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hH
  set L := Real.log H
  have hL1 : L₁ ≤ L := by rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hLL0 : L₀ ≤ L := le_trans (le_max_left _ _) hL1
  have hL3 : 3 ≤ L := le_trans hL₀3 hLL0
  have hL0 : 0 < L := by linarith
  have hLηb : 2 ≤ η * b * L := by
    have h : 2 / (η * b) ≤ L := le_trans (le_max_right _ _) hL1
    calc (2 : ℝ) = (2 / (η * b)) * (η * b) := by field_simp
      _ ≤ L * (η * b) := mul_le_mul_of_nonneg_right h hηb.le
      _ = η * b * L := by ring
  obtain ⟨hK₁L, hK₂L⟩ := hL₀ L hLL0
  have hH1 : (1 : ℝ) ≤ H := by
    have : Real.exp 0 ≤ Real.exp L₁ := Real.exp_le_exp.2 (by
      have := le_max_left L₀ (2 / (η * b)); linarith)
    rw [Real.exp_zero] at this; linarith
  have hneg12 : L ^ (-12 : ℝ) = 1 / L ^ 12 := by
    rw [Real.rpow_neg hL0.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
  set z := (H : ℝ) ^ η
  have hz1 : 1 ≤ z := Real.one_le_rpow hH1 hη.le
  have hlogz : Real.log z = η * L := by simp only [z]; rw [Real.log_rpow hHpos]
  have hBz : 1 + Real.log z ≤ 2 * L := by rw [hlogz]; nlinarith
  have hBz0 : 0 ≤ 1 + Real.log z := by rw [hlogz]; positivity
  have hYdef : Ycut H = L ^ 20 := by
    simp only [Ycut]; rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hYpos : 0 < Ycut H := by rw [hYdef]; positivity
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  have hlogY : Real.log (Ycut H) = 20 * Real.log L := by
    rw [hYdef, Real.log_pow]; push_cast; ring
  have hY3 : 3 ≤ Ycut H := by
    rw [hYdef]
    calc (3 : ℝ) ≤ 3 ^ 20 := by norm_num
      _ ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL3 20
  have hZ1 : 1 ≤ Z1 c' H := Real.one_le_exp (by positivity)
  have hQ' : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ 1 ≤ ord2 q ∧ (ord2 q : ℝ) ≤ z := by
    intro q hq
    obtain ⟨hp, hp2, hZq, hqH, _⟩ := hQ q hq
    refine ⟨hp, hp2, ?_, hqH.le⟩
    have : (1 : ℝ) < ord2 q := lt_of_le_of_lt hZ1 hZq
    exact_mod_cast this.le
  constructor
  · intro A hA
    have h1 := edge_mass H Q A hA
    have h2 := edge_sum_le H Q z hz1 hYpos hQ'
    have hX : ∀ q ∈ Q, q.Prime ∧ (q : ℝ) ≤ (H : ℝ) ^ (η * b) := by
      intro q hq
      obtain ⟨hp, -, -, hqH, hqb⟩ := hQ q hq
      refine ⟨hp, ?_⟩
      calc (q : ℝ) ≤ (ord2 q : ℝ) ^ b := hqb.le
        _ ≤ z ^ b := Real.rpow_le_rpow (Nat.cast_nonneg _) hqH.le (by linarith)
        _ = (H : ℝ) ^ (η * b) := by simp only [z]; rw [← Real.rpow_mul hHpos.le]
    have hX3 : 3 ≤ (H : ℝ) ^ (η * b) := by
      rw [Real.rpow_def_of_pos hHpos]
      have := Real.add_one_le_exp (Real.log H * (η * b))
      have : 2 ≤ Real.log H * (η * b) := by simp only [L] at hLηb; linarith
      linarith
    have hsumQ := hMU ((H : ℝ) ^ (η * b)) Q hX3 hX
    have hloglogX : Real.log (Real.log ((H : ℝ) ^ (η * b))) = Real.log (η * b * L) := by
      rw [Real.log_rpow hHpos]; try ring_nf
    have hprod : ∏ r ∈ Q, (1 + 1 / (r : ℝ)) ≤ η * b * L * Real.exp B' := by
      calc ∏ r ∈ Q, (1 + 1 / (r : ℝ)) ≤ ∏ r ∈ Q, Real.exp (1 / (r : ℝ)) :=
            Finset.prod_le_prod₀ (fun r _ => by positivity)
              (fun r _ => by linarith [Real.add_one_le_exp (1 / (r : ℝ))])
        _ = Real.exp (∑ r ∈ Q, 1 / (r : ℝ)) := (Real.exp_sum _ _).symm
        _ ≤ Real.exp (Real.log (η * b * L) + B') := Real.exp_le_exp.2 (by rw [← hloglogX]; exact hsumQ)
        _ = η * b * L * Real.exp B' := by rw [Real.exp_add, Real.exp_log (by positivity)]
    have hE0 : 0 ≤ ∑ pq ∈ (Q ×ˢ Q).filter (fun pq => Edge H pq.1 pq.2), (1 : ℝ) / pq.1 * (1 / pq.2) :=
      Finset.sum_nonneg fun pq _ => by positivity
    have hP0 : 0 ≤ ∏ r ∈ Q, (1 + 1 / (r : ℝ)) := Finset.prod_nonneg fun r _ => by positivity
    calc ∑ S ∈ A, pS S ≤ _ := h1
      _ ≤ ((1 + Real.log z) ^ 5 / Ycut H) * (η * b * L * Real.exp B') :=
          mul_le_mul h2 hprod hP0 (by positivity)
      _ ≤ ((2 * L) ^ 5 / L ^ 20) * (η * b * L * Real.exp B') := by
          rw [hYdef]
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_right (pow_le_pow_left₀ hBz0 hBz 5) (by positivity)
      _ = K₁ / (2 * L ^ 14) := by simp only [K₁]; field_simp; try ring
      _ ≤ L ^ 2 / (2 * L ^ 14) := div_le_div_of_nonneg_right hK₁L (by positivity)
      _ = L ^ (-12 : ℝ) / 2 := by rw [hneg12]; field_simp; try ring
  · have hMU' : ∀ (S : Finset ℕ), (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ Ycut H) →
        ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log (Ycut H)) + B' := fun S hS => hMU (Ycut H) S hY3 hS
    have hb' := bad_sum_le c' η b H Q hQ z hz1 le_rfl hZ1 (by linarith) (by rw [hlogY]; linarith) B' hMU'
    set E := L ^ c' / (40 * Real.log L)
    have hT : Real.sqrt (Z1 c' H) ^ (-(1 / Real.log (Ycut H))) = Real.exp (-E) := by
      simp only [Z1, E]
      rw [sqrt_exp, ← Real.exp_mul, hlogY]
      congr 1; field_simp; try ring
    have he7 : (5 / 2 : ℝ) * Real.exp 1 ≤ 7 := by have := Real.exp_one_lt_d9; linarith
    have hl20 : 0 ≤ Real.log (20 * Real.log L) := Real.log_nonneg (by linarith)
    have hl20' : Real.log (20 * Real.log L) ≤ Real.log (20 * L) :=
      Real.log_le_log (by positivity) (by
        have := Real.log_le_sub_one_of_pos hL0; linarith)
    have hEu : Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log (Ycut H)) + B')) ≤
        Real.exp (5 / 2 * Real.exp 1 * B') * (20 * L) ^ 7 := by
      rw [hlogY, mul_add, Real.exp_add, mul_comm]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have h7 : (20 * L) ^ 7 = Real.exp (((7 : ℕ) : ℝ) * Real.log (20 * L)) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rw [h7]
      apply Real.exp_le_exp.2
      push_cast
      nlinarith [Real.exp_pos 1]
    have hexpE : Real.exp (-E) = 1 / Real.exp E := by rw [Real.exp_neg, one_div]
    calc ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q
        ≤ (1 + Real.log z) ^ 2 * (Real.exp (-E) *
            Real.exp (5 / 2 * Real.exp 1 * (Real.log (Real.log (Ycut H)) + B'))) := by rw [← hT]; exact hb'
      _ ≤ (2 * L) ^ 2 * (Real.exp (-E) * (Real.exp (5 / 2 * Real.exp 1 * B') * (20 * L) ^ 7)) := by
          apply mul_le_mul (pow_le_pow_left₀ hBz0 hBz 2) _ (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hEu (Real.exp_pos _).le
      _ = (2 * L) ^ 2 * Real.exp (5 / 2 * Real.exp 1 * B') * (20 * L) ^ 7 / Real.exp E := by
          rw [hexpE]; ring
      _ ≤ (2 * L) ^ 2 * Real.exp (5 / 2 * Real.exp 1 * B') * (20 * L) ^ 7 / (K₂ * L ^ 21) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hK₂L
      _ = L ^ (-12 : ℝ) / 2 := by
          rw [hneg12]; simp only [K₂]; field_simp; try ring

open Classical in
/-- **`NonIndMass`** (E3's statement, verbatim; no named inputs). -/
theorem nonIndMass : NonIndMass := by
  intro c' b η hc _ hb hη hη1
  obtain ⟨H₀, hH₀⟩ := main_bounds c' b η hc hb hη hη1
  refine ⟨max H₀ (Real.exp 3), fun H hH Q hQ => ?_⟩
  obtain ⟨hE, hB⟩ := hH₀ H (le_trans (le_max_left _ _) hH) Q hQ
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) (le_trans (le_max_right _ _) hH)
  have hL3 : 3 ≤ Real.log H := by
    rw [Real.le_log_iff_exp_le hHpos]; exact le_trans (le_max_right _ _) hH
  have hsplit : ∑ S ∈ Q.powerset.filter (fun S => CorrSupp H Q S ∨ BadSupp H Q S), pS S ≤
      ∑ S ∈ Q.powerset.filter (fun S => CorrSupp H Q S), pS S +
        ∑ S ∈ Q.powerset.filter (fun S => BadSupp H Q S), pS S := by
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro S _
    have := pS_nonneg S
    by_cases hA : CorrSupp H Q S <;> by_cases hB : BadSupp H Q S <;> simp [hA, hB] <;> linarith
  have hcorr : ∑ S ∈ Q.powerset.filter (fun S => CorrSupp H Q S), pS S ≤ Real.log H ^ (-12 : ℝ) / 2 := by
    apply hE
    intro S hS
    obtain ⟨-, S', p, q, ⟨hS'Q, -, -⟩, hp, hq, -, -, -, -, he, -, rfl⟩ := Finset.mem_filter.1 hS
    refine ⟨?_, p, Finset.mem_insert_self _ _, q, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), he⟩
    intro r hr
    rw [Finset.mem_insert, Finset.mem_insert] at hr
    rcases hr with rfl | rfl | hr
    · exact hp
    · exact hq
    · exact hS'Q hr
  have hbad : ∑ S ∈ Q.powerset.filter (fun S => BadSupp H Q S), pS S =
      ∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q := by
    have e : Q.powerset.filter (fun S => BadSupp H Q S) =
        (Q.filter (fun q => ¬ IsGood H q)).image (fun q => ({q} : Finset ℕ)) := by
      ext S
      rw [Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
      constructor
      · rintro ⟨-, hbad⟩
        unfold BadSupp at hbad
        obtain ⟨q, hq, hg, rfl⟩ := hbad
        exact ⟨q, Finset.mem_filter.2 ⟨hq, hg⟩, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        obtain ⟨hq, hg⟩ := Finset.mem_filter.1 hq
        exact ⟨Finset.singleton_subset_iff.2 hq, by unfold BadSupp; exact ⟨q, hq, hg, rfl⟩⟩
    rw [e, Finset.sum_image (fun q _ q' _ h => Finset.singleton_injective h)]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp [pS]
  have hL0 : 0 < Real.log H := by linarith
  have h1210 : Real.log H ^ (-12 : ℝ) ≤ Real.log H ^ (-10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  rw [hbad] at hsplit
  linarith

open Classical in
/-- E3's `GraphBadMass`, stated verbatim (the body of the `Prop`). -/
theorem graphBadMass_body : ∀ c' b η : ℝ, 0 < c' → c' < 1 / 3 → 2 < b → 0 < η → η < 1 →
    ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H → ∀ Q : Finset ℕ, (∀ q ∈ Q, IsMid c' η b H q) →
      (∑ S ∈ Q.powerset.filter (fun S => (∀ q ∈ S, IsGood H q) ∧ ¬ Indep H S), pS S) ≤
          Real.log H ^ (-12 : ℝ) ∧
        (∑ q ∈ Q.filter (fun q => ¬ IsGood H q), (1 : ℝ) / q) ≤ Real.log H ^ (-12 : ℝ) := by
  intro c' b η hc _ hb hη hη1
  obtain ⟨H₀, hH₀⟩ := main_bounds c' b η hc hb hη hη1
  refine ⟨max H₀ 2, fun H hH Q hQ => ?_⟩
  obtain ⟨hE, hB⟩ := hH₀ H (le_trans (le_max_left _ _) hH) Q hQ
  have h0 : 0 ≤ Real.log H ^ (-12 : ℝ) := Real.rpow_nonneg (Real.log_nonneg (by
    have := le_trans (le_max_right _ _) hH; linarith)) _
  constructor
  · have := hE (Q.powerset.filter (fun S => (∀ q ∈ S, IsGood H q) ∧ ¬ Indep H S)) (by
      intro S hS
      obtain ⟨hSQ, -, hni⟩ := Finset.mem_filter.1 hS
      refine ⟨Finset.mem_powerset.1 hSQ, ?_⟩
      unfold Indep at hni
      push_neg at hni
      exact hni)
    linarith
  · linarith

/-- `NonIndMass` in the form `Erdos10.BrunTitchmarsh → NonIndMass` (the hypothesis is unused). -/
theorem nonIndMass_of_BT (_ : Erdos10.BrunTitchmarsh) : NonIndMass := nonIndMass

end E3.MS.NI
