import E3.Tail

/-!
# Four-term concentration for primes `p > H^4` with `ord_p(2) ≥ H` (paper v26, Thm 10.32 proof)

Named input: Rudnev's point–plane incidence theorem (`RudnevPointPlane`). From it:
* `energy_le`: the set `S = {2^j mod p : j < E}` (with `ord_p 2 ≥ E`) has additive energy
  `E⁺(S) ≤ C' E^{5/2}` when `|T|E² ≤ c p²`;
* `card_box_hit_le_rudnev`: for `K ≥ 4`, at most `C' E^{K-3/2}` tuples of `[0,E)^K` hit `p`.
-/

namespace E3

open Finset

/-- Points of `𝔽_p^3`. -/
abbrev Pt (p : ℕ) := ZMod p × ZMod p × ZMod p

/-- A plane `aX + bY + Z = d` is encoded by `(a, b, d)`. -/
def onPlane {p : ℕ} (x : Pt p) (π : Pt p) : Prop := π.1 * x.1 + π.2.1 * x.2.1 + x.2.2 = π.2.2

instance {p : ℕ} (x π : Pt p) : Decidable (onPlane x π) := by unfold onPlane; infer_instance

/-- The line `{x₀ + s·v : s ∈ 𝔽_p}` (with `v ≠ 0`) lies in the plane `π`. -/
def lineInPlane {p : ℕ} (x₀ v : Pt p) (π : Pt p) : Prop :=
  π.1 * v.1 + π.2.1 * v.2.1 + v.2.2 = 0 ∧ onPlane x₀ π

instance {p : ℕ} (x₀ v π : Pt p) : Decidable (lineInPlane x₀ v π) := by
  unfold lineInPlane; infer_instance

/-- **Rudnev's point–plane incidence theorem** (M. Rudnev, *On the number of incidences between
points and planes in three dimensions*, Combinatorica 38 (2018); arXiv:1407.0426, Theorem 3):
"Let `P, Π` be sets of points and planes, of cardinalities respectively `m` and `n` in `ℙ^3`.
Suppose `m ≥ n` and, if `𝔽` has positive characteristic `p`, then `p ≠ 2` and `n = O(p²)`. Let `k`
be the maximum number of collinear planes. Then `|I(P,Π)| = O(m√n + km)`."

Stated here for `𝔽 = 𝔽_p`, points in the affine chart and planes of the form `aX + bY + Z = d`
(a subfamily of the planes of `ℙ^3`, so this is a special case of Theorem 3): there are absolute
constants `c > 0` (the constant in `n = O(p²)`) and `C` (the constant in `O(·)`) such that, if
`|Π| ≤ |P|`, `|Π| ≤ c p²` and every line lies in at most `k` planes of `Π`, then the number of
incidences is at most `C(|P|√|Π| + k|P|)`. -/
def RudnevPointPlane : Prop :=
  ∃ c C : ℝ, 0 < c ∧ ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P Pl : Finset (Pt p)) (k : ℕ),
    Pl.card ≤ P.card → (Pl.card : ℝ) ≤ c * (p : ℝ) ^ 2 →
    (∀ x₀ v : Pt p, v ≠ 0 → (Pl.filter (lineInPlane x₀ v)).card ≤ k) →
    (((P ×ˢ Pl).filter (fun xπ => onPlane xπ.1 xπ.2)).card : ℝ)
      ≤ C * ((P.card : ℝ) * Real.sqrt Pl.card + k * P.card)

/-- `S = {2^j : j < E}` in `𝔽_p`. -/
def powSet (p E : ℕ) : Finset (ZMod p) := (range E).image (fun j => (2 : ZMod p) ^ j)

/-- Additive energy `#{(s₁,s₂,s₃,s₄) ∈ S⁴ : s₁ + s₂ = s₃ + s₄}`. -/
def energy {p : ℕ} (S : Finset (ZMod p)) : ℕ :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun s => s.1.1 + s.1.2 = s.2.1 + s.2.2)).card

lemma two_ne_zero_zmod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this)

lemma mem_powSet {p E : ℕ} {x : ZMod p} : x ∈ powSet p E ↔ ∃ j < E, (2 : ZMod p) ^ j = x := by
  simp [powSet]

lemma card_powSet {p E : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hE : E ≤ ord2 p) :
    (powSet p E).card = E := by
  unfold powSet
  rw [card_image_of_injOn, card_range]
  intro i hi j hj h
  simp only [coe_range, Set.mem_Iio] at hi hj
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  have := (two_pow_eq_iff hc).1 h
  exact Nat.ModEq.eq_of_lt_of_lt this (by omega) (by omega)

set_option maxHeartbeats 1000000 in
/-- **Additive energy of `{2^j : j < E}`** via Rudnev: `E⁺(S)·E² ≤ C(n√n + 2E n)` with
`n = |T|E²`, `T = {2^k : k ≤ 2E-2}`. -/
lemma energy_mul_sq_le (c C : ℝ)
    (hR : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P Pl : Finset (Pt p)) (k : ℕ),
      Pl.card ≤ P.card → (Pl.card : ℝ) ≤ c * (p : ℝ) ^ 2 →
      (∀ x₀ v : Pt p, v ≠ 0 → (Pl.filter (lineInPlane x₀ v)).card ≤ k) →
      (((P ×ˢ Pl).filter (fun xπ => onPlane xπ.1 xπ.2)).card : ℝ)
        ≤ C * ((P.card : ℝ) * Real.sqrt Pl.card + k * P.card))
    (p E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hE : E ≤ ord2 p) (hE1 : 1 ≤ E)
    (hc : (2 * (E : ℝ) ^ 3) ≤ c * (p : ℝ) ^ 2) :
    (energy (powSet p E) : ℝ) * (E : ℝ) ^ 2
      ≤ C * ((((range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k)).card * E * E : ℕ) *
          Real.sqrt ((((range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k)).card * E * E : ℕ))
        + 2 * E * ((((range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k)).card * E * E : ℕ))) := by
  haveI : Fact p.Prime := ⟨hp⟩
  set S := powSet p E with hS
  set T := (range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k) with hT
  set Si := (range E).image (fun j => ((2 : ZMod p) ^ j)⁻¹) with hSi
  have h2 := two_ne_zero_zmod hp hp2
  have hSne : ∀ s ∈ S, s ≠ 0 := by
    intro s hs; obtain ⟨j, -, rfl⟩ := mem_powSet.1 hs; exact pow_ne_zero _ h2
  have hScard : S.card = E := card_powSet hp hp2 hE
  have hSicard : Si.card = E := by
    rw [hSi, card_image_of_injOn, card_range]
    intro i hi j hj h
    simp only [coe_range, Set.mem_Iio] at hi hj
    have h' : (2 : ZMod p) ^ i = 2 ^ j := inv_injective h
    have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
    exact Nat.ModEq.eq_of_lt_of_lt ((two_pow_eq_iff hc).1 h') (by omega) (by omega)
  set P : Finset (Pt p) := T ×ˢ Si ×ˢ S with hP
  set Pl : Finset (Pt p) := (Si ×ˢ T ×ˢ S).image (fun x => (x.1, -x.2.1, x.2.2)) with hPl
  have hPcard : P.card = T.card * E * E := by
    rw [hP, card_product, card_product, hSicard, hScard]; ring
  have hPlcard : Pl.card = T.card * E * E := by
    rw [hPl, card_image_of_injective]
    · rw [card_product, card_product, hSicard, hScard]; ring
    · intro x y h
      simp only [Prod.mk.injEq, neg_inj] at h
      exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  -- collinear planes
  have hTcard : T.card ≤ 2 * E - 1 := by rw [hT]; exact card_image_le.trans (by simp)
  have hcol : ∀ x₀ v : Pt p, v ≠ 0 → (Pl.filter (lineInPlane x₀ v)).card ≤ 2 * E := by
    intro x₀ v hv
    have hmem : ∀ π ∈ Pl.filter (lineInPlane x₀ v),
        π.1 ∈ Si ∧ -π.2.1 ∈ T ∧ π.1 * v.1 + π.2.1 * v.2.1 + v.2.2 = 0 ∧
          π.1 * x₀.1 + π.2.1 * x₀.2.1 + x₀.2.2 = π.2.2 := by
      intro π hπ
      rw [mem_filter, hPl, mem_image] at hπ
      obtain ⟨⟨x, hx, rfl⟩, hl1, hl2⟩ := hπ
      simp only [mem_product] at hx
      refine ⟨hx.1, by simpa using hx.2.1, hl1, hl2⟩
    by_cases hv2 : v.2.1 = 0
    · by_cases hv1 : v.1 = 0
      · have hv3 : v.2.2 ≠ 0 := by
          intro h3; apply hv; exact Prod.ext hv1 (Prod.ext hv2 h3)
        have : Pl.filter (lineInPlane x₀ v) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro π hπ
          have := (hmem π hπ).2.2.1
          rw [hv1, hv2, mul_zero, mul_zero, zero_add, zero_add] at this
          exact hv3 this
        rw [this]; simp
      · calc (Pl.filter (lineInPlane x₀ v)).card ≤ T.card := by
              refine Finset.card_le_card_of_injOn (fun π => -π.2.1) (fun π hπ => (hmem π hπ).2.1) ?_
              intro π hπ π' hπ' h
              simp only [neg_inj] at h
              obtain ⟨-, -, e1, e2⟩ := hmem π hπ
              obtain ⟨-, -, e1', e2'⟩ := hmem π' hπ'
              rw [hv2, mul_zero, add_zero] at e1 e1'
              have ha : π.1 = π'.1 := by
                have : π.1 * v.1 = π'.1 * v.1 := by linear_combination e1 - e1'
                exact mul_right_cancel₀ hv1 this
              have hd : π.2.2 = π'.2.2 := by rw [← e2, ← e2', ha, h]
              exact Prod.ext ha (Prod.ext h hd)
          _ ≤ 2 * E := by omega
    · calc (Pl.filter (lineInPlane x₀ v)).card ≤ Si.card := by
            refine Finset.card_le_card_of_injOn (fun π => π.1) (fun π hπ => (hmem π hπ).1) ?_
            intro π hπ π' hπ' h
            simp only at h
            obtain ⟨-, -, e1, e2⟩ := hmem π hπ
            obtain ⟨-, -, e1', e2'⟩ := hmem π' hπ'
            have hb : π.2.1 = π'.2.1 := by
              have : π.2.1 * v.2.1 = π'.2.1 * v.2.1 := by rw [h] at e1; linear_combination e1 - e1'
              exact mul_right_cancel₀ hv2 this
            have hd : π.2.2 = π'.2.2 := by rw [← e2, ← e2', h, hb]
            exact Prod.ext h (Prod.ext hb hd)
        _ = E := hSicard
        _ ≤ 2 * E := by omega
  -- the injection
  set Q := (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun s => s.1.1 + s.1.2 = s.2.1 + s.2.2)) ×ˢ (S ×ˢ S) with hQ
  have hQcard : Q.card = energy S * (E * E) := by
    rw [hQ, card_product, card_product, hScard]; rfl
  have hinj : Q.card ≤ ((P ×ˢ Pl).filter (fun xπ => onPlane xπ.1 xπ.2)).card := by
    refine Finset.card_le_card_of_injOn
      (fun q => (((q.1.1.1 * q.2.1, q.2.2⁻¹, q.1.1.2) : Pt p), ((q.2.1⁻¹, -(q.1.2.1 * q.2.2), q.1.2.2) : Pt p)))
      ?_ ?_
    · intro q hq
      rw [hQ, coe_product, Set.mem_prod, coe_filter] at hq
      obtain ⟨hq1, hq2⟩ := hq
      simp only [Set.mem_setOf_eq, mem_product] at hq1
      simp only [mem_coe, mem_product] at hq2
      obtain ⟨⟨⟨hs1, hs2⟩, hs3, hs4⟩, hsum⟩ := hq1
      obtain ⟨hu, hu'⟩ := hq2
      have hu0 := hSne _ hu
      have hu'0 := hSne _ hu'
      have hT1 : q.1.1.1 * q.2.1 ∈ T := by
        obtain ⟨i, hi, hi'⟩ := mem_powSet.1 hs1
        obtain ⟨j, hj, hj'⟩ := mem_powSet.1 hu
        rw [hT, mem_image]
        exact ⟨i + j, by simp only [mem_range]; omega, by rw [pow_add, hi', hj']⟩
      have hSi1 : q.2.2⁻¹ ∈ Si := by
        obtain ⟨j, hj, hj'⟩ := mem_powSet.1 hu'
        rw [hSi, mem_image]; exact ⟨j, by simpa using hj, by rw [hj']⟩
      have hPl1 : ((q.2.1⁻¹, -(q.1.2.1 * q.2.2), q.1.2.2) : Pt p) ∈ Pl := by
        rw [hPl, mem_image]
        refine ⟨(q.2.1⁻¹, q.1.2.1 * q.2.2, q.1.2.2), ?_, rfl⟩
        simp only [mem_product]
        refine ⟨?_, ?_, hs4⟩
        · obtain ⟨j, hj, hj'⟩ := mem_powSet.1 hu
          rw [hSi, mem_image]; exact ⟨j, by simpa using hj, by rw [hj']⟩
        · obtain ⟨i, hi, hi'⟩ := mem_powSet.1 hs3
          obtain ⟨j, hj, hj'⟩ := mem_powSet.1 hu'
          rw [hT, mem_image]
          exact ⟨i + j, by simp only [mem_range]; omega, by rw [pow_add, hi', hj']⟩
      have hon : onPlane ((q.1.1.1 * q.2.1, q.2.2⁻¹, q.1.1.2) : Pt p)
          ((q.2.1⁻¹, -(q.1.2.1 * q.2.2), q.1.2.2) : Pt p) := by
        unfold onPlane
        simp only
        field_simp
        linear_combination hsum
      rw [mem_coe, mem_filter, mem_product, hP, mem_product, mem_product]
      exact ⟨⟨⟨hT1, hSi1, hs2⟩, hPl1⟩, hon⟩
    · intro q hq q' hq' h
      have hu0 := hSne _ (mem_product.1 (mem_product.1 hq).2).1
      have hu'0 := hSne _ (mem_product.1 (mem_product.1 hq).2).2
      have hv0 := hSne _ (mem_product.1 (mem_product.1 hq').2).1
      have hv'0 := hSne _ (mem_product.1 (mem_product.1 hq').2).2
      simp only [Prod.mk.injEq] at h
      obtain ⟨⟨e1, e2, e3⟩, e4, e5, e6⟩ := h
      have e2' : q.2.2 = q'.2.2 := inv_injective e2
      have e4' : q.2.1 = q'.2.1 := inv_injective e4
      have hs1 : q.1.1.1 = q'.1.1.1 := by
        rw [e4'] at e1; exact mul_right_cancel₀ hv0 e1
      have hs3 : q.1.2.1 = q'.1.2.1 := by
        rw [e2', neg_inj] at e5; exact mul_right_cancel₀ hv'0 e5
      exact Prod.ext (Prod.ext (Prod.ext hs1 e3) (Prod.ext hs3 e6)) (Prod.ext e4' e2')
  have hRap := hR p hp hp2 P Pl (2 * E) (by rw [hPcard, hPlcard]) (by
      rw [hPlcard]
      have : (T.card * E * E : ℕ) ≤ 2 * E ^ 3 := by
        have : T.card * E * E ≤ (2 * E - 1) * E * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTcard)
        have h2 : (2 * E - 1) * E * E ≤ 2 * E ^ 3 := by
          have : (2 * E - 1) * E * E ≤ (2 * E) * E * E := by
            apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
          nlinarith
        omega
      have : ((T.card * E * E : ℕ) : ℝ) ≤ 2 * (E : ℝ) ^ 3 := by exact_mod_cast this
      linarith) hcol
  rw [hPcard, hPlcard] at hRap
  have : (energy S : ℝ) * (E : ℝ) ^ 2 = (Q.card : ℝ) := by rw [hQcard]; push_cast; ring
  rw [this]
  calc (Q.card : ℝ) ≤ (((P ×ˢ Pl).filter (fun xπ => onPlane xπ.1 xπ.2)).card : ℝ) := by exact_mod_cast hinj
    _ ≤ _ := by convert hRap using 3; push_cast; ring

/-- `E⁺(S) ≤ 7 C⁺ E² √E` from Rudnev (`C⁺ = max C 0`). -/
lemma energy_le (c C : ℝ)
    (hR : ∀ (p : ℕ), p.Prime → p ≠ 2 → ∀ (P Pl : Finset (Pt p)) (k : ℕ),
      Pl.card ≤ P.card → (Pl.card : ℝ) ≤ c * (p : ℝ) ^ 2 →
      (∀ x₀ v : Pt p, v ≠ 0 → (Pl.filter (lineInPlane x₀ v)).card ≤ k) →
      (((P ×ˢ Pl).filter (fun xπ => onPlane xπ.1 xπ.2)).card : ℝ)
        ≤ C * ((P.card : ℝ) * Real.sqrt Pl.card + k * P.card))
    (p E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hE : E ≤ ord2 p) (hE1 : 1 ≤ E)
    (hc : (2 * (E : ℝ) ^ 3) ≤ c * (p : ℝ) ^ 2) :
    (energy (powSet p E) : ℝ) ≤ 7 * max C 0 * (E : ℝ) ^ 2 * Real.sqrt E := by
  have h := energy_mul_sq_le c C hR p E hp hp2 hE hE1 hc
  set n : ℕ := ((range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k)).card * E * E with hn
  have hTc : ((range (2 * E - 1)).image (fun k => (2 : ZMod p) ^ k)).card ≤ 2 * E - 1 :=
    card_image_le.trans (by simp)
  have hn2 : (n : ℝ) ≤ 2 * (E : ℝ) ^ 3 := by
    have h1 : n ≤ (2 * E - 1) * E * E := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hTc)
    have h2 : (2 * E - 1) * E * E ≤ 2 * E ^ 3 := by
      have : (2 * E - 1) * E * E ≤ (2 * E) * E * E := by
        apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
      nlinarith
    exact_mod_cast h1.trans h2
  have hE1R : (1 : ℝ) ≤ E := by exact_mod_cast hE1
  have hsqE : 1 ≤ Real.sqrt E := by rw [Real.one_le_sqrt]; exact hE1R
  have hsq : Real.sqrt n ≤ 3 / 2 * E * Real.sqrt E := by
    have h1 : Real.sqrt n ≤ Real.sqrt (2 * (E : ℝ) ^ 3) := Real.sqrt_le_sqrt hn2
    have h2 : Real.sqrt (2 * (E : ℝ) ^ 3) = Real.sqrt 2 * (E * Real.sqrt E) := by
      rw [Real.sqrt_mul (by norm_num), show (E : ℝ) ^ 3 = E ^ 2 * E by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    have h3 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    rw [h2] at h1
    have : Real.sqrt 2 * (E * Real.sqrt E) ≤ 3 / 2 * (E * Real.sqrt E) :=
      mul_le_mul_of_nonneg_right h3 (by positivity)
    linarith
  have hX0 : 0 ≤ (n : ℝ) * Real.sqrt n + 2 * E * n := by positivity
  have hX : (n : ℝ) * Real.sqrt n + 2 * E * n ≤ 7 * (E : ℝ) ^ 4 * Real.sqrt E := by
    have h1 : (n : ℝ) * Real.sqrt n ≤ 2 * (E : ℝ) ^ 3 * (3 / 2 * E * Real.sqrt E) :=
      mul_le_mul hn2 hsq (by positivity) (by positivity)
    have h2 : 2 * (E : ℝ) * n ≤ 2 * E * (2 * (E : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hn2 (by positivity)
    nlinarith
  have hC : C * ((n : ℝ) * Real.sqrt n + 2 * E * n) ≤ max C 0 * (7 * (E : ℝ) ^ 4 * Real.sqrt E) :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hX0)
      (mul_le_mul_of_nonneg_left hX (le_max_right _ _))
  have hE2 : (0 : ℝ) < (E : ℝ) ^ 2 := by positivity
  have := h.trans hC
  rw [← le_div_iff₀ hE2] at this
  calc (energy (powSet p E) : ℝ) ≤ max C 0 * (7 * (E : ℝ) ^ 4 * Real.sqrt E) / (E : ℝ) ^ 2 := this
    _ = 7 * max C 0 * (E : ℝ) ^ 2 * Real.sqrt E := by field_simp

/-! ## From energy to atoms -/

section Atoms

variable {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- `r(x) = #{(a, b) ∈ A² : a + b = x}`. -/
def rep (A : Finset G) (x : G) : ℕ := ((A ×ˢ A).filter (fun s => s.1 + s.2 = x)).card

omit [Fintype G] in
lemma rep_eq_sum (A : Finset G) (x : G) :
    (rep A x : ℕ) = ∑ s ∈ A ×ˢ A, if s.1 + s.2 = x then 1 else 0 := by
  unfold rep; rw [card_filter]

lemma energy_eq_sum_rep_sq (A : Finset G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun s => s.1.1 + s.1.2 = s.2.1 + s.2.2)).card
      = ∑ x : G, rep A x * rep A x := by
  have h : ∀ x : G, rep A x * rep A x = ∑ s ∈ A ×ˢ A, ∑ s' ∈ A ×ˢ A,
      (if s.1 + s.2 = x then (1 : ℕ) else 0) * (if s'.1 + s'.2 = x then (1 : ℕ) else 0) := by
    intro x; rw [rep_eq_sum, Finset.sum_mul_sum]
  simp_rw [h]
  rw [card_filter, sum_product]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  rw [Finset.sum_eq_single (s.1 + s.2)]
  · simp only [if_true, one_mul]
    by_cases hh : s.1 + s.2 = s'.1 + s'.2
    · simp [hh]
    · simp [hh, Ne.symm hh]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma four_sum_eq_sum_rep (A : Finset G) (t : G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun s => s.1.1 + s.1.2 + (s.2.1 + s.2.2) = t)).card
      = ∑ x : G, rep A x * rep A (t - x) := by
  have h : ∀ x : G, rep A x * rep A (t - x) = ∑ s ∈ A ×ˢ A, ∑ s' ∈ A ×ˢ A,
      (if s.1 + s.2 = x then (1 : ℕ) else 0) * (if s'.1 + s'.2 = t - x then (1 : ℕ) else 0) := by
    intro x; rw [rep_eq_sum, rep_eq_sum, Finset.sum_mul_sum]
  simp_rw [h]
  rw [card_filter, sum_product]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun s' _ => ?_)
  rw [Finset.sum_eq_single (s.1 + s.2)]
  · simp only [if_true, one_mul]
    by_cases hh : s.1 + s.2 + (s'.1 + s'.2) = t
    · have : s'.1 + s'.2 = t - (s.1 + s.2) := by rw [← hh]; abel
      simp [hh, this]
    · have : s'.1 + s'.2 ≠ t - (s.1 + s.2) := by
        intro h'; apply hh; rw [h']; abel
      simp [hh, this]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

/-- Four-term atoms are bounded by the energy (Cauchy–Schwarz in the form `xy ≤ (x²+y²)/2`). -/
lemma four_sum_le_energy (A : Finset G) (t : G) :
    (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun s => s.1.1 + s.1.2 + (s.2.1 + s.2.2) = t)).card
      ≤ (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter (fun s => s.1.1 + s.1.2 = s.2.1 + s.2.2)).card := by
  rw [four_sum_eq_sum_rep, energy_eq_sum_rep_sq]
  have h1 : ∀ x, 2 * (rep A x * rep A (t - x)) ≤ rep A x * rep A x + rep A (t - x) * rep A (t - x) := by
    intro x; nlinarith [sq_nonneg ((rep A x : ℤ) - rep A (t - x))]
  have h2 : ∑ x : G, rep A (t - x) * rep A (t - x) = ∑ x : G, rep A x * rep A x :=
    Fintype.sum_equiv (Equiv.subLeft t) _ _ (fun x => rfl)
  have : 2 * ∑ x : G, rep A x * rep A (t - x) ≤ 2 * ∑ x : G, rep A x * rep A x := by
    rw [Finset.mul_sum]
    calc ∑ x : G, 2 * (rep A x * rep A (t - x))
        ≤ ∑ x : G, (rep A x * rep A x + rep A (t - x) * rep A (t - x)) := sum_le_sum (fun x _ => h1 x)
      _ = 2 * ∑ x : G, rep A x * rep A x := by rw [sum_add_distrib, h2]; ring
  omega

end Atoms

/-! ## Box atoms -/

lemma card_box_hit_eq (K H q : ℕ) (r : ℕ → ℕ) :
    ((box K H).filter (hit q r)).card
      = (univ.filter (fun a : Fin K → Fin H => (∑ i, 2 ^ (a i : ℕ)) % q = r q % q)).card := by
  symm
  refine Finset.card_bij (fun a _ => fun i => (a i : ℕ)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range, hit]
    exact ⟨fun i => (a i).isLt, ha⟩
  · intro a _ a' _ h
    funext i; exact Fin.ext (congrFun h i)
  · intro b hb
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range, hit] at hb
    exact ⟨fun i => ⟨b i, hb.1 i⟩, by simpa using hb.2, rfl⟩

/-- Hits with a target in `ZMod p`. -/
def hitsZ (K E p : ℕ) (t : ZMod p) : ℕ :=
  (univ.filter (fun a : Fin K → Fin E => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod p) = t)).card

lemma hitsZ_add (K m E p : ℕ) (t : ZMod p) :
    hitsZ (K + m) E p t = ∑ y : Fin m → Fin E,
      hitsZ K E p (t - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p)) := by
  unfold hitsZ
  set e : (Fin K → Fin E) × (Fin m → Fin E) ≃ (Fin (K + m) → Fin E) :=
    (Equiv.sumArrowEquivProdArrow (Fin K) (Fin m) (Fin E)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)) with he
  have happ : ∀ x y, (∑ i, 2 ^ ((e (x, y)) i : ℕ)) = (∑ i, 2 ^ (x i : ℕ)) + ∑ j, 2 ^ (y j : ℕ) := by
    intro x y
    rw [Fin.sum_univ_add]
    congr 1 <;> refine sum_congr rfl (fun i _ => ?_) <;> simp [he, Equiv.arrowCongr_apply]
  rw [← Finset.card_map e.symm.toEmbedding, Finset.map_filter]
  simp only [Finset.map_univ_equiv]
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product_right]
  refine sum_congr rfl (fun y _ => ?_)
  rw [Finset.card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  simp only [Function.comp, Equiv.symm_symm]
  congr 1
  apply propext
  rw [happ]
  push_cast
  constructor <;> intro h <;> [rw [← h]; rw [h]] <;> ring

lemma hitsZ_four_le (p E : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hE : E ≤ ord2 p) (t : ZMod p) :
    hitsZ 4 E p t ≤ energy (powSet p E) := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hc : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 (Ne.symm hp2)
  unfold hitsZ energy
  set S := powSet p E
  refine le_trans ?_ (four_sum_le_energy S t)
  refine Finset.card_le_card_of_injOn
    (fun a => ((((2 : ZMod p) ^ (a 0 : ℕ), (2 : ZMod p) ^ (a 1 : ℕ)),
      ((2 : ZMod p) ^ (a 2 : ℕ), (2 : ZMod p) ^ (a 3 : ℕ))))) ?_ ?_
  · intro a ha
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at ha
    simp only [coe_filter, mem_product, Set.mem_setOf_eq]
    have hm : ∀ i : Fin 4, (2 : ZMod p) ^ (a i : ℕ) ∈ S := fun i => mem_powSet.2 ⟨a i, (a i).isLt, rfl⟩
    refine ⟨⟨⟨hm 0, hm 1⟩, hm 2, hm 3⟩, ?_⟩
    rw [← ha, Fin.sum_univ_four]; push_cast; ring
  · intro a _ a' _ h
    simp only [Prod.mk.injEq] at h
    have key : ∀ i j : Fin E, (2 : ZMod p) ^ (i : ℕ) = 2 ^ (j : ℕ) → i = j := by
      intro i j hij
      exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt ((two_pow_eq_iff hc).1 hij) (by omega) (by omega))
    funext i
    fin_cases i
    · exact key _ _ h.1.1
    · exact key _ _ h.1.2
    · exact key _ _ h.2.1
    · exact key _ _ h.2.2

/-- **Four-term concentration in the box** (paper v26, Thm 10.32 proof): from Rudnev's theorem,
for `p` odd prime with `ord_p 2 ≥ E` and `2E³ ≤ c p²`, every residue is hit by at most
`C₁ E^{K-2} √E` tuples of `[0,E)^K` (`K ≥ 4`). -/
theorem card_box_hit_le_rudnev (hR : RudnevPointPlane) :
    ∃ c C₁ : ℝ, 0 < c ∧ 0 ≤ C₁ ∧ ∀ (p E K : ℕ) (r : ℕ → ℕ), p.Prime → p ≠ 2 → 1 ≤ E → E ≤ ord2 p →
      2 * (E : ℝ) ^ 3 ≤ c * (p : ℝ) ^ 2 → 4 ≤ K →
      (((box K E).filter (hit p r)).card : ℝ) ≤ C₁ * (E : ℝ) ^ (K - 2) * Real.sqrt E := by
  obtain ⟨c, C, hc, hR'⟩ := hR
  refine ⟨c, 7 * max C 0, hc, by positivity, fun p E K r hp hp2 hE1 hE hcp hK => ?_⟩
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨m, rfl⟩ : ∃ m, K = 4 + m := ⟨K - 4, by omega⟩
  have hen := energy_le c C hR' p E hp hp2 hE hE1 hcp
  rw [card_box_hit_eq]
  have h1 : (univ.filter (fun a : Fin (4 + m) → Fin E => (∑ i, 2 ^ (a i : ℕ)) % p = r p % p)).card
      = hitsZ (4 + m) E p (r p : ZMod p) := by
    unfold hitsZ
    congr 1; ext a; simp only [mem_filter, mem_univ, true_and]
    rw [ZMod.natCast_eq_natCast_iff']
  rw [h1, hitsZ_add]
  have h2 : ∑ y : Fin m → Fin E, hitsZ 4 E p ((r p : ZMod p) - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p))
      ≤ ∑ _y : Fin m → Fin E, energy (powSet p E) :=
    sum_le_sum (fun y _ => hitsZ_four_le p E hp hp2 hE _)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul] at h2
  have h3 : ((∑ y : Fin m → Fin E, hitsZ 4 E p ((r p : ZMod p) - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p)) : ℕ) : ℝ)
      ≤ (E : ℝ) ^ m * energy (powSet p E) := by exact_mod_cast h2
  calc _ ≤ (E : ℝ) ^ m * energy (powSet p E) := h3
    _ ≤ (E : ℝ) ^ m * (7 * max C 0 * (E : ℝ) ^ 2 * Real.sqrt E) :=
        mul_le_mul_of_nonneg_left hen (by positivity)
    _ = 7 * max C 0 * (E : ℝ) ^ (4 + m - 2) * Real.sqrt E := by
        rw [show 4 + m - 2 = m + 2 by omega, pow_add]; ring

end E3
