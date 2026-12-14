import E3.MSnatPrunedTree
import E3.RU1Apply

/-!
# Consequences of the β-sieve fundamental lemma (IK Lemma 6.3)

* `E3.MS.BetaSieveFLGen`: the fundamental lemma with the additive dimension condition, for any `κ > 0` and
  any density `g` with `0 ≤ g(p) < 1`; a consequence of IK Lemma 6.3 (`E3.MS.BetaSieveIK`, the named
  input, in E3/MSnatPieces.lean) by `E3.MS.betaSieveFLGen_of_IK`.
* `E3.MS.betaSieveFL_of_gen : BetaSieveFLGen → BetaSieveFL` (the instance `κ = 1`, `g(p) = 1/p`).
* `E3.R.upper_gated`: the pointwise upper β-sieve bracket `∏_{q∈W}(1 − x_q) ≤ ∑_{S gated} (−1)^{|S|} x_S`
  for `x ∈ [0,1]` (E0's tree bracket with the empty graph).
* `E3.R.prod_le_of_gateOK`: a gated set has product at most `D`.
-/

namespace E3

namespace MS

open Finset

open Classical in
/-- The fundamental lemma for general `κ` and `g` with the dimension condition in the additive form
`∏_{p∈P, w ≤ p < z₁}(1 − g(p))^{-1} ≤ (log z₁/log w)^κ (1 + K/log w)` for all `2 ≤ w < z₁ ≤ z`. Not an input: a consequence of IK
Lemma 6.3 (`BetaSieveIK`, `betaSieveFLGen_of_IK`) with `K′ = 1 + K/log 2`, hence the error factor
`(1 + K/log 2)^{10}`. -/
def BetaSieveFLGen : Prop :=
  ∀ (κ : ℝ) (P : Finset ℕ) (g : ℕ → ℝ) (z D Kd : ℝ), 0 < κ → (∀ p ∈ P, p.Prime ∧ (p : ℝ) < z) →
    (∀ p ∈ P, 0 ≤ g p ∧ g p < 1) → 2 ≤ z → z ^ (9 * κ + 1) ≤ D → 1 ≤ Kd →
    (∀ w z₁ : ℝ, 2 ≤ w → w < z₁ → z₁ ≤ z →
      ∏ p ∈ P.filter (fun p : ℕ => w ≤ (p : ℝ) ∧ (p : ℝ) < z₁), (1 - g p)⁻¹
        ≤ (Real.log z₁ / Real.log w) ^ κ * (1 + Kd / Real.log w)) →
    (∑ S ∈ P.powerset.filter (GateOK (9 * κ + 1) D D 0 0), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p
        ≤ (1 + Real.exp (9 * κ + 1 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10) *
          ∏ p ∈ P, (1 - g p)) ∧
    ((1 - Real.exp (9 * κ + 1 - Real.log D / Real.log z) * (1 + Kd / Real.log 2) ^ 10) * ∏ p ∈ P, (1 - g p)
        ≤ ∑ S ∈ P.powerset.filter (GateOK (9 * κ + 1) D D 0 1), (-1 : ℝ) ^ S.card * ∏ p ∈ S, g p)

/-- `BetaSieveFLGen` from IK Lemma 6.3. -/
theorem betaSieveFLGen_of_IK (hIK : BetaSieveIK) : BetaSieveFLGen := by
  intro κ P g z D Kd hκ hP hg hz hD hK hdim
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK' : 1 ≤ 1 + Kd / Real.log 2 := le_add_of_nonneg_right (div_nonneg (by linarith) hl2.le)
  exact hIK κ P g z D (1 + Kd / Real.log 2) hκ hP hg hz hD hK'
    (fun w z₁ hw hwz hz₁ => dim_mul_of_add κ z₁ w Kd hw hwz (by linarith) _ (hdim w z₁ hw hwz hz₁))

/-- The dimension-one, `g(p) = 1/p` instance. -/
theorem betaSieveFL_of_gen (hG : BetaSieveFLGen) : BetaSieveFL := by
  intro P z D Kd hP hz hD hK hdim
  have e : (9 * (1 : ℝ) + 1) = 10 := by norm_num
  have hg : ∀ p ∈ P, 0 ≤ (fun p : ℕ => 1 / (p : ℝ)) p ∧ (fun p : ℕ => 1 / (p : ℝ)) p < 1 := by
    intro p hp
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).1.two_le
    refine ⟨by positivity, ?_⟩
    show 1 / (p : ℝ) < 1
    rw [div_lt_one (by linarith)]; linarith
  have h := hG 1 P (fun p => 1 / (p : ℝ)) z D Kd one_pos hP hg hz (by rw [e]; exact hD) hK
    (fun w z₁ hw hwz hz₁ => by rw [Real.rpow_one]; exact hdim w z₁ hw hwz hz₁)
  rw [e] at h
  exact ⟨h.1, h.2⟩

end MS

namespace R

open Finset Erdos10.MSnat E3.MS.PT

/-- The empty graph. -/
def adj0 : ℕ → ℕ → Bool := fun _ _ => false

open Classical in
theorem ret_gated (β D : ℝ) (W : Finset ℕ) :
    ret (admG β D D 0 0) adj0 [] W = W.powerset.filter (E3.MS.GateOK β D D 0 0) := by
  ext S
  rw [mem_ret, Finset.mem_filter, Finset.mem_powerset, gateOK_iff]
  simp only [ChainA, admG, List.length_nil, zero_add, List.toFinset_nil, Finset.empty_union,
    decide_eq_true_eq]
  constructor
  · rintro ⟨hsub, -, hch⟩
    refine ⟨hsub, fun q hq hpar => ?_⟩
    rcases hch q hq with h | h
    · exact absurd hpar h
    · exact h
  · rintro ⟨hsub, hg⟩
    refine ⟨hsub, fun p _ q _ _ => rfl, fun q hq => ?_⟩
    by_cases hpar : (S.filter (q < ·)).card % 2 = 0
    · exact Or.inr (hg q hq hpar)
    · exact Or.inl hpar

open Classical in
/-- **Pointwise upper β-sieve bracket.** For `x ∈ [0,1]`, `∏_{q∈W}(1 − x_q) ≤ ∑_{S ⊆ W gated} (−1)^{|S|} x_S`. -/
theorem upper_gated (β D : ℝ) (W : Finset ℕ) (x : ℕ → ℝ) (hx : ∀ q, 0 ≤ x q ∧ x q ≤ 1) :
    ∏ q ∈ W, (1 - x q) ≤ ∑ S ∈ W.powerset.filter (E3.MS.GateOK β D D 0 0), (-1 : ℝ) ^ S.card * ∏ q ∈ S, x q := by
  have hodd : ∀ pre q, admL (admG β D D 0 0) pre q = false → Odd (pre.length + 1) := by
    intro pre q h
    simp only [admL, admG, decide_eq_false_iff_not, not_or, not_not] at h
    exact Nat.odd_iff.2 (by omega)
  have h2 := upper_bracket (adm := admL (admG β D D 0 0)) (adj := adj0) hx hodd W
  have hw : wsum x (admL (admG β D D 0 0)) adj0 W.card [] W =
      ∑ S ∈ W.powerset.filter (E3.MS.GateOK β D D 0 0), (-1 : ℝ) ^ S.card * ∏ q ∈ S, x q := by
    rw [wsum_eq_trec, unroll _ _ _ _ _ _ _ le_rfl, ret_gated]
    refine Finset.sum_congr rfl fun S _ => ?_
    simp only [List.length_nil, zero_add]; ring
  have he : esum x (admL (admG β D D 0 0)) adj0 0 W.card [] W = 0 := by
    rw [esum_eq_trec _ _ _ 0 _ _ _ le_rfl, unroll _ _ _ _ _ _ _ le_rfl]
    refine Finset.sum_eq_zero fun S _ => ?_
    have : edgeSum x adj0 (avail adj0 W S) = 0 := by
      unfold edgeSum adj0
      simp
    split_ifs <;> simp [this]
  rw [hw, he, add_zero] at h2
  exact h2

/-- A gated set (upper weights, `β ≥ 1`) of integers `≥ 1` that are at most `D` has product at most `D`. -/
theorem prod_le_of_gateOK (β D : ℝ) (hβ : 1 ≤ β) (hD : 1 ≤ D) (S : Finset ℕ) (h1 : ∀ q ∈ S, 1 ≤ (q : ℝ))
    (hX : ∀ q ∈ S, (q : ℝ) ≤ D) (hS : E3.MS.GateOK β D D 0 0 S) : ∏ q ∈ S, (q : ℝ) ≤ D := by
  have hch : ∀ q ∈ S, (S.filter (q < ·)).card % 2 = 0 →
      (∏ p ∈ S.filter (q < ·), (p : ℝ)) * (q : ℝ) ^ (β + 1) ≤ D :=
    fun q hq hpar => ((gateOK_iff β D D 0 0 S).1 hS q hq hpar).1
  have hsq : ∀ q : ℝ, 1 ≤ q → q * q ≤ q ^ (β + 1) := by
    intro q hq
    have h2 : q ^ (2 : ℝ) ≤ q ^ (β + 1) := Real.rpow_le_rpow_of_exponent_le hq (by linarith)
    rw [show q * q = q ^ (2 : ℝ) by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring]
    exact h2
  have hself : ∀ q : ℝ, 1 ≤ q → q ≤ q ^ (β + 1) := by
    intro q hq; have := hsq q hq; nlinarith
  rcases S.eq_empty_or_nonempty with hS0 | hS0
  · subst hS0; simpa using hD
  set m := S.min' hS0
  have hmS : m ∈ S := Finset.min'_mem S hS0
  have hsplit : ∏ q ∈ S, (q : ℝ) = (m : ℝ) * ∏ q ∈ S.erase m, (q : ℝ) := (Finset.mul_prod_erase S _ hmS).symm
  have hP0 : 0 ≤ ∏ q ∈ S.erase m, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
  by_cases ht : (S.filter (m < ·)).card % 2 = 0
  · have h := hch m hmS ht
    rw [filter_gt_min S hS0] at h
    rw [hsplit]
    have := hself _ (h1 m hmS)
    nlinarith
  · rcases (S.erase m).eq_empty_or_nonempty with hP | hP
    · rw [hsplit, hP, Finset.prod_empty, mul_one]
      exact hX m hmS
    · set m2 := (S.erase m).min' hP
      have hm2P : m2 ∈ S.erase m := Finset.min'_mem _ hP
      have hm2S : m2 ∈ S := Finset.mem_of_mem_erase hm2P
      have hmm2 : (m : ℝ) ≤ m2 := by exact_mod_cast Finset.min'_le S m2 hm2S
      have hcard : ((S.erase m).erase m2).card + 1 = (S.erase m).card := Finset.card_erase_add_one hm2P
      have ht2 : (S.filter (m2 < ·)).card % 2 = 0 := by
        rw [filter_gt_min2 S hS0 hP]
        rw [filter_gt_min S hS0] at ht
        have hc : ((S.erase (S.min' hS0)).erase ((S.erase (S.min' hS0)).min' hP)).card + 1 =
            (S.erase (S.min' hS0)).card := hcard
        omega
      have h := hch m2 hm2S ht2
      rw [filter_gt_min2 S hS0 hP] at h
      have hsplit2 : ∏ q ∈ S.erase m, (q : ℝ) = (m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) :=
        (Finset.mul_prod_erase _ _ hm2P).symm
      have hP20 : 0 ≤ ∏ q ∈ (S.erase m).erase m2, (q : ℝ) := Finset.prod_nonneg fun q _ => Nat.cast_nonneg q
      have h11 := hsq _ (h1 m2 hm2S)
      rw [hsplit, hsplit2]
      calc (m : ℝ) * ((m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ))
          ≤ (m2 : ℝ) * ((m2 : ℝ) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right hmm2; positivity
        _ = ((m2 : ℝ) * m2) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) := by ring
        _ ≤ (m2 : ℝ) ^ (β + 1) * ∏ q ∈ (S.erase m).erase m2, (q : ℝ) :=
            mul_le_mul_of_nonneg_right h11 hP20
        _ ≤ D := by linarith

end R

end E3
