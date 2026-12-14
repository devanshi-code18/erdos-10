import E3.HeadSandwichDual

/-!
# Bazzi–Razborov and the Boolean head sandwich

The named hypothesis is the published fooling theorem itself, not the existence of
sandwiching polynomials. The latter follows using the finite separation argument.
-/

namespace E3.HeadSandwich

open Finset

abbrev Bits (ι : Type*) := ι → Bool
abbrev DNF (ι : Type*) := Finset (Finset (ι × Bool))

open Classical in
/-- Real-valued indicator of a disjunctive normal form. -/
noncomputable def dnfValue {ι : Type*} (D : DNF ι) (x : Bits ι) : ℝ :=
  if ∃ a ∈ D, ∀ i ∈ a, x i.1 = i.2 then 1 else 0

open Classical in
/-- Indicator that a specified set of bits has a prescribed value. -/
noncomputable def cylinder {ι : Type*} (s : Finset ι) (y x : Bits ι) : ℝ :=
  if ∀ i ∈ s, x i = y i then 1 else 0

/-- Uniform law on the Boolean cube (all coordinates are independent fair bits). -/
noncomputable def fair {ι : Type*} [Fintype ι] [DecidableEq ι] : Bits ι → ℝ := fun _ =>
  (Fintype.card (Bits ι) : ℝ)⁻¹

lemma fair_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] : (fair : Bits ι → ℝ) ∈ stdSimplex ℝ (Bits ι) := by
  constructor
  · intro i; unfold fair; positivity
  · have h : (Fintype.card (Bits ι) : ℝ) ≠ 0 := by positivity
    simp [fair, h, nsmul_eq_mul]

/-- `k`-wise independent fair bits: every marginal on at most `k` coordinates is the fair one. -/
def KWiseFair {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ℕ) (μ : Bits ι → ℝ) : Prop :=
  ∀ (s : Finset ι), s.card ≤ k → ∀ y : Bits ι,
    expectation μ (cylinder s y) = expectation fair (cylinder s y)

/-- Bazzi's theorem, in its quantitative DNF form: for a Boolean function computable by an
`m`-term DNF, `bias(f;k) ≤ m^{O(1)} exp(-Ω(√k))`. Constants are absolute, and bias is the
maximum over all `k`-wise independent fair laws. The empty formula is handled separately.

L. Bazzi, *Polylogarithmic independence can fool DNF formulas*, SIAM J. Comput. 38 (2009),
2220–2272; A. Razborov, *A simple proof of Bazzi's theorem*, ACM Trans. Comput. Theory
1 (2009), Article 3, Theorem 1 (ECCC TR08-081). -/
def BazziRazborov : Prop :=
  ∃ C B c : ℝ, 0 < C ∧ 0 < B ∧ 0 < c ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (D : DNF ι), 0 < D.card → ∀ (k : ℕ) (μ : Bits ι → ℝ),
      μ ∈ stdSimplex ℝ (Bits ι) → KWiseFair k μ →
      |expectation μ (dnfValue D) - expectation fair (dnfValue D)|
        ≤ C * (D.card : ℝ) ^ B * Real.exp (-c * Real.sqrt k)

/-- The signed-bit character indexed by a set of coordinates. -/
def walsh {ι : Type*} (s : Finset ι) (x : Bits ι) : ℝ :=
  ∏ i ∈ s, if x i then -1 else 1

@[simp] lemma walsh_empty {ι : Type*} (x : Bits ι) : walsh ∅ x = 1 := by simp [walsh]

lemma abs_walsh {ι : Type*} (s : Finset ι) (x : Bits ι) : |walsh s x| = 1 := by
  simp only [walsh, Finset.abs_prod]
  exact Finset.prod_eq_one fun i _ => by cases x i <;> norm_num

lemma walsh_eq_of_eqOn {ι : Type*} (s : Finset ι) {x y : Bits ι}
    (h : ∀ i ∈ s, x i = y i) : walsh s x = walsh s y := by
  exact Finset.prod_congr rfl fun i hi => by rw [h i hi]

lemma walsh_insert {ι : Type*} [DecidableEq ι] {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : Bits ι) : walsh (insert i s) x = (if x i then -1 else 1) * walsh s x := by
  simp [walsh, Finset.prod_insert hi]

lemma cylinder_eq_walsh {ι : Type*} (s : Finset ι) (x y : Bits ι) :
    cylinder s y x = (∑ t ∈ s.powerset, walsh t y * walsh t x) / (2 : ℝ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cylinder]
  | insert i s hi ih =>
      rw [Finset.sum_powerset_insert hi, Finset.card_insert_of_notMem hi, pow_succ]
      have hu : (∑ t ∈ s.powerset, walsh (insert i t) y * walsh (insert i t) x) =
          ((if y i then -1 else 1) * (if x i then -1 else 1)) *
            ∑ t ∈ s.powerset, walsh t y * walsh t x := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun t ht => ?_
        have hit : i ∉ t := fun he => hi ((mem_powerset.mp ht) he)
        rw [walsh_insert hit, walsh_insert hit]
        ring
      rw [hu]
      cases hxi : x i <;> cases hyi : y i <;>
        simp [cylinder, hxi, hyi] at ih ⊢
      all_goals rw [ih]; ring

/-- Matching all low-degree character expectations implies matching all corresponding marginals. -/
lemma kwiseFair_of_walsh {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {μ : Bits ι → ℝ}
    (h : ∀ s : Finset ι, s.card ≤ k → expectation μ (walsh s) = expectation fair (walsh s)) :
    KWiseFair k μ := by
  intro s hs y
  have hform (ν : Bits ι → ℝ) : expectation ν (cylinder s y) =
      (∑ t ∈ s.powerset, walsh t y * expectation ν (walsh t)) / (2 : ℝ) ^ s.card := by
    unfold expectation
    simp_rw [cylinder_eq_walsh, ← mul_div_assoc, ← Finset.sum_div]
    congr 1
    simp_rw [mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun t _ => ?_
    exact sum_congr rfl fun x _ => by ring
  rw [hform, hform]
  congr 1
  exact sum_congr rfl fun t ht => by rw [h t ((card_le_card (mem_powerset.mp ht)).trans hs)]

/-- Characters of degree at most `k`. -/
abbrev LowSets (ι : Type*) (k : ℕ) := {s : Finset ι // s.card ≤ k}

/-- A polynomial described in the Walsh basis; the separate constant is absorbed at output. -/
noncomputable def lowPoly {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (d : ℝ) (c : LowSets ι k → ℝ)
    (x : Bits ι) : ℝ := affineTest (fun s => walsh s.val) d c x

lemma expectation_neg {Ω : Type*} [Fintype Ω] (μ f : Ω → ℝ) :
    expectation μ (fun x => -f x) = -expectation μ f := by
  simp [expectation, mul_neg, sum_neg_distrib]

/-- Two-sided polynomial sandwich obtained from a bound on the bias of a single DNF.
Use a strict error margin to invoke finite separation, without needing an LP optimizer. -/
theorem sandwich_of_fools {ι : Type} [Fintype ι] [DecidableEq ι] (D : DNF ι) (k : ℕ) (ε₀ ε : ℝ) (hε : ε₀ < ε)
    (hfool : ∀ μ : Bits ι → ℝ, μ ∈ stdSimplex ℝ (Bits ι) → KWiseFair k μ →
      |expectation μ (dnfValue D) - expectation fair (dnfValue D)| ≤ ε₀) :
    ∃ (dm dp : ℝ) (cm cp : LowSets ι k → ℝ),
      (∀ x, lowPoly dm cm x ≤ 1 - dnfValue D x ∧ 1 - dnfValue D x ≤ lowPoly dp cp x) ∧
      expectation fair (fun x => (1 - dnfValue D x) - lowPoly dm cm x) ≤ ε ∧
      expectation fair (fun x => lowPoly dp cp x - (1 - dnfValue D x)) ≤ ε := by
  classical
  let F (x : Bits ι) : ℝ := 1 - dnfValue D x
  have htest (μ : Bits ι → ℝ) (hμ : μ ∈ stdSimplex ℝ (Bits ι))
      (hm : ∀ s : LowSets ι k, expectation μ (walsh s.val) = expectation fair (walsh s.val)) :
      |expectation μ F - expectation fair F| ≤ ε₀ := by
    have h := hfool μ hμ (kwiseFair_of_walsh (fun s hs => hm ⟨s, hs⟩))
    have hon (ν : Bits ι → ℝ) (hν : ν ∈ stdSimplex ℝ (Bits ι)) :
        expectation ν F = 1 - expectation ν (dnfValue D) := by
      rw [show F = fun x => (1 : ℝ) - dnfValue D x by rfl, expectation_sub]
      congr 1
      simpa [expectation] using hν.2
    rw [hon μ hμ, hon fair fair_mem_simplex]
    rwa [show 1 - expectation μ (dnfValue D) - (1 - expectation fair (dnfValue D)) =
      -(expectation μ (dnfValue D) - expectation fair (dnfValue D)) by ring, abs_neg]
  let g : LowSets ι k → Bits ι → ℝ := fun s => walsh s.val
  obtain ⟨dm, cm, hm, hmeanm⟩ := affineMinorant_of_matching g F fair (expectation fair F - ε)
    fair_mem_simplex (fun μ hμ h => by
      have hh := (abs_le.mp (htest μ hμ h)).1
      linarith)
  obtain ⟨d, cp', hp, hmeanp⟩ := affineMinorant_of_matching g (fun x => -F x) fair
    (expectation fair (fun x => -F x) - ε) fair_mem_simplex (fun μ hμ h => by
      have hh := (abs_le.mp (htest μ hμ h)).2
      simp only [expectation_neg]
      linarith)
  let dp := -d
  let cp (s : LowSets ι k) := -(cp' s)
  have hneg (x : Bits ι) : lowPoly dp cp x = -(affineTest g d cp' x) := by
    simp [lowPoly, affineTest, g, dp, cp, neg_mul, sum_neg_distrib, add_comm]
  refine ⟨dm, dp, cm, cp, fun x => ⟨hm x, ?_⟩, ?_, ?_⟩
  · rw [hneg]; have := hp x; change affineTest g d cp' x ≤ -(1 - dnfValue D x) at this
    linarith
  · rw [expectation_sub]
    change expectation fair F - expectation fair (affineTest g dm cm) ≤ ε
    linarith
  · change expectation fair (fun x => lowPoly dp cp x - F x) ≤ ε
    rw [expectation_sub]
    rw [show lowPoly dp cp = (fun x => -affineTest g d cp' x) from funext hneg,
      expectation_neg]
    rw [expectation_neg] at hmeanp
    linarith

private def flipBit {ι : Type*} [DecidableEq ι] (i : ι) (x : Bits ι) : Bits ι :=
  Function.update x i (!(x i))

private lemma flipBit_self {ι : Type*} [DecidableEq ι] (i : ι) (x : Bits ι) :
    flipBit i x i = !(x i) := by simp [flipBit]

private lemma flipBit_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) (x : Bits ι) :
    flipBit i x j = x j := by simp [flipBit, Function.update_of_ne h]

private def flipEquiv {ι : Type*} [DecidableEq ι] (i : ι) : Bits ι ≃ Bits ι where
  toFun := flipBit i
  invFun := flipBit i
  left_inv x := by
    funext j
    by_cases h : j = i
    · subst j; simp [flipBit_self]
    · simp [flipBit_ne h]
  right_inv x := by
    funext j
    by_cases h : j = i
    · subst j; simp [flipBit_self]
    · simp [flipBit_ne h]

private lemma walsh_flip {ι : Type*} [DecidableEq ι] (s : Finset ι) (i : ι) (x : Bits ι) :
    walsh s (flipBit i x) = if i ∈ s then -walsh s x else walsh s x := by
  by_cases hi : i ∈ s
  · rw [if_pos hi, ← Finset.insert_erase hi, walsh_insert (Finset.notMem_erase _ _),
      walsh_insert (Finset.notMem_erase _ _), flipBit_self]
    have h : walsh (s.erase i) (flipBit i x) = walsh (s.erase i) x :=
      walsh_eq_of_eqOn _ (fun j hj => flipBit_ne (Finset.ne_of_mem_erase hj) x)
    rw [h]
    cases x i <;> simp
  · rw [if_neg hi]
    exact walsh_eq_of_eqOn _ (fun j hj => flipBit_ne (fun e => hi (by subst j; exact hj)) x)

lemma walsh_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι] (s t : Finset ι) :
    expectation fair (fun x => walsh s x * walsh t x) = if s = t then 1 else 0 := by
  classical
  by_cases h : s = t
  · subst t
    rw [if_pos rfl]
    have hsq (x : Bits ι) : walsh s x * walsh s x = 1 := by
      calc _ = |walsh s x| * |walsh s x| := (abs_mul_abs_self _).symm
        _ = _ := by simp [abs_walsh]
    simp_rw [hsq]
    simpa [expectation] using (fair_mem_simplex (ι := ι)).2
  · rw [if_neg h]
    have hex : ∃ i, ¬ (i ∈ s ↔ i ∈ t) := by
      by_contra! hc
      exact h (Finset.ext hc)
    obtain ⟨i, hi⟩ := hex
    let f (x : Bits ι) := fair x * (walsh s x * walsh t x)
    have hflip (x : Bits ι) : f ((flipEquiv i) x) = -f x := by
      change fair (flipBit i x) * (walsh s (flipBit i x) * walsh t (flipBit i x)) = _
      rw [walsh_flip, walsh_flip]
      change fair x * ((if i ∈ s then -walsh s x else walsh s x) *
        (if i ∈ t then -walsh t x else walsh t x)) = -f x
      by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp_all [f]
    have heq : (∑ x, f ((flipEquiv i) x)) = ∑ x, f x :=
      Fintype.sum_equiv (flipEquiv i) (fun x => f ((flipEquiv i) x)) f (fun _ => rfl)
    simp_rw [hflip, sum_neg_distrib] at heq
    change (∑ x, f x) = 0
    linarith

/-- Absorb the affine constant into the coefficient of the empty character. -/
noncomputable def mergedCoeff {ι : Type*} {k : ℕ} [DecidableEq ι] (d : ℝ) (c : LowSets ι k → ℝ)
    (s : LowSets ι k) : ℝ := c s + if s.val = ∅ then d else 0

lemma lowPoly_eq_merged {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (d : ℝ)
    (c : LowSets ι k → ℝ) (x : Bits ι) :
    lowPoly d c x = ∑ s, mergedCoeff d c s * walsh s.val x := by
  classical
  unfold lowPoly affineTest mergedCoeff
  simp only [add_mul, sum_add_distrib]
  have hconst : (∑ s : LowSets ι k, (if s.val = ∅ then d else 0) * walsh s.val x) = d := by
    let s₀ : LowSets ι k := ⟨∅, by simp⟩
    rw [Finset.sum_eq_single s₀]
    · simp [s₀]
    · intro s _ hs
      have hs' : s.val ≠ ∅ := fun e => hs (Subtype.ext e)
      rw [if_neg hs', zero_mul]
    · simp
  rw [hconst, add_comm]

lemma mergedCoeff_eq_fourier {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (d : ℝ)
    (c : LowSets ι k → ℝ) (s : LowSets ι k) :
    mergedCoeff d c s = expectation fair (fun x => lowPoly d c x * walsh s.val x) := by
  classical
  unfold expectation
  simp_rw [lowPoly_eq_merged, sum_mul, mul_sum]
  rw [Finset.sum_comm]
  have he (t : LowSets ι k) : (∑ x : Bits ι, fair x * (mergedCoeff d c t * walsh t.val x * walsh s.val x)) =
      mergedCoeff d c t * expectation fair (fun x => walsh t.val x * walsh s.val x) := by
    unfold expectation
    rw [mul_sum]
    exact sum_congr rfl (fun x _ => by ring)
  simp_rw [he, walsh_orthogonal]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    have hts : t.val ≠ s.val := fun h => ht (Subtype.ext h)
    rw [if_neg hts, mul_zero]
  · simp

lemma abs_mergedCoeff_le {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} (d : ℝ)
    (c : LowSets ι k → ℝ) (s : LowSets ι k) :
    |mergedCoeff d c s| ≤ expectation fair (fun x => |lowPoly d c x|) := by
  rw [mergedCoeff_eq_fourier]
  unfold expectation
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
  apply sum_congr rfl
  intro x _
  rw [abs_mul, abs_mul, abs_walsh, mul_one, abs_of_nonneg (fair_mem_simplex.1 x)]

/-- Uniform pointwise coefficient control for both members of a sandwich of a Boolean indicator. -/
lemma abs_coeff_of_lower {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {d ε : ℝ}
    {c : LowSets ι k → ℝ} (F : Bits ι → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hminor : ∀ x, lowPoly d c x ≤ F x)
    (he : expectation fair (fun x => F x - lowPoly d c x) ≤ ε) (s : LowSets ι k) :
    |mergedCoeff d c s| ≤ 1 + ε := by
  refine (abs_mergedCoeff_le d c s).trans ?_
  have h₀ := expectation_mono (fair_mem_simplex (ι := ι)).1 (f := fun x => |lowPoly d c x|)
    (g := fun x => F x + (F x - lowPoly d c x)) (fun x => by
    rw [abs_le]
    have hx := hminor x
    have hn := (hF x).1
    constructor <;> linarith)
  have h₁ := expectation_mono (fair_mem_simplex (ι := ι)).1 (f := F) (g := fun _ => 1)
    (fun x => (hF x).2)
  have hFair : expectation (fair : Bits ι → ℝ) (fun _ => 1) = 1 := by
    simpa [expectation] using (fair_mem_simplex (ι := ι)).2
  rw [hFair] at h₁
  rw [expectation_add] at h₀
  linarith

lemma abs_coeff_of_upper {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {d ε : ℝ}
    {c : LowSets ι k → ℝ} (F : Bits ι → ℝ) (hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1)
    (hmaj : ∀ x, F x ≤ lowPoly d c x)
    (he : expectation fair (fun x => lowPoly d c x - F x) ≤ ε) (s : LowSets ι k) :
    |mergedCoeff d c s| ≤ 1 + ε := by
  refine (abs_mergedCoeff_le d c s).trans ?_
  have hpos : ∀ x, 0 ≤ lowPoly d c x := fun x => (hF x).1.trans (hmaj x)
  simp only [abs_of_nonneg (hpos _)]
  have h₁ := expectation_mono (fair_mem_simplex (ι := ι)).1 (f := F) (g := fun _ => 1)
    (fun x => (hF x).2)
  have hFair : expectation (fair : Bits ι → ℝ) (fun _ => 1) = 1 := by
    simpa [expectation] using (fair_mem_simplex (ι := ι)).2
  rw [hFair] at h₁
  rw [expectation_sub] at he
  linarith

end E3.HeadSandwich
