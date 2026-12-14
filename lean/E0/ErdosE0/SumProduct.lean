import ErdosE0.AtomDense

/-!
# Additive combinatorics for the sparse case of Lemma 9.1 (Steps 4–6 of the paper's proof)

Throughout `B` is a nonempty finite subset of `ZMod p` (`p` prime) with `n = |B|`, and
`Good B s M` means `|B − sB| ≤ M n`.

* Step 4 (closure under field operations): `good_add`, `good_sub`, `good_mul`, `good_inv`.
* Step 5 (growth of the scalar set): `growth`, `iterate_growth`.
* Step 6 (collision count): `exists_large_dilate`.
-/

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- `|B − sB| ≤ M |B|`. -/
def Good (B : Finset (ZMod p)) (s : ZMod p) (M : ℝ) : Prop :=
  ((B - s • B).card : ℝ) ≤ M * B.card

theorem Good.mono {B : Finset (ZMod p)} {s : ZMod p} {M M' : ℝ} (h : Good B s M) (hM : M ≤ M') :
    Good B s M' := by
  unfold Good at *
  exact h.trans (by gcongr)

theorem card_smul_of_ne_zero (B : Finset (ZMod p)) {s : ZMod p} (hs : s ≠ 0) :
    (s • B).card = B.card := by
  rw [Finset.smul_finset_def]
  exact Finset.card_image_of_injective _ (fun x y h => mul_left_cancel₀ hs h)

theorem smul_sub_finset (c : ZMod p) (X Y : Finset (ZMod p)) : c • (X - Y) = c • X - c • Y := by
  ext x
  simp only [Finset.mem_smul_finset, Finset.mem_sub, smul_eq_mul]
  constructor
  · rintro ⟨z, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨c * a, ⟨a, ha, rfl⟩, c * b, ⟨b, hb, rfl⟩, by ring⟩
  · rintro ⟨u, ⟨a, ha, rfl⟩, v, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩

theorem card_neg' (B : Finset (ZMod p)) : (-B).card = B.card := Finset.card_neg B

theorem card_sub_comm (X Y : Finset (ZMod p)) : (X - Y).card = (Y - X).card := by
  rw [← Finset.card_neg (X - Y), neg_sub]

theorem good_zero {B : Finset (ZMod p)} (hB : B.Nonempty) {M : ℝ} (hM : 1 ≤ M) : Good B 0 M := by
  unfold Good
  rw [Finset.zero_smul_finset hB, sub_zero]
  have : (0 : ℝ) ≤ B.card := by positivity
  nlinarith

theorem good_one {B : Finset (ZMod p)} {D : ℝ} (hD : ((B - B).card : ℝ) ≤ D * B.card) :
    Good B 1 D := by
  unfold Good; rwa [one_smul]

/-- `|m B − n B| ≤ D^{m+n} |B|` from `|B − B| ≤ D |B|` (Plünnecke–Ruzsa). -/
theorem pluennecke {B : Finset (ZMod p)} (hB : B.Nonempty) {D : ℝ} (hD0 : 0 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) (m k : ℕ) :
    ((m • B - k • B).card : ℝ) ≤ D ^ (m + k) * B.card := by
  have h := Finset.pluennecke_ruzsa_inequality_nsmul_sub_nsmul_sub hB B m k
  have hn : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  have h' : ((m • B - k • B).card : ℝ) ≤ ((B - B).card / B.card : ℝ) ^ (m + k) * B.card := by
    have h2 := (NNRat.cast_le (K := ℝ)).2 h
    push_cast at h2
    exact h2
  refine h'.trans ?_
  gcongr
  rw [div_le_iff₀ hn]; exact hD

/-- Ruzsa covering: if `|B − aB| ≤ R|B|` then `−aB ⊆ X + (B − B)` with `|X| ≤ R`. -/
theorem cover_neg {B : Finset (ZMod p)} (hB : B.Nonempty) {a : ZMod p} {R : ℝ}
    (h : Good B a R) : ∃ X : Finset (ZMod p), (X.card : ℝ) ≤ R ∧ -(a • B) ⊆ X + (B - B) := by
  have hK : ((-(a • B) + B).card : ℝ) ≤ R * B.card := by
    unfold Good at h
    rwa [neg_add_eq_sub]
  obtain ⟨X, -, hX, hcov⟩ := Finset.ruzsa_covering_add hB hK
  exact ⟨X, hX, hcov⟩

/-- Ruzsa covering, positive version: if `|B − bB| ≤ R|B|` then `bB ⊆ X + (B − B)`, `|X| ≤ R`. -/
theorem cover_pos {B : Finset (ZMod p)} (hB : B.Nonempty) {b : ZMod p} {R : ℝ}
    (h : Good B b R) : ∃ X : Finset (ZMod p), (X.card : ℝ) ≤ R ∧ b • B ⊆ X + (B - B) := by
  have hB' : (-B).Nonempty := hB.neg
  have hK : ((b • B + -B).card : ℝ) ≤ R * (-B).card := by
    unfold Good at h
    rw [← sub_eq_add_neg, card_sub_comm, Finset.card_neg]; exact h
  obtain ⟨X, -, hX, hcov⟩ := Finset.ruzsa_covering_add hB' hK
  refine ⟨X, hX, hcov.trans ?_⟩
  rw [sub_neg_eq_add, neg_add_eq_sub]

theorem mem_three_sub_two {B : Finset (ZMod p)} {u : ZMod p}
    (h : ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, ∃ b₅ ∈ B, u = b₁ + b₂ + b₃ - b₄ - b₅) :
    u ∈ (3 • B - 2 • B) := by
  obtain ⟨b₁, h₁, b₂, h₂, b₃, h₃, b₄, h₄, b₅, h₅, rfl⟩ := h
  rw [Finset.mem_sub]
  refine ⟨b₁ + b₂ + b₃, ?_, b₄ + b₅, ?_, by ring⟩
  · rw [succ_nsmul, succ_nsmul, one_nsmul]
    exact Finset.add_mem_add (Finset.add_mem_add h₁ h₂) h₃
  · rw [succ_nsmul, one_nsmul]
    exact Finset.add_mem_add h₄ h₅

/-- **Step 4, sum**: `|B − (a+b)B| ≤ R² D⁵ |B|`. -/
theorem good_add {B : Finset (ZMod p)} (hB : B.Nonempty) {a b : ZMod p} {R D : ℝ} (hD0 : 0 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) (ha : Good B a R) (hb : Good B b R) :
    Good B (a + b) (R ^ 2 * D ^ 5) := by
  obtain ⟨Xa, hXa, hcova⟩ := cover_neg hB ha
  obtain ⟨Xb, hXb, hcovb⟩ := cover_neg hB hb
  have hsub : B - (a + b) • B ⊆ (Xa + Xb) + (3 • B - 2 • B) := by
    intro u hu
    obtain ⟨x, hx, w, hw, rfl⟩ := Finset.mem_sub.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hw
    have h1 : -(a * y) ∈ -(a • B) :=
      Finset.mem_neg.2 ⟨a * y, Finset.mem_smul_finset.2 ⟨y, hy, rfl⟩, rfl⟩
    have h2 : -(b * y) ∈ -(b • B) :=
      Finset.mem_neg.2 ⟨b * y, Finset.mem_smul_finset.2 ⟨y, hy, rfl⟩, rfl⟩
    obtain ⟨xa, hxa, za, hza, hea⟩ := Finset.mem_add.1 (hcova h1)
    obtain ⟨xb, hxb, zb, hzb, heb⟩ := Finset.mem_add.1 (hcovb h2)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_sub.1 hza
    obtain ⟨c₃, hc₃, c₄, hc₄, rfl⟩ := Finset.mem_sub.1 hzb
    rw [Finset.mem_add]
    refine ⟨xa + xb, Finset.add_mem_add hxa hxb, x + c₁ + c₃ - c₂ - c₄,
      mem_three_sub_two ⟨x, hx, c₁, hc₁, c₃, hc₃, c₂, hc₂, c₄, hc₄, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    linear_combination hea + heb
  have hcard := Finset.card_le_card hsub
  have h1 : ((Xa + Xb + (3 • B - 2 • B)).card : ℝ) ≤ Xa.card * Xb.card * (3 • B - 2 • B).card := by
    have := (Finset.card_add_le (s := Xa + Xb) (t := 3 • B - 2 • B)).trans
      (Nat.mul_le_mul_right _ (Finset.card_add_le (s := Xa) (t := Xb)))
    exact_mod_cast this
  have h3 := pluennecke hB hD0 hD 3 2
  have hR : 0 ≤ R := le_trans (by positivity) hXa
  unfold Good
  calc ((B - (a + b) • B).card : ℝ) ≤ (Xa + Xb + (3 • B - 2 • B)).card := by exact_mod_cast hcard
    _ ≤ Xa.card * Xb.card * (3 • B - 2 • B).card := h1
    _ ≤ R * R * (D ^ (3 + 2) * B.card) := by gcongr
    _ = R ^ 2 * D ^ 5 * B.card := by ring

/-- **Step 4, difference**: `|B − (a−b)B| ≤ R² D⁵ |B|`. -/
theorem good_sub {B : Finset (ZMod p)} (hB : B.Nonempty) {a b : ZMod p} {R D : ℝ} (hD0 : 0 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) (ha : Good B a R) (hb : Good B b R) :
    Good B (a - b) (R ^ 2 * D ^ 5) := by
  obtain ⟨Xa, hXa, hcova⟩ := cover_neg hB ha
  obtain ⟨Xb, hXb, hcovb⟩ := cover_pos hB hb
  have hsub : B - (a - b) • B ⊆ (Xa + Xb) + (3 • B - 2 • B) := by
    intro u hu
    obtain ⟨x, hx, w, hw, rfl⟩ := Finset.mem_sub.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_smul_finset.1 hw
    have h1 : -(a * y) ∈ -(a • B) :=
      Finset.mem_neg.2 ⟨a * y, Finset.mem_smul_finset.2 ⟨y, hy, rfl⟩, rfl⟩
    have h2 : b * y ∈ b • B := Finset.mem_smul_finset.2 ⟨y, hy, rfl⟩
    obtain ⟨xa, hxa, za, hza, hea⟩ := Finset.mem_add.1 (hcova h1)
    obtain ⟨xb, hxb, zb, hzb, heb⟩ := Finset.mem_add.1 (hcovb h2)
    obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := Finset.mem_sub.1 hza
    obtain ⟨c₃, hc₃, c₄, hc₄, rfl⟩ := Finset.mem_sub.1 hzb
    rw [Finset.mem_add]
    refine ⟨xa + xb, Finset.add_mem_add hxa hxb, x + c₁ + c₃ - c₂ - c₄,
      mem_three_sub_two ⟨x, hx, c₁, hc₁, c₃, hc₃, c₂, hc₂, c₄, hc₄, rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    linear_combination hea + heb
  have hcard := Finset.card_le_card hsub
  have h1 : ((Xa + Xb + (3 • B - 2 • B)).card : ℝ) ≤ Xa.card * Xb.card * (3 • B - 2 • B).card := by
    have := (Finset.card_add_le (s := Xa + Xb) (t := 3 • B - 2 • B)).trans
      (Nat.mul_le_mul_right _ (Finset.card_add_le (s := Xa) (t := Xb)))
    exact_mod_cast this
  have h3 := pluennecke hB hD0 hD 3 2
  have hR : 0 ≤ R := le_trans (by positivity) hXa
  unfold Good
  calc ((B - (a - b) • B).card : ℝ) ≤ (Xa + Xb + (3 • B - 2 • B)).card := by exact_mod_cast hcard
    _ ≤ Xa.card * Xb.card * (3 • B - 2 • B).card := h1
    _ ≤ R * R * (D ^ (3 + 2) * B.card) := by gcongr
    _ = R ^ 2 * D ^ 5 * B.card := by ring

/-- **Step 4, product**: `|B − abB| ≤ R² |B|` (Ruzsa triangle inequality through `aB`). -/
theorem good_mul {B : Finset (ZMod p)} (hB : B.Nonempty) {a b : ZMod p} {R : ℝ} (hR : 1 ≤ R)
    (ha : Good B a R) (hb : Good B b R) : Good B (a * b) (R ^ 2) := by
  by_cases ha0 : a = 0
  · subst ha0; rw [zero_mul]; exact good_zero hB (by nlinarith)
  have htri := Finset.ruzsa_triangle_inequality_sub_sub_sub B (a • B) ((a * b) • B)
  have e1 : (a • B).card = B.card := card_smul_of_ne_zero B ha0
  have e2 : (((a * b) • B) - a • B).card = (B - b • B).card := by
    rw [mul_smul, ← smul_sub_finset, card_smul_of_ne_zero _ ha0, card_sub_comm]
  rw [e1, e2] at htri
  have hn : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
  unfold Good at *
  have h' : ((B - (a * b) • B).card : ℝ) * B.card ≤ (B - a • B).card * (B - b • B).card := by
    exact_mod_cast htri
  have : ((B - (a * b) • B).card : ℝ) * B.card ≤ (R * B.card) * (R * B.card) :=
    h'.trans (by gcongr)
  nlinarith

/-- **Step 4, inverse**: `|B − a⁻¹B| = |B − aB|`. -/
theorem good_inv {B : Finset (ZMod p)} {a : ZMod p} {R : ℝ} (ha : Good B a R) : Good B a⁻¹ R := by
  by_cases ha0 : a = 0
  · subst ha0; rwa [inv_zero]
  unfold Good at *
  have : (B - a⁻¹ • B).card = (B - a • B).card := by
    have e : B - a⁻¹ • B = a⁻¹ • (a • B - B) := by
      rw [smul_sub_finset, smul_smul, inv_mul_cancel₀ ha0, one_smul]
    rw [e, card_smul_of_ne_zero _ (inv_ne_zero ha0), card_sub_comm]
  rwa [this]

end Erdos10.E0

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

/-- Collision count `N(s) = #{(x₁,y₁,x₂,y₂) ∈ B⁴ : x₁ − s y₁ = x₂ − s y₂}`. -/
noncomputable def collisions (B : Finset (ZMod p)) (s : ZMod p) : ℕ :=
  ((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.1 - s * q.1.2 = q.2.1 - s * q.2.2) |>.card

theorem energy_eq_collisions (B : Finset (ZMod p)) {s : ZMod p} (hs : s ≠ 0) :
    Finset.addEnergy B ((-s) • B) = collisions B s := by
  rw [Finset.addEnergy_eq_card_filter, collisions]
  symm
  apply Finset.card_nbij' (fun q => ((q.1.1, -s * q.1.2), (q.2.1, -s * q.2.2)))
    (fun q => ((q.1.1, (-s)⁻¹ * q.1.2), (q.2.1, (-s)⁻¹ * q.2.2)))
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he⟩ := hq
    refine ⟨⟨⟨h1, Finset.mem_smul_finset.2 ⟨_, h2, rfl⟩⟩, h3, Finset.mem_smul_finset.2 ⟨_, h4, rfl⟩⟩, ?_⟩
    linear_combination he
  · intro q hq
    simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_product] at hq ⊢
    obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he⟩ := hq
    obtain ⟨y1, hy1, e1⟩ := Finset.mem_smul_finset.1 h2
    obtain ⟨y2, hy2, e2⟩ := Finset.mem_smul_finset.1 h4
    have hs' : -s ≠ 0 := neg_ne_zero.2 hs
    refine ⟨⟨⟨h1, ?_⟩, h3, ?_⟩, ?_⟩
    · rw [← e1, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]; exact hy1
    · rw [← e2, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hs', one_mul]; exact hy2
    · have hm : s * (-s)⁻¹ = -1 := by field_simp
      rw [← mul_assoc, ← mul_assoc, hm]
      linear_combination he
  · intro q _
    have hs' : -s ≠ 0 := neg_ne_zero.2 hs
    simp only [← mul_assoc, inv_mul_cancel₀ hs', one_mul]
  · intro q _
    have hs' : -s ≠ 0 := neg_ne_zero.2 hs
    simp only [← mul_assoc, mul_inv_cancel₀ hs', one_mul]

/-- Cauchy–Schwarz: `|B|⁴ ≤ |B − sB| · N(s)` for `s ≠ 0`. -/
theorem card_pow_four_le (B : Finset (ZMod p)) {s : ZMod p} (hs : s ≠ 0) :
    B.card ^ 4 ≤ (B - s • B).card * collisions B s := by
  have h := Finset.card_sq_le_card_mul_addEnergy B ((-s) • B) (B - s • B)
  rw [energy_eq_collisions B hs] at h
  have hfull : ((B ×ˢ ((-s) • B)).filter (fun xy => xy.1 + xy.2 ∈ B - s • B)) = B ×ˢ ((-s) • B) := by
    apply Finset.filter_true_of_mem
    intro xy hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.1 hxy
    obtain ⟨y, hy', e⟩ := Finset.mem_smul_finset.1 hy
    rw [← e, smul_eq_mul]
    exact Finset.mem_sub.2 ⟨xy.1, hx, s * y, Finset.mem_smul_finset.2 ⟨y, hy', rfl⟩, by ring⟩
  rw [hfull, Finset.card_product, card_smul_of_ne_zero _ (neg_ne_zero.2 hs)] at h
  calc B.card ^ 4 = (B.card * B.card) ^ 2 := by ring
    _ ≤ _ := h

theorem collisions_le (B : Finset (ZMod p)) (s : ZMod p) :
    collisions B s ≤ B.card ^ 2 +
      (((B ×ˢ B) ×ˢ (B ×ˢ B)).filter (fun q => q.1.2 ≠ q.2.2 ∧
        q.1.1 - s * q.1.2 = q.2.1 - s * q.2.2)).card := by
  classical
  unfold collisions
  set T := (B ×ˢ B) ×ˢ (B ×ˢ B)
  have hsplit := Finset.card_filter_add_card_filter_not (s := T.filter
    (fun q => q.1.1 - s * q.1.2 = q.2.1 - s * q.2.2)) (fun q => q.1.2 = q.2.2)
  rw [← hsplit, Finset.filter_filter, Finset.filter_filter]
  apply Nat.add_le_add
  · have hsub : T.filter (fun q => (q.1.1 - s * q.1.2 = q.2.1 - s * q.2.2) ∧ q.1.2 = q.2.2) ⊆
        (B ×ˢ B).image (fun xy => ((xy.1, xy.2), (xy.1, xy.2))) := by
      intro q hq
      simp only [Finset.mem_filter, Finset.mem_product, T] at hq
      obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, he, hy⟩ := hq
      have hx : q.1.1 = q.2.1 := by rw [hy] at he; linear_combination he
      rw [Finset.mem_image]
      exact ⟨(q.1.1, q.1.2), Finset.mem_product.2 ⟨h1, h2⟩, by
        ext <;> simp [hx, hy]⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ (B ×ˢ B).card := Finset.card_image_le
      _ = B.card ^ 2 := by rw [Finset.card_product]; ring
  · apply le_of_eq
    congr 1
    ext q
    simp only [Finset.mem_filter]
    tauto

/-- **Step 6** (collision count): if `|Λ| > |B|²`, some nonzero `s ∈ Λ` has `|B − sB| ≥ |B|²/2`. -/
theorem exists_large_dilate (B : Finset (ZMod p)) (hB : B.Nonempty) (Λ : Finset (ZMod p))
    (hΛ : B.card ^ 2 < Λ.card) :
    ∃ s ∈ Λ, s ≠ 0 ∧ (B.card : ℝ) ^ 2 / 2 ≤ (B - s • B).card := by
  classical
  have hΛ' : B.card ^ 2 ≤ (Λ.erase 0).card := by
    have := Finset.pred_card_le_card_erase (s := Λ) (a := (0 : ZMod p))
    omega
  set n := B.card
  set Λ' := Λ.erase 0
  have hn : 0 < n := hB.card_pos
  have hΛ'pos : 0 < Λ'.card := lt_of_lt_of_le (by positivity) hΛ'
  set T := (B ×ˢ B) ×ˢ (B ×ˢ B)
  set Off := fun s : ZMod p => T.filter (fun q => q.1.2 ≠ q.2.2 ∧
        q.1.1 - s * q.1.2 = q.2.1 - s * q.2.2)
  -- each off-diagonal quadruple determines `s`
  have hoff : ∑ s ∈ Λ', (Off s).card ≤ n ^ 4 := by
    rw [← Finset.card_sigma]
    calc (Λ'.sigma Off).card ≤ T.card := by
          apply Finset.card_le_card_of_injOn (fun x => x.2)
          · intro x hx
            simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Off,
              Finset.mem_filter] at hx
            exact hx.2.1
          · intro x hx y hy hxy
            simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Off,
              Finset.mem_filter] at hx hy
            have e : x.2 = y.2 := hxy
            obtain ⟨-, -, hne, hx2⟩ := hx
            obtain ⟨-, -, -, hy2⟩ := hy
            rw [e] at hx2 hne
            have hd : y.2.1.2 - y.2.2.2 ≠ 0 := sub_ne_zero.2 hne
            have : x.1 * (y.2.1.2 - y.2.2.2) = y.1 * (y.2.1.2 - y.2.2.2) := by
              linear_combination hy2 - hx2
            have h1 : x.1 = y.1 := mul_right_cancel₀ hd this
            exact Sigma.ext h1 (heq_of_eq e)
      _ = n ^ 4 := by simp only [T, Finset.card_product]; ring
  -- averaging
  have hsum : ∑ s ∈ Λ', (collisions B s : ℝ) ≤ ∑ s ∈ Λ', ((n : ℝ) ^ 2 + (n : ℝ) ^ 4 / Λ'.card) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
    have h1 : ∑ s ∈ Λ', (collisions B s : ℝ) ≤ ∑ s ∈ Λ', ((n : ℝ) ^ 2 + (Off s).card) :=
      Finset.sum_le_sum fun s _ => by exact_mod_cast collisions_le B s
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have h2 : ∑ s ∈ Λ', ((Off s).card : ℝ) ≤ (n : ℝ) ^ 4 := by exact_mod_cast hoff
    have hc : (0 : ℝ) < Λ'.card := by exact_mod_cast hΛ'pos
    calc _ ≤ _ := h1
      _ ≤ (Λ'.card : ℝ) * (n : ℝ) ^ 2 + (n : ℝ) ^ 4 := by linarith
      _ = _ := by field_simp
  obtain ⟨s, hs, hle⟩ := Finset.exists_le_of_sum_le (Finset.card_pos.1 hΛ'pos) hsum
  have hs0 : s ≠ 0 := Finset.ne_of_mem_erase hs
  refine ⟨s, Finset.mem_of_mem_erase hs, hs0, ?_⟩
  have hc : (n : ℝ) ^ 2 ≤ Λ'.card := by exact_mod_cast hΛ'
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hle2 : (collisions B s : ℝ) ≤ 2 * (n : ℝ) ^ 2 := by
    have : (n : ℝ) ^ 4 / Λ'.card ≤ (n : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by linarith [pow_pos hnR 2])]
      nlinarith [pow_pos hnR 2]
    linarith
  have h4 : ((n : ℝ)) ^ 4 ≤ (B - s • B).card * (collisions B s : ℝ) := by
    exact_mod_cast card_pow_four_le B hs0
  have hpos : (0 : ℝ) < collisions B s := by
    have : (0 : ℝ) < (n : ℝ) ^ 4 := by positivity
    by_contra h
    push_neg at h
    have : ((B - s • B).card : ℝ) * collisions B s ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have : (n : ℝ) ^ 4 ≤ (B - s • B).card * (2 * (n : ℝ) ^ 2) :=
    h4.trans (by gcongr)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  nlinarith [pow_pos hnR 2]

end Erdos10.E0

namespace Erdos10.E0

open Finset
open scoped Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem good_sub' {B : Finset (ZMod p)} (hB : B.Nonempty) {a b : ZMod p} {M D : ℝ} (hD1 : 1 ≤ D)
    (hDM : D ≤ M) (hD : ((B - B).card : ℝ) ≤ D * B.card) (ha : Good B a M) (hb : Good B b M) :
    Good B (a - b) (M ^ 7) := by
  refine (good_sub hB (by linarith) hD ha hb).mono ?_
  have hM : 1 ≤ M := hD1.trans hDM
  calc M ^ 2 * D ^ 5 ≤ M ^ 2 * M ^ 5 := by gcongr
    _ = M ^ 7 := by ring

theorem good_add' {B : Finset (ZMod p)} (hB : B.Nonempty) {a b : ZMod p} {M D : ℝ} (hD1 : 1 ≤ D)
    (hDM : D ≤ M) (hD : ((B - B).card : ℝ) ≤ D * B.card) (ha : Good B a M) (hb : Good B b M) :
    Good B (a + b) (M ^ 7) := by
  refine (good_add hB (by linarith) hD ha hb).mono ?_
  have hM : 1 ≤ M := hD1.trans hDM
  calc M ^ 2 * D ^ 5 ≤ M ^ 2 * M ^ 5 := by gcongr
    _ = M ^ 7 := by ring

/-- The ratio set `{(s₁ − s₂)/(s₃ − s₄) : s_i ∈ S, s₃ ≠ s₄}`. -/
noncomputable def ratioSet (S : Finset (ZMod p)) : Finset (ZMod p) :=
  (((S ×ˢ S) ×ˢ (S ×ˢ S)).filter (fun q => q.2.1 ≠ q.2.2)).image
    (fun q => (q.1.1 - q.1.2) * (q.2.1 - q.2.2)⁻¹)

theorem ratio_good {B : Finset (ZMod p)} (hB : B.Nonempty) {M D : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ M)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) {S : Finset (ZMod p)} (hS : ∀ s ∈ S, Good B s M) :
    ∀ x ∈ ratioSet S, Good B x (M ^ 14) := by
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hx
  simp only [Finset.mem_filter, Finset.mem_product] at hq
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, -⟩ := hq
  have hM : 1 ≤ M := hD1.trans hDM
  have e1 := good_sub' hB hD1 hDM hD (hS _ h1) (hS _ h2)
  have e2 := good_inv (good_sub' hB hD1 hDM hD (hS _ h3) (hS _ h4))
  have := good_mul hB (one_le_pow₀ hM) e1 e2
  rwa [← pow_mul] at this

/-- **Step 5** (one round): either every scalar is good at level `M¹⁴`, or the scalar set can be
squared at level `M¹³⁷²`. -/
theorem growth {B : Finset (ZMod p)} (hB : B.Nonempty) {M D : ℝ} (hD1 : 1 ≤ D) (hDM : D ≤ M)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) (S : Finset (ZMod p)) (hS2 : 2 ≤ S.card)
    (hS : ∀ s ∈ S, Good B s M) :
    (∀ x : ZMod p, Good B x (M ^ 14)) ∨
      ∃ S' : Finset (ZMod p), S'.card = S.card ^ 2 ∧ ∀ s ∈ S', Good B s (M ^ 1372) := by
  classical
  have hM : 1 ≤ M := hD1.trans hDM
  by_cases hall : ∀ x : ZMod p, x ∈ ratioSet S
  · exact Or.inl fun x => ratio_good hB hD1 hDM hD hS x (hall x)
  right
  push_neg at hall
  obtain ⟨s₃, hs₃, s₄, hs₄, h34⟩ := Finset.one_lt_card.1 hS2
  have h0 : (0 : ZMod p) ∈ ratioSet S := by
    refine Finset.mem_image.2 ⟨((s₃, s₃), (s₃, s₄)), ?_, by simp⟩
    simp [hs₃, hs₄, h34]
  have hxi : ∃ ξ ∈ ratioSet S, ξ + 1 ∉ ratioSet S := by
    by_contra hcon
    push_neg at hcon
    have hk : ∀ k : ℕ, (k : ZMod p) ∈ ratioSet S := by
      intro k
      induction k with
      | zero => simpa using h0
      | succ k ih => push_cast; exact hcon _ ih
    obtain ⟨x, hx⟩ := hall
    exact hx (by have := hk x.val; rwa [ZMod.natCast_zmod_val] at this)
  obtain ⟨ξ, hξ, hξ1⟩ := hxi
  set c := ξ + 1
  refine ⟨(S ×ˢ S).image (fun q => q.1 + c * q.2), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_product, sq]
    intro x hx y hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
    simp only at hxy
    by_cases h2 : x.2 = y.2
    · have h1 : x.1 = y.1 := by rw [h2] at hxy; linear_combination hxy
      exact Prod.ext h1 h2
    · exfalso
      apply hξ1
      have hd : x.2 - y.2 ≠ 0 := sub_ne_zero.2 h2
      have : c = (y.1 - x.1) * (x.2 - y.2)⁻¹ := by
        field_simp
        linear_combination hxy
      rw [this]
      exact Finset.mem_image.2 ⟨((y.1, x.1), (x.2, y.2)), by simp [hx, hy, h2], rfl⟩
  · intro s hs
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hs
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hq
    have hξg : Good B ξ (M ^ 14) := ratio_good hB hD1 hDM hD hS ξ hξ
    have hM14 : D ≤ M ^ 14 := hDM.trans (le_self_pow₀ hM (by norm_num))
    have hc : Good B c ((M ^ 14) ^ 7) :=
      good_add' hB hD1 hM14 hD hξg ((good_one hD).mono hM14)
    rw [← pow_mul] at hc
    have hM98 : M ≤ M ^ 98 := le_self_pow₀ hM (by norm_num)
    have hcs : Good B (c * q.2) ((M ^ 98) ^ 2) :=
      good_mul hB (one_le_pow₀ hM) hc ((hS _ h2).mono hM98)
    rw [← pow_mul] at hcs
    have hM196 : M ≤ M ^ 196 := le_self_pow₀ hM (by norm_num)
    have hfin := good_add' hB hD1 (hDM.trans hM196) hD ((hS _ h1).mono hM196) hcs
    rw [← pow_mul] at hfin
    exact hfin.mono (pow_le_pow_right₀ hM (by norm_num))

/-- **Step 5** iterated `J` times. -/
theorem iterate_growth {B : Finset (ZMod p)} (hB : B.Nonempty) {D : ℝ} (hD1 : 1 ≤ D)
    (hD : ((B - B).card : ℝ) ≤ D * B.card) :
    ∀ (J : ℕ) (M : ℝ), D ≤ M → ∀ S : Finset (ZMod p), 2 ≤ S.card → (∀ s ∈ S, Good B s M) →
      (∀ x : ZMod p, Good B x (M ^ (14 * 1372 ^ J))) ∨
        ∃ S' : Finset (ZMod p), S.card ^ (2 ^ J) ≤ S'.card ∧ ∀ s ∈ S', Good B s (M ^ (1372 ^ J)) := by
  intro J
  induction J with
  | zero =>
    intro M _ S _ hS
    right; exact ⟨S, by simp, fun s hs => by simpa using hS s hs⟩
  | succ J ih =>
    intro M hDM S hS2 hS
    have hM : 1 ≤ M := hD1.trans hDM
    rcases ih M hDM S hS2 hS with hl | ⟨S', hS', hS'g⟩
    · left
      intro x
      exact (hl x).mono (pow_le_pow_right₀ hM (by
        apply Nat.mul_le_mul_left; exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)))
    · have hS'2 : 2 ≤ S'.card := by
        refine le_trans ?_ hS'
        calc 2 ≤ S.card := hS2
          _ ≤ S.card ^ (2 ^ J) := Nat.le_self_pow (by positivity) _
      have hDM' : D ≤ M ^ (1372 ^ J) := hDM.trans (le_self_pow₀ hM (by positivity))
      rcases growth hB hD1 hDM' hD S' hS'2 hS'g with hl | ⟨S'', hS'', hS''g⟩
      · left
        intro x
        have := hl x
        rw [← pow_mul] at this
        exact this.mono (pow_le_pow_right₀ hM (by rw [pow_succ]; nlinarith [Nat.one_le_pow J 1372 (by norm_num)]))
      · right
        refine ⟨S'', ?_, fun s hs => ?_⟩
        · rw [hS'', pow_succ, pow_mul]
          exact Nat.pow_le_pow_left hS' 2
        · have := hS''g s hs
          rwa [← pow_mul, ← pow_succ] at this

end Erdos10.E0
