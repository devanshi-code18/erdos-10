import E2.AtomEnergy
import E2.Atom

/-!
# Theorem 9.9 `thm:cong-10000`: the peeling step

`Good p r x`: `2^{x₁} + 2^{x₂} + 2^{x₃} ≢ r (mod p)`.
`lift` (one removal of the paper's peeling): let `R` be the remaining primes and `A` the removed
ones, `M` a step with `2^M ≡ 1 (mod p)` for `p ∈ R` (the exponents are fixed modulo `M`), and for
`p ∈ A` let `h_p = 2^M` have `h_p^{D_p} = 1`, `D_p ∣ m`. If for each `p ∈ A` three independent
uniform elements of cosets of `⟨h_p⟩` hit any given residue in at most `β_p D_p³` of the `D_p³`
cases, and `Σ_{p ∈ A} β_p < 1`, then every triple good on `R` lifts (`xᵢ + M λᵢ`) to a triple good on
`R ∪ A`. Kernel proofs.
-/

open Finset

namespace Erdos10.E2.Cong

open Erdos10.E2.AtomEnergy

/-- `2^{x₁} + 2^{x₂} + 2^{x₃} ≢ r (mod p)`. -/
def Good (p r : ℕ) (x : ℕ × ℕ × ℕ) : Prop :=
  (2 : ZMod p) ^ x.1 + 2 ^ x.2.1 + 2 ^ x.2.2 ≠ (r : ZMod p)

instance (p r : ℕ) : DecidablePred (Good p r) := fun x => by unfold Good; infer_instance

/-- `Fin (t * D) ≃ Fin t × Fin D`, `λ ↦ (λ / D, λ % D)`. -/
theorem card_mod3 (t D : ℕ) (hD : 0 < D) (P : ℕ → ℕ → ℕ → Prop) [∀ a b c, Decidable (P a b c)] :
    (univ.filter fun l : Fin (t * D) × Fin (t * D) × Fin (t * D) =>
        P (l.1 % D) (l.2.1 % D) (l.2.2 % D)).card =
      t ^ 3 * (univ.filter fun k : Fin D × Fin D × Fin D => P k.1 k.2.1 k.2.2).card := by
  let e : Fin (t * D) ≃ Fin t × Fin D := finProdFinEquiv.symm
  have he : ∀ l : Fin (t * D), ((e l).2 : ℕ) = l % D := by
    intro l
    have h := finProdFinEquiv_apply_val (e l)
    simp only [e, Equiv.apply_symm_apply] at h
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (e l).2.isLt]
  have h1 : (univ.filter fun l : Fin (t * D) × Fin (t * D) × Fin (t * D) =>
        P (l.1 % D) (l.2.1 % D) (l.2.2 % D)).card =
      (univ.filter fun uk : (Fin t × Fin t × Fin t) × (Fin D × Fin D × Fin D) =>
        P uk.2.1 uk.2.2.1 uk.2.2.2).card := by
    apply card_filter_equiv
      ⟨fun l => (((e l.1).1, (e l.2.1).1, (e l.2.2).1), ((e l.1).2, (e l.2.1).2, (e l.2.2).2)),
       fun uk => (e.symm (uk.1.1, uk.2.1), e.symm (uk.1.2.1, uk.2.2.1), e.symm (uk.1.2.2, uk.2.2.2)),
       fun l => by simp, fun uk => by simp⟩
    intro l
    simp only [Equiv.coe_fn_mk, he]
  rw [h1]
  have h2 : (univ.filter fun uk : (Fin t × Fin t × Fin t) × (Fin D × Fin D × Fin D) =>
        P uk.2.1 uk.2.2.1 uk.2.2.2) =
      (univ : Finset (Fin t × Fin t × Fin t)) ×ˢ
        (univ.filter fun k : Fin D × Fin D × Fin D => P k.1 k.2.1 k.2.2) := by
    ext ⟨u, k⟩; simp
  rw [h2, Finset.card_product, Finset.card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin]
  ring

theorem card_mod3' (m D : ℕ) (hD : 0 < D) (hm : D ∣ m) (P : ℕ → ℕ → ℕ → Prop)
    [∀ a b c, Decidable (P a b c)] :
    (univ.filter fun l : Fin m × Fin m × Fin m => P (l.1 % D) (l.2.1 % D) (l.2.2 % D)).card =
      (m / D) ^ 3 * (univ.filter fun k : Fin D × Fin D × Fin D => P k.1 k.2.1 k.2.2).card := by
  have hmt : m = m / D * D := (Nat.div_mul_cancel hm).symm
  rw [← card_mod3 (m / D) D hD P]
  apply card_filter_equiv
    ⟨fun l => (Fin.cast hmt l.1, Fin.cast hmt l.2.1, Fin.cast hmt l.2.2),
     fun l => (Fin.cast hmt.symm l.1, Fin.cast hmt.symm l.2.1, Fin.cast hmt.symm l.2.2),
     fun l => by simp, fun l => by simp⟩
  intro l; simp

theorem pow_mod_of_pow_eq_one {G : Type*} [Monoid G] (h : G) (D n : ℕ) (hD : h ^ D = 1) :
    h ^ n = h ^ (n % D) := by
  conv_lhs => rw [← Nat.div_add_mod n D, pow_add, pow_mul, hD, one_pow, one_mul]

theorem two_ne_zero_of_odd (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h0
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)

/-- The bad lifts at a removed prime: `(m/D)³ · N3`. -/
theorem card_bad (p : ℕ) [Fact p.Prime] (r M m D : ℕ) (x : ℕ × ℕ × ℕ) (hD : 0 < D) (hm : D ∣ m)
    (hpow : ((2 : ZMod p) ^ M) ^ D = 1) :
    (univ.filter fun l : Fin m × Fin m × Fin m =>
        ¬ Good p r (x.1 + M * l.1, x.2.1 + M * l.2.1, x.2.2 + M * l.2.2)).card =
      (m / D) ^ 3 * N3 D ((2 : ZMod p) ^ M) (2 ^ x.1) (2 ^ x.2.1) (2 ^ x.2.2) (r : ZMod p) := by
  have key := card_mod3' m D hD hm (fun a b c => (2 : ZMod p) ^ x.1 * ((2 : ZMod p) ^ M) ^ a +
    2 ^ x.2.1 * ((2 : ZMod p) ^ M) ^ b + 2 ^ x.2.2 * ((2 : ZMod p) ^ M) ^ c = (r : ZMod p))
  unfold N3
  rw [← key]
  congr 1
  ext l
  simp only [mem_filter, mem_univ, true_and, Good, not_not]
  rw [← pow_mod_of_pow_eq_one _ D _ hpow, ← pow_mod_of_pow_eq_one _ D _ hpow,
    ← pow_mod_of_pow_eq_one _ D _ hpow]
  simp only [pow_add, pow_mul]

/-- **The peeling step.** -/
theorem lift (R A : Finset ℕ) (rr : ℕ → ℕ) (M m : ℕ) (D : ℕ → ℕ) (β : ℕ → ℚ) (hm : 0 < m)
    (hR : ∀ p ∈ R, (2 : ZMod p) ^ M = 1)
    (hAp : ∀ p ∈ A, p.Prime ∧ p ≠ 2)
    (hD : ∀ p ∈ A, 0 < D p ∧ D p ∣ m)
    (hpow : ∀ p ∈ A, ((2 : ZMod p) ^ M) ^ D p = 1)
    (hβ : ∀ p ∈ A, ∀ (_ : Fact p.Prime) (c₁ c₂ c₃ r : ZMod p), c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      (N3 (D p) ((2 : ZMod p) ^ M) c₁ c₂ c₃ r : ℚ) ≤ β p * (D p : ℚ) ^ 3)
    (hsum : ∑ p ∈ A, β p < 1)
    (x : ℕ × ℕ × ℕ) (hx : ∀ p ∈ R, Good p (rr p) x) :
    ∃ y : ℕ × ℕ × ℕ, ∀ p ∈ R ∪ A, Good p (rr p) y := by
  -- bad sets
  let B : ℕ → Finset (Fin m × Fin m × Fin m) := fun p => univ.filter fun l =>
    ¬ Good p (rr p) (x.1 + M * l.1, x.2.1 + M * l.2.1, x.2.2 + M * l.2.2)
  have hB : ∀ p ∈ A, ((B p).card : ℚ) ≤ β p * (m : ℚ) ^ 3 := by
    intro p hp
    have hF : Fact p.Prime := ⟨(hAp p hp).1⟩
    have h2 := two_ne_zero_of_odd p (hAp p hp).2
    have := card_bad p (rr p) M m (D p) x (hD p hp).1 (hD p hp).2 (hpow p hp)
    simp only [B]
    rw [this]
    have hb := hβ p hp hF (2 ^ x.1) (2 ^ x.2.1) (2 ^ x.2.2) (rr p) (pow_ne_zero _ h2)
      (pow_ne_zero _ h2) (pow_ne_zero _ h2)
    have hmD : ((m / D p : ℕ) : ℚ) * (D p : ℚ) = m := by
      exact_mod_cast Nat.div_mul_cancel (hD p hp).2
    push_cast
    calc ((m / D p : ℕ) : ℚ) ^ 3 * (N3 (D p) ((2 : ZMod p) ^ M) (2 ^ x.1) (2 ^ x.2.1) (2 ^ x.2.2)
          (rr p : ZMod p) : ℚ)
        ≤ ((m / D p : ℕ) : ℚ) ^ 3 * (β p * (D p : ℚ) ^ 3) := by gcongr
      _ = β p * (((m / D p : ℕ) : ℚ) * (D p : ℚ)) ^ 3 := by ring
      _ = β p * (m : ℚ) ^ 3 := by rw [hmD]
  have hex : ∃ l : Fin m × Fin m × Fin m, ∀ p ∈ A, l ∉ B p := by
    by_contra hcon
    simp only [not_exists, not_forall, not_not] at hcon
    have hsub : (univ : Finset (Fin m × Fin m × Fin m)) ⊆ A.biUnion B := by
      intro l _
      obtain ⟨p, hp, hl⟩ := hcon l
      exact Finset.mem_biUnion.mpr ⟨p, hp, hl⟩
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_biUnion_le (s := A) (t := B)
    have h3 : ((univ : Finset (Fin m × Fin m × Fin m)).card : ℚ) = (m : ℚ) ^ 3 := by
      simp [Finset.card_univ]; ring
    have h4 : ((A.biUnion B).card : ℚ) ≤ ∑ p ∈ A, ((B p).card : ℚ) := by exact_mod_cast h2
    have h5 : ∑ p ∈ A, ((B p).card : ℚ) ≤ ∑ p ∈ A, β p * (m : ℚ) ^ 3 := Finset.sum_le_sum hB
    have h6 : ((univ : Finset (Fin m × Fin m × Fin m)).card : ℚ) ≤ ((A.biUnion B).card : ℚ) := by
      exact_mod_cast h1
    rw [← Finset.sum_mul] at h5
    have hm3 : (0 : ℚ) < (m : ℚ) ^ 3 := by positivity
    nlinarith
  obtain ⟨l, hl⟩ := hex
  refine ⟨(x.1 + M * l.1, x.2.1 + M * l.2.1, x.2.2 + M * l.2.2), ?_⟩
  intro p hp
  rcases Finset.mem_union.mp hp with hpR | hpA
  · have h := hR p hpR
    have := hx p hpR
    unfold Good at this ⊢
    simp only [pow_add, pow_mul, h, one_pow, mul_one]
    exact this
  · have := hl p hpA
    simp only [B, mem_filter, mem_univ, true_and, not_not] at this
    exact this

/-! ## The three atom bounds as `β` -/

section Beta

variable {p : ℕ} [hp : Fact p.Prime]

theorem inj_of_orderOf (h : ZMod p) (D : ℕ) (hD : orderOf h = D) :
    Function.Injective (fun k : Fin D => h ^ (k : ℕ)) := by
  intro a b hab
  apply Fin.ext
  exact pow_injOn_Iio_orderOf (x := h) (by simp [hD]) (by simp [hD]) hab

/-- `β = 1/D`. -/
theorem beta_inv (h : ZMod p) (D : ℕ) (hD : orderOf h = D) (hD0 : 0 < D) (c₁ c₂ c₃ r : ZMod p)
    (hc₃ : c₃ ≠ 0) : (N3 D h c₁ c₂ c₃ r : ℚ) ≤ (1 / (D : ℚ)) * (D : ℚ) ^ 3 := by
  have := N3_le_sq (inj_of_orderOf h D hD) c₁ c₂ c₃ r hc₃
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD0
  calc (N3 D h c₁ c₂ c₃ r : ℚ) ≤ (D : ℚ) ^ 2 := by exact_mod_cast this
    _ = (1 / (D : ℚ)) * (D : ℚ) ^ 3 := by field_simp

/-- `β = (⌊√(E·D·10²⁰)⌋ + 1)/(D³·10¹⁰)`. -/
theorem beta_energy (h : ZMod p) (D : ℕ) (hD : orderOf h = D) (hD0 : 0 < D) (c₁ c₂ c₃ r : ZMod p)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (N3 D h c₁ c₂ c₃ r : ℚ) ≤
      ((Nat.sqrt (En D h * D * 10 ^ 20) + 1 : ℕ) / ((D : ℚ) ^ 3 * 10 ^ 10)) * (D : ℚ) ^ 3 := by
  have h1 := N3_sq_le (inj_of_orderOf h D hD) c₁ c₂ c₃ r hc₁ hc₂ hc₃
  have h2 : N3 D h c₁ c₂ c₃ r * 10 ^ 10 ≤ Nat.sqrt (En D h * D * 10 ^ 20) := by
    apply Nat.le_sqrt.mpr
    calc N3 D h c₁ c₂ c₃ r * 10 ^ 10 * (N3 D h c₁ c₂ c₃ r * 10 ^ 10)
        = N3 D h c₁ c₂ c₃ r ^ 2 * 10 ^ 20 := by ring
      _ ≤ D * En D h * 10 ^ 20 := Nat.mul_le_mul_right _ h1
      _ = En D h * D * 10 ^ 20 := by ring
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD0
  have h3 : (N3 D h c₁ c₂ c₃ r : ℚ) * 10 ^ 10 ≤ (Nat.sqrt (En D h * D * 10 ^ 20) + 1 : ℕ) := by
    have := Nat.le_succ_of_le h2
    exact_mod_cast this
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [pow_pos hD' 3]

theorem eq_neg_one_of_orderOf_two (h : ZMod p) (hD : orderOf h = 2) : h = -1 := by
  have h2 : h ^ 2 = 1 := by rw [← hD]; exact pow_orderOf_eq_one h
  have h1 : h ≠ 1 := by
    intro h1; rw [h1, orderOf_one] at hD; exact absurd hD (by norm_num)
  have : (h - 1) * (h + 1) = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd (by linear_combination h') h1
  · linear_combination h'

/-- `β = 3/8` for `D = 2`. -/
theorem beta_two (hp2 : p ≠ 2) (h : ZMod p) (hD : orderOf h = 2) (c₁ c₂ c₃ r : ZMod p)
    (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (hc₃ : c₃ ≠ 0) :
    (N3 2 h c₁ c₂ c₃ r : ℚ) ≤ (3 / 8 : ℚ) * (2 : ℚ) ^ 3 := by
  have hh := eq_neg_one_of_orderOf_two h hD
  have e : Fin 2 ≃ Bool := ⟨fun k => decide (k = 0), fun b => if b then 0 else 1,
    by decide, by decide⟩
  have hsg : ∀ k : Fin 2, (-1 : ZMod p) ^ (k : ℕ) = Erdos10.E2.Atom.sg (decide (k = 0)) := by
    intro k; fin_cases k <;> simp [Erdos10.E2.Atom.sg]
  have hc : N3 2 h c₁ c₂ c₃ r = ((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun e => Erdos10.E2.Atom.sg e.1 * c₁ + Erdos10.E2.Atom.sg e.2.1 * c₂ +
        Erdos10.E2.Atom.sg e.2.2 * c₃ = r)).card := by
    unfold N3
    apply card_filter_equiv
      ⟨fun k => (decide (k.1 = 0), decide (k.2.1 = 0), decide (k.2.2 = 0)),
       fun b => (if b.1 then 0 else 1, if b.2.1 then 0 else 1, if b.2.2 then 0 else 1),
       by intro k; obtain ⟨a, b, c⟩ := k; fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl,
       by intro b; obtain ⟨a, b, c⟩ := b; cases a <;> cases b <;> cases c <;> rfl⟩
    intro k
    simp only [Equiv.coe_fn_mk, hh, hsg]
    constructor <;> intro h' <;> linear_combination h'
  have := Erdos10.E2.Atom.atom_two hp2 c₁ c₂ c₃ r hc₁ hc₂ hc₃
  rw [hc]
  have : ((((Finset.univ : Finset (Bool × Bool × Bool)).filter
      (fun e => Erdos10.E2.Atom.sg e.1 * c₁ + Erdos10.E2.Atom.sg e.2.1 * c₂ +
        Erdos10.E2.Atom.sg e.2.2 * c₃ = r)).card : ℕ) : ℚ) ≤ 3 := by exact_mod_cast this
  linarith

end Beta

end Erdos10.E2.Cong
