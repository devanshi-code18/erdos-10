import E9.Atom
import E9.Pock
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`: lifting a triple past one group of primes

Fix `x = (x₁, x₂, x₃)` and a modulus `M`. For a prime `p`, `g = 2^M` in `ZMod p` has some order `d`;
along the lifts `x + M j`, `j ∈ [0, K)³` with `d ∣ K`, the three terms `2^{xᵢ + M jᵢ} = 2^{xᵢ} g^{jᵢ}`
run over the coset `2^{xᵢ} H`, `H = ⟨g⟩` of order `d`, each element `(K/d)` times. So the number of
lifts with `2^{a} + 2^{b} + 2^{c} ≡ ρ` is `(K/d)³ N(ρ)` with `N` the atom count of `Atom.lean`
(`lift_count`), and `N ≤ min(d², ⌊√(d E(H))⌋)`.
-/

namespace Erdos10.E9.Three

open Finset Erdos10.E9.Atom

theorem card_range_mod3 (K d : ℕ) (hd : 0 < d) (hdK : d ∣ K) (Q : ℕ × ℕ × ℕ → Prop)
    [DecidablePred Q] :
    ((range K ×ˢ range K ×ˢ range K).filter
        fun j => Q (j.1 % d, j.2.1 % d, j.2.2 % d)).card =
      (K / d) ^ 3 * ((range d ×ˢ range d ×ˢ range d).filter Q).card := by
  have hK : K = K / d * d := (Nat.div_mul_cancel hdK).symm
  have key : ((range K ×ˢ range K ×ˢ range K).filter
        fun j => Q (j.1 % d, j.2.1 % d, j.2.2 % d)).card =
      ((range (K / d) ×ˢ range (K / d) ×ˢ range (K / d)) ×ˢ
        ((range d ×ˢ range d ×ˢ range d).filter Q)).card := by
    apply card_nbij' (fun j => ((j.1 / d, j.2.1 / d, j.2.2 / d), (j.1 % d, j.2.1 % d, j.2.2 % d)))
      (fun u => (u.1.1 * d + u.2.1, u.1.2.1 * d + u.2.2.1, u.1.2.2 * d + u.2.2.2))
    · intro j hj
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hj ⊢
      refine ⟨⟨?_, ?_, ?_⟩, ⟨Nat.mod_lt _ hd, Nat.mod_lt _ hd, Nat.mod_lt _ hd⟩, hj.2⟩ <;>
        exact Nat.div_lt_div_of_lt_of_dvd hdK (by tauto)
    · intro u hu
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hu ⊢
      obtain ⟨⟨h1, h2, h3⟩, ⟨i1, i2, i3⟩, hq⟩ := hu
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [hK]; nlinarith
      · rw [hK]; nlinarith
      · rw [hK]; nlinarith
      · simp only [Nat.mul_add_mod_of_lt i1, Nat.mul_add_mod_of_lt i2, Nat.mul_add_mod_of_lt i3]
        convert hq using 2
    · intro j _
      simp only [Nat.div_add_mod']
    · rintro ⟨⟨u1, u2, u3⟩, i1, i2, i3⟩ hu
      simp only [mem_coe, mem_filter, mem_product, mem_range] at hu
      obtain ⟨_, ⟨h1, h2, h3⟩, _⟩ := hu
      have e1 : ∀ u i : ℕ, i < d → (u * d + i) / d = u := fun u i hi => by
        rw [show u * d + i = i + u * d by ring, Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt hi,
          zero_add]
      have e2 : ∀ u i : ℕ, i < d → (u * d + i) % d = i := fun u i hi => by
        rw [show u * d + i = i + u * d by ring, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
      simp only [e1 _ _ h1, e1 _ _ h2, e1 _ _ h3, e2 _ _ h1, e2 _ _ h2, e2 _ _ h3]
  rw [key, card_product, card_product, card_product, card_range]; ring

variable {p : ℕ} [Fact p.Prime]

/-- `H = {g^i : i < d}`. -/
def cyc (g : ZMod p) (d : ℕ) : Finset (ZMod p) := (range d).image (g ^ ·)

theorem card_cyc (g : ZMod p) (d : ℕ) (hd : orderOf g = d) : (cyc g d).card = d := by
  rw [cyc, card_image_of_injOn, card_range]
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj
  exact pow_injOn_Iio_orderOf (by rw [hd]; exact hi) (by rw [hd]; exact hj) hij

theorem lift_count (M K d x₁ x₂ x₃ : ℕ) (ρ : ZMod p) (hd : orderOf ((2 : ZMod p) ^ M) = d)
    (hd0 : 0 < d) (hdK : d ∣ K) :
    ((range K ×ˢ range K ×ˢ range K).filter fun j =>
        (2 : ZMod p) ^ (x₁ + M * j.1) + 2 ^ (x₂ + M * j.2.1) + 2 ^ (x₃ + M * j.2.2) = ρ).card =
      (K / d) ^ 3 * atom (cyc ((2 : ZMod p) ^ M) d) (2 ^ x₁) (2 ^ x₂) (2 ^ x₃) ρ := by
  set g : ZMod p := 2 ^ M with hg
  have hpow : ∀ x j : ℕ, (2 : ZMod p) ^ (x + M * j) = 2 ^ x * g ^ (j % d) := by
    intro x j; rw [pow_add, pow_mul, ← hg, ← hd, pow_mod_orderOf]
  have hfilt : ((range K ×ˢ range K ×ˢ range K).filter fun j =>
        (2 : ZMod p) ^ (x₁ + M * j.1) + 2 ^ (x₂ + M * j.2.1) + 2 ^ (x₃ + M * j.2.2) = ρ) =
      (range K ×ˢ range K ×ˢ range K).filter fun j =>
        (fun i : ℕ × ℕ × ℕ => (2 : ZMod p) ^ x₁ * g ^ i.1 + 2 ^ x₂ * g ^ i.2.1 +
          2 ^ x₃ * g ^ i.2.2 = ρ) (j.1 % d, j.2.1 % d, j.2.2 % d) := by
    apply filter_congr; intro j _; simp only [hpow]
  rw [hfilt]
  refine (card_range_mod3 K d hd0 hdK (fun i : ℕ × ℕ × ℕ => (2 : ZMod p) ^ x₁ * g ^ i.1 +
    2 ^ x₂ * g ^ i.2.1 + 2 ^ x₃ * g ^ i.2.2 = ρ)).trans ?_
  congr 1
  unfold atom
  apply card_bij (fun i _ => (g ^ i.2.2, g ^ i.1, g ^ i.2.1))
  · intro i hi
    simp only [mem_filter, mem_product, mem_range] at hi
    simp only [mem_filter, mem_product, cyc, mem_image, mem_range]
    refine ⟨⟨⟨i.2.2, hi.1.2.2, rfl⟩, ⟨i.1, hi.1.1, rfl⟩, ⟨i.2.1, hi.1.2.1, rfl⟩⟩, ?_⟩
    rw [← hi.2]
  · intro i hi i' hi' h
    simp only [mem_filter, mem_product, mem_range] at hi hi'
    simp only [Prod.mk.injEq] at h
    have inj : ∀ a b : ℕ, a < d → b < d → g ^ a = g ^ b → a = b := fun a b ha hb hab =>
      pow_injOn_Iio_orderOf (by rw [hd]; exact ha) (by rw [hd]; exact hb) hab
    exact Prod.ext (inj _ _ hi.1.1 hi'.1.1 h.2.1)
      (Prod.ext (inj _ _ hi.1.2.1 hi'.1.2.1 h.2.2) (inj _ _ hi.1.2.2 hi'.1.2.2 h.1))
  · intro t ht
    simp only [mem_filter, mem_product, cyc, mem_image, mem_range] at ht
    obtain ⟨⟨⟨c, hc, hc'⟩, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, heq⟩ := ht
    refine ⟨(a, b, c), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_range]
      refine ⟨⟨ha, hb, hc⟩, ?_⟩
      rw [← heq, ← ha', ← hb', ← hc']
    · simp only [ha', hb', hc']

/-- Bound on one prime's bad lifts: `#bad · d³ ≤ K³ · A` for any `A` bounding the atom. -/
theorem lift_bad_le (hp2 : p ≠ 2) (M K d x₁ x₂ x₃ : ℕ) (ρ : ZMod p) (hd : orderOf ((2 : ZMod p) ^ M) = d)
    (hd0 : 0 < d) (hdK : d ∣ K) (A : ℕ)
    (hA : ∀ c₁ c₂ c₃ r : ZMod p, c₁ ≠ 0 → c₂ ≠ 0 → c₃ ≠ 0 →
      atom (cyc ((2 : ZMod p) ^ M) d) c₁ c₂ c₃ r ≤ A) :
    ((range K ×ˢ range K ×ˢ range K).filter fun j =>
        (2 : ZMod p) ^ (x₁ + M * j.1) + 2 ^ (x₂ + M * j.2.1) + 2 ^ (x₃ + M * j.2.2) = ρ).card *
      d ^ 3 ≤ K ^ 3 * A := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp this)
  rw [lift_count M K d x₁ x₂ x₃ ρ hd hd0 hdK]
  have hKd : K = K / d * d := (Nat.div_mul_cancel hdK).symm
  have := hA (2 ^ x₁) (2 ^ x₂) (2 ^ x₃) ρ (pow_ne_zero _ h2) (pow_ne_zero _ h2) (pow_ne_zero _ h2)
  calc (K / d) ^ 3 * atom (cyc ((2 : ZMod p) ^ M) d) (2 ^ x₁) (2 ^ x₂) (2 ^ x₃) ρ * d ^ 3
      = (K / d * d) ^ 3 * atom (cyc ((2 : ZMod p) ^ M) d) (2 ^ x₁) (2 ^ x₂) (2 ^ x₃) ρ := by ring
    _ ≤ (K / d * d) ^ 3 * A := Nat.mul_le_mul_left _ this
    _ = K ^ 3 * A := by rw [← hKd]

theorem mem_cyc_iff (g : ZMod p) (d : ℕ) (hd : orderOf g = d) (hd0 : 0 < d) (x : ZMod p) :
    x ∈ cyc g d ↔ x ^ d = 1 := by
  constructor
  · intro hx
    simp only [cyc, mem_image, mem_range] at hx
    obtain ⟨i, _, rfl⟩ := hx
    rw [← pow_mul, mul_comm, pow_mul, ← hd, pow_orderOf_eq_one, one_pow]
  · intro hx
    have : NeZero d := ⟨hd0.ne'⟩
    obtain ⟨i, hi, rfl⟩ := (IsPrimitiveRoot.iff_orderOf.mpr hd).eq_pow_of_pow_eq_one hx
    simp only [cyc, mem_image, mem_range]; exact ⟨i, hi, rfl⟩

theorem mul_mem_cyc {g : ZMod p} {d : ℕ} (hd : orderOf g = d) (hd0 : 0 < d) {x y : ZMod p}
    (hx : x ∈ cyc g d) (hy : y ∈ cyc g d) : x * y ∈ cyc g d := by
  rw [mem_cyc_iff g d hd hd0] at *; rw [mul_pow, hx, hy, one_mul]

theorem div_mem_cyc {g : ZMod p} {d : ℕ} (hd : orderOf g = d) (hd0 : 0 < d) {x y : ZMod p}
    (hx : x ∈ cyc g d) (hy : y ∈ cyc g d) : x / y ∈ cyc g d := by
  rw [mem_cyc_iff g d hd hd0] at *; rw [div_pow, hx, hy, div_one]

theorem ne_zero_of_mem_cyc {g : ZMod p} {d : ℕ} (hd : orderOf g = d) (hd0 : 0 < d) {x : ZMod p}
    (hx : x ∈ cyc g d) : x ≠ 0 := by
  rw [mem_cyc_iff g d hd hd0] at hx; rintro rfl; rw [zero_pow hd0.ne'] at hx; exact zero_ne_one hx

/-- `E(H) = d · #{(v, w) ∈ H² : v + w - 1 ∈ H}` for the subgroup `H = ⟨g⟩` of order `d`. -/
theorem energy_cyc (g : ZMod p) (d : ℕ) (hd : orderOf g = d) (hd0 : 0 < d) :
    energy (cyc g d) = d * (((cyc g d) ×ˢ (cyc g d)).filter fun t => (t.1 + t.2 - 1) ^ d = 1).card := by
  set H := cyc g d
  have hH : H.card = d := card_cyc g d hd
  have key : energy H = (H ×ˢ ((H ×ˢ H).filter fun t => (t.1 + t.2 - 1) ^ d = 1)).card := by
    unfold energy
    apply card_nbij' (fun t => (t.1.1, (t.2.1 / t.1.1, t.2.2 / t.1.1)))
      (fun u => ((u.1, u.1 * (u.2.1 + u.2.2 - 1)), (u.1 * u.2.1, u.1 * u.2.2)))
    · rintro ⟨⟨a, b⟩, c, e⟩ ht
      simp only [mem_coe, mem_filter, mem_product] at ht ⊢
      obtain ⟨⟨⟨ha, hb⟩, hc, he⟩, hsum⟩ := ht
      have ha0 := ne_zero_of_mem_cyc hd hd0 ha
      refine ⟨ha, ⟨div_mem_cyc hd hd0 hc ha, div_mem_cyc hd hd0 he ha⟩, ?_⟩
      rw [← mem_cyc_iff g d hd hd0]
      have : c / a + e / a - 1 = b / a := by
        field_simp; linear_combination -hsum
      rw [this]; exact div_mem_cyc hd hd0 hb ha
    · rintro ⟨a, v, w⟩ hu
      simp only [mem_coe, mem_filter, mem_product] at hu ⊢
      obtain ⟨ha, ⟨hv, hw⟩, hvw⟩ := hu
      rw [← mem_cyc_iff g d hd hd0] at hvw
      exact ⟨⟨⟨ha, mul_mem_cyc hd hd0 ha hvw⟩, mul_mem_cyc hd hd0 ha hv, mul_mem_cyc hd hd0 ha hw⟩,
        by ring⟩
    · rintro ⟨⟨a, b⟩, c, e⟩ ht
      simp only [mem_coe, mem_filter, mem_product] at ht
      obtain ⟨⟨⟨ha, hb⟩, hc, he⟩, hsum⟩ := ht
      have ha0 := ne_zero_of_mem_cyc hd hd0 ha
      simp only [Prod.mk.injEq]
      refine ⟨⟨trivial, ?_⟩, ?_, ?_⟩ <;> [skip; field_simp; field_simp]
      field_simp; linear_combination -hsum
    · rintro ⟨a, v, w⟩ hu
      simp only [mem_coe, mem_filter, mem_product] at hu
      have ha0 := ne_zero_of_mem_cyc hd hd0 hu.1
      simp only [Prod.mk.injEq]
      refine ⟨trivial, ?_, ?_⟩ <;> field_simp
  rw [key, card_product, hH]

open Mathlib.Tactic.Primality (powMod powMod_def)

/-- `#{(k, l) ∈ [0, d)² : (g^k + g^l - 1)^d ≡ 1 (mod p)}`, computed on naturals. -/
def n1 (p g d : ℕ) : ℕ :=
  ((range d ×ˢ range d).filter fun kl =>
    powMod ((powMod g kl.1 p + powMod g kl.2 p + p - 1) % p) d p = 1).card

/-- The atom bound used at a removed prime: `min(d², ⌊√(d E(H))⌋)` if `useE`, else `d²`. -/
def abound (p g d : ℕ) (useE : Bool) : ℕ :=
  if useE then min (d ^ 2) (Nat.sqrt (d * (d * n1 p g d))) else d ^ 2

theorem cast_mod_p (x : ℕ) : ((x % p : ℕ) : ZMod p) = (x : ZMod p) := ZMod.natCast_mod x p

theorem n1_eq (g d : ℕ) (hd : orderOf (g : ZMod p) = d) (hd0 : 0 < d) :
    n1 p g d = (((cyc (g : ZMod p) d) ×ˢ (cyc (g : ZMod p) d)).filter
      fun t => (t.1 + t.2 - 1) ^ d = 1).card := by
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  have hpred : ∀ k l : ℕ, (powMod ((powMod g k p + powMod g l p + p - 1) % p) d p = 1 ↔
      ((g : ZMod p) ^ k + (g : ZMod p) ^ l - 1) ^ d = 1) := by
    intro k l
    have hc : ((powMod ((powMod g k p + powMod g l p + p - 1) % p) d p : ℕ) : ZMod p) =
        ((g : ZMod p) ^ k + (g : ZMod p) ^ l - 1) ^ d := by
      rw [Pock.cast_powMod (dvd_refl p), cast_mod_p, Nat.cast_sub (by omega), Nat.cast_add,
        Nat.cast_add, Pock.cast_powMod (dvd_refl p), Pock.cast_powMod (dvd_refl p), ZMod.natCast_self]
      simp
    rw [← hc]
    constructor
    · intro h; rw [h]; simp
    · intro h
      have hlt : powMod ((powMod g k p + powMod g l p + p - 1) % p) d p < p := by
        rw [powMod_def]; exact Nat.mod_lt _ (by omega)
      have := (ZMod.natCast_eq_natCast_iff' _ 1 p).mp (by rw [h]; simp)
      rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hp1] at this
      exact this
  unfold n1
  apply card_bij (fun kl _ => ((g : ZMod p) ^ kl.1, (g : ZMod p) ^ kl.2))
  · intro kl hkl
    simp only [mem_filter, mem_product, mem_range] at hkl
    simp only [mem_filter, mem_product, cyc, mem_image, mem_range]
    exact ⟨⟨⟨kl.1, hkl.1.1, rfl⟩, ⟨kl.2, hkl.1.2, rfl⟩⟩, (hpred _ _).mp hkl.2⟩
  · intro kl hkl kl' hkl' h
    simp only [mem_filter, mem_product, mem_range] at hkl hkl'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (pow_injOn_Iio_orderOf (by rw [hd]; exact hkl.1.1) (by rw [hd]; exact hkl'.1.1) h.1)
      (pow_injOn_Iio_orderOf (by rw [hd]; exact hkl.1.2) (by rw [hd]; exact hkl'.1.2) h.2)
  · intro t ht
    simp only [mem_filter, mem_product, cyc, mem_image, mem_range] at ht
    obtain ⟨⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩, hab⟩ := ht
    refine ⟨(a, b), ?_, ?_⟩
    · simp only [mem_filter, mem_product, mem_range]
      refine ⟨⟨ha, hb⟩, (hpred _ _).mpr ?_⟩
      rw [ha', hb']; exact hab
    · simp only [ha', hb']

theorem atom_le_abound (g d : ℕ) (useE : Bool) (hd : orderOf (g : ZMod p) = d) (hd0 : 0 < d)
    (c₁ c₂ c₃ r : ZMod p) (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (h₃ : c₃ ≠ 0) :
    atom (cyc (g : ZMod p) d) c₁ c₂ c₃ r ≤ abound p g d useE := by
  have hsq := atom_le_sq (cyc (g : ZMod p) d) c₁ c₂ c₃ r h₃
  rw [card_cyc _ _ hd] at hsq
  unfold abound
  split_ifs
  · refine le_min hsq ?_
    have hE := atom_sq_le_energy (cyc (g : ZMod p) d) c₁ c₂ c₃ r h₁ h₂ h₃
    rw [card_cyc _ _ hd, energy_cyc _ _ hd hd0, ← n1_eq g d hd hd0] at hE
    exact Nat.le_sqrt.mpr (by rw [← sq]; exact hE)
  · exact hsq

end Erdos10.E9.Three
