import E9.Peel
import E9Fast.Core

/-!
# Paper v22, Theorem 9.9 `thm:cong-10000`: the core, specification and union bound

Exponent triples `e ∈ [0, n)³` (`box n`). `S3 e m = (2^{e₁} + 2^{e₂} + 2^{e₃}) mod m`.
A residue `R < 1155` encodes the forbidden residues at `3, 5, 7, 11`; `accR R σ` says `σ` avoids them.
For a core prime `p` with `2^ℓ ≡ 1 (mod p)`, `60 ∣ ℓ`:
`Wspec p ℓ R ρ = #{e ∈ [0, ℓ)³ : accR R (S3 e 1155), S3 e p = ρ}` (the paper's count over exponent
triples modulo `lcm(60, ord_p 2)`), and `Acc60 R = #{e ∈ [0, 60)³ : accR R (S3 e 1155)}`.
`core_of_bounds`: if `Wspec p ℓ R ρ ≤ B_p` for all `ρ < p` and `Σ_p B_p / (ℓ_p/60)³ < Acc60 R`, then
some triple avoids every residue (union bound over `[0, Λ)³`, `Λ` a common multiple of all `ℓ_p`).
-/

namespace Erdos10.E9.Core

open Finset Erdos10.E9.Three

/-- `[0, n)³`. -/
def box (n : ℕ) : Finset (ℕ × ℕ × ℕ) := range n ×ˢ range n ×ˢ range n

/-- `(2^{e₁} + 2^{e₂} + 2^{e₃}) mod m`. -/
def S3 (e : ℕ × ℕ × ℕ) (m : ℕ) : ℕ := (2 ^ e.1 + 2 ^ e.2.1 + 2 ^ e.2.2) % m

open Erdos10.E9Fast (accR)

/-- The count over exponent triples modulo `ℓ`. -/
def Wspec (p ℓ R ρ : ℕ) : ℕ :=
  ((box ℓ).filter fun e => accR R (S3 e 1155) = true ∧ S3 e p = ρ).card

/-- Accepted triples modulo `60`. -/
def Acc60 (R : ℕ) : ℕ := ((box 60).filter fun e => accR R (S3 e 1155) = true).card

theorem pow_mod_period {m n : ℕ} (h : 2 ^ n % m = 1 % m) (e : ℕ) : 2 ^ e % m = 2 ^ (e % n) % m := by
  conv_lhs => rw [← Nat.mod_add_div e n, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod (2 ^ n), h, ← Nat.pow_mod, one_pow, ← Nat.mul_mod, mul_one]

theorem S3_mod {m n : ℕ} (h : 2 ^ n % m = 1 % m) (e : ℕ × ℕ × ℕ) :
    S3 e m = S3 (e.1 % n, e.2.1 % n, e.2.2 % n) m :=
  Nat.ModEq.add (Nat.ModEq.add (pow_mod_period h _) (pow_mod_period h _)) (pow_mod_period h _)

theorem two_pow_60_mod_1155 : 2 ^ 60 % 1155 = 1 % 1155 := by norm_num

/-- Counting a predicate periodic modulo `ℓ` over `[0, Λ)³`. -/
theorem card_box_periodic (Λ ℓ : ℕ) (hℓ : 0 < ℓ) (hℓΛ : ℓ ∣ Λ) (P : ℕ × ℕ × ℕ → Prop)
    [DecidablePred P] (hP : ∀ e, P e ↔ P (e.1 % ℓ, e.2.1 % ℓ, e.2.2 % ℓ)) :
    ((box Λ).filter P).card = (Λ / ℓ) ^ 3 * ((box ℓ).filter P).card := by
  have := card_range_mod3 Λ ℓ hℓ hℓΛ P
  unfold box
  rw [← this]
  congr 1
  exact filter_congr fun e _ => hP e

theorem core_of_bounds (r : ℕ → ℕ) (R Λ : ℕ) (hR : ∀ q ∈ [3, 5, 7, 11], R % q = r q % q)
    (hΛ : 60 ∣ Λ) (hΛpos : 0 < Λ) (C : List (ℕ × ℕ)) (hC : ∀ c ∈ C, 0 < c.2 ∧ 60 ∣ c.2 ∧ c.2 ∣ Λ ∧
      2 ^ c.2 % c.1 = 1 % c.1)
    (B : ℕ × ℕ → ℕ) (hB : ∀ c ∈ C, ∀ ρ < c.1, Wspec c.1 c.2 R ρ ≤ B c)
    (hsum : (C.map fun c => (B c : ℚ) / ((c.2 / 60 : ℕ) : ℚ) ^ 3).sum < Acc60 R) :
    ∃ e : ℕ × ℕ × ℕ, (∀ q ∈ [3, 5, 7, 11], S3 e q ≠ r q % q) ∧ ∀ c ∈ C, S3 e c.1 ≠ r c.1 % c.1 := by
  set A := (box Λ).filter fun e => accR R (S3 e 1155) = true with hA
  -- |A| = (Λ/60)³ Acc60 R
  have hAcard : A.card = (Λ / 60) ^ 3 * Acc60 R := by
    rw [hA, card_box_periodic Λ 60 (by norm_num) hΛ]
    · rfl
    · intro e; rw [S3_mod two_pow_60_mod_1155 e]
  let bad : ℕ × ℕ → Finset (ℕ × ℕ × ℕ) := fun c => A.filter fun e => S3 e c.1 = r c.1 % c.1
  have hbad : ∀ c ∈ C, ((bad c).card : ℚ) ≤ ((Λ / 60 : ℕ) : ℚ) ^ 3 *
      ((B c : ℚ) / ((c.2 / 60 : ℕ) : ℚ) ^ 3) := by
    intro c hc
    obtain ⟨hℓ0, h60, hℓΛ, h2ℓ⟩ := hC c hc
    have hcard : (bad c).card = (Λ / c.2) ^ 3 * Wspec c.1 c.2 R (r c.1 % c.1) := by
      have : bad c = (box Λ).filter fun e => accR R (S3 e 1155) = true ∧ S3 e c.1 = r c.1 % c.1 := by
        simp only [bad, hA, filter_filter]
      rw [this, card_box_periodic Λ c.2 hℓ0 hℓΛ]
      · rfl
      · intro e
        have h1155 : 2 ^ c.2 % 1155 = 1 % 1155 := by
          obtain ⟨k, hk⟩ := h60
          rw [hk, pow_mul, Nat.pow_mod, two_pow_60_mod_1155]; simp
        rw [S3_mod h1155 e, S3_mod h2ℓ e]
    have hρ : r c.1 % c.1 < c.1 := Nat.mod_lt _ (by
      rcases Nat.eq_zero_or_pos c.1 with h | h
      · rw [h] at h2ℓ; simp at h2ℓ; omega
      · exact h)
    have hW := hB c hc _ hρ
    obtain ⟨k, hk⟩ := h60
    obtain ⟨m, hm⟩ := hℓΛ
    have hk0 : 0 < k := by omega
    have hΛ60 : Λ / 60 = k * m := by rw [hm, hk, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
    have hΛc : Λ / c.2 = m := by rw [hm, Nat.mul_div_cancel_left _ hℓ0]
    have hc60 : c.2 / 60 = k := by rw [hk, Nat.mul_div_cancel_left _ (by norm_num)]
    rw [hcard, hΛ60, hΛc, hc60]
    have hkq : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk0
    push_cast
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have : ((Wspec c.1 c.2 R (r c.1 % c.1) : ℕ) : ℚ) ≤ B c := by exact_mod_cast hW
    have hm0 : (0 : ℚ) ≤ (m : ℚ) := by positivity
    calc (m : ℚ) ^ 3 * (Wspec c.1 c.2 R (r c.1 % c.1) : ℚ) * (k : ℚ) ^ 3
        ≤ (m : ℚ) ^ 3 * (B c : ℚ) * (k : ℚ) ^ 3 := by gcongr
      _ = ((k : ℚ) * m) ^ 3 * B c := by ring
  set U := C.foldr (fun c acc => bad c ∪ acc) ∅ with hU
  have hUA : (U.card : ℚ) < A.card := by
    have h1 : (U.card : ℚ) ≤ ((C.map fun c => (bad c).card).sum : ℕ) := by
      exact_mod_cast Peel.card_foldr_union_le bad C
    have h2 : (((C.map fun c => (bad c).card).sum : ℕ) : ℚ) ≤
        ((Λ / 60 : ℕ) : ℚ) ^ 3 * (C.map fun c => (B c : ℚ) / ((c.2 / 60 : ℕ) : ℚ) ^ 3).sum := by
      rw [← List.sum_map_mul_left, Nat.cast_list_sum, List.map_map]
      exact List.sum_le_sum (fun c hc => hbad c hc)
    have hpos : (0 : ℚ) < ((Λ / 60 : ℕ) : ℚ) ^ 3 := by
      have : 0 < Λ / 60 := Nat.div_pos (Nat.le_of_dvd hΛpos hΛ) (by norm_num)
      positivity
    calc (U.card : ℚ) ≤ ((Λ / 60 : ℕ) : ℚ) ^ 3 *
          (C.map fun c => (B c : ℚ) / ((c.2 / 60 : ℕ) : ℚ) ^ 3).sum := h1.trans h2
      _ < ((Λ / 60 : ℕ) : ℚ) ^ 3 * (Acc60 R : ℚ) := by gcongr
      _ = A.card := by rw [hAcard]; push_cast; ring
  obtain ⟨e, heA, heU⟩ : ∃ e ∈ A, e ∉ U := by
    by_contra hcon
    push Not at hcon
    have := card_le_card (show A ⊆ U from hcon)
    have : (A.card : ℚ) ≤ U.card := by exact_mod_cast this
    linarith
  refine ⟨e, ?_, ?_⟩
  · rw [hA, mem_filter] at heA
    have hacc := heA.2
    simp only [accR, Bool.and_eq_true, bne_iff_ne, ne_eq] at hacc
    obtain ⟨⟨⟨h3, h5⟩, h7⟩, h11⟩ := hacc
    intro q hq
    have hmod : ∀ q, q ∣ 1155 → S3 e q = S3 e 1155 % q := fun q hq => by
      unfold S3; rw [Nat.mod_mod_of_dvd _ hq]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hmod 3 (by norm_num), ← hR 3 (by simp)]; exact h3
    · rw [hmod 5 (by norm_num), ← hR 5 (by simp)]; exact h5
    · rw [hmod 7 (by norm_num), ← hR 7 (by simp)]; exact h7
    · rw [hmod 11 (by norm_num), ← hR 11 (by simp)]; exact h11
  · intro c hc heq
    apply heU
    rw [hU, Peel.mem_foldr_union]
    exact ⟨c, hc, mem_filter.mpr ⟨heA, heq⟩⟩

end Erdos10.E9.Core
