import Mathlib

/-!
# E7 / rem:barriers-thin (last part): the Kawada–Wooley convolution inequality

Paper v22, Remark `rem:barriers-thin` ("thin-sequence methods give nothing new at a fixed
budget"), last part, from F1 phase 4 (P4.1 (B), refereed SOUND):

  `|E_k| ≤ (1/L + η_k)·|E_{k−1}|`, with `E_{k−1}` counted on `(3X/4, 2X]` and
  `η_k = (L²|E_k|)^{−1} Σ_{a≠b} #{n, n' ∈ E_k : n − n' = 2^a − 2^b}`.

We prove an abstract form (`kw_abstract`, any finite sets with `n ∈ E ⇒ n − 2^a ∈ E'`) and the
concrete form for the exceptional sets (`kw_exceptional`, `kw_exceptional_real`).
Tier T1: kernel proof, no inputs.
-/

open Finset BigOperators

namespace E7.KW

/-- the off-diagonal count `Σ_{a≠b, a,b ∈ [1,L]} #{(n,n') ∈ E×E : n − n' = 2^a − 2^b}` -/
def offdiag (E : Finset ℤ) (L : ℕ) : ℕ :=
  ∑ a ∈ Icc 1 L, ∑ b ∈ Icc 1 L,
    if a = b then 0 else ((E ×ˢ E).filter (fun x => x.1 - x.2 = (2:ℤ) ^ a - (2:ℤ) ^ b)).card

/-- the shift map `(n, a) ↦ n − 2^a` -/
def sh (x : ℤ × ℕ) : ℤ := x.1 - (2:ℤ) ^ x.2

lemma pow_two_inj {a b : ℕ} (h : (2:ℤ) ^ a = (2:ℤ) ^ b) : a = b := by
  have := Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h : (2:ℕ) ^ a = 2 ^ b)
  exact this

/-- **Kawada–Wooley inequality, abstract form.** If every `n ∈ E` has `n − 2^a ∈ E'` for all
`a ∈ [1, L]`, then `(L·|E|)² ≤ |E'|·(L·|E| + offdiag E L)`. -/
theorem kw_abstract (E E' : Finset ℤ) (L : ℕ)
    (hsub : ∀ n ∈ E, ∀ a ∈ Icc 1 L, n - (2:ℤ) ^ a ∈ E') :
    (L * E.card) ^ 2 ≤ E'.card * (L * E.card + offdiag E L) := by
  set D := E ×ˢ Icc 1 L
  -- representation counts
  set r : ℤ → ℕ := fun m => (D.filter (fun x => sh x = m)).card
  have hD : D.card = L * E.card := by simp [D, Nat.card_Icc, mul_comm]
  -- Σ_{m ∈ E'} r m = |D|
  have hsum : ∑ m ∈ E', r m = D.card := by
    simp only [r]
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [mem_biUnion, mem_filter]
      constructor
      · rintro ⟨m, _, hx, _⟩; exact hx
      · intro hx
        refine ⟨sh x, ?_, hx, rfl⟩
        obtain ⟨h1, h2⟩ := mem_product.mp hx
        exact hsub x.1 h1 x.2 h2
    · intro m _ m' _ hmm'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter] at hx hx'
      exact hmm' (hx.2.symm.trans hx'.2)
  -- Σ_{m ∈ E'} r m ^ 2 = #{(x, y) ∈ D × D : sh x = sh y}
  have hsq : ∑ m ∈ E', r m ^ 2 = ((D ×ˢ D).filter (fun p => sh p.1 = sh p.2)).card := by
    have : ∀ m, r m ^ 2 = ((D ×ˢ D).filter (fun p => sh p.1 = m ∧ sh p.2 = m)).card := by
      intro m
      simp only [r, sq]
      rw [← Finset.card_product]
      congr 1
      ext p
      simp [mem_product, mem_filter]
      tauto
    simp only [this]
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [mem_biUnion, mem_filter, mem_product]
      constructor
      · rintro ⟨m, _, ⟨h1, h2⟩, e1, e2⟩; exact ⟨⟨h1, h2⟩, e1.trans e2.symm⟩
      · rintro ⟨⟨h1, h2⟩, e⟩
        refine ⟨sh p.1, ?_, ⟨h1, h2⟩, rfl, e.symm⟩
        obtain ⟨g1, g2⟩ := mem_product.mp h1
        exact hsub p.1.1 g1 p.1.2 g2
    · intro m _ m' _ hmm'
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [mem_filter] at hx hx'
      exact hmm' (hx.2.1.symm.trans hx'.2.1)
  -- the pair count: diagonal `a = b` gives `|D|`, the rest is `offdiag`
  have hpairs : ((D ×ˢ D).filter (fun p => sh p.1 = sh p.2)).card = L * E.card + offdiag E L := by
    rw [← Finset.card_filter_add_card_filter_not (p := fun p : (ℤ × ℕ) × (ℤ × ℕ) => p.1.2 = p.2.2)]
    rw [Finset.filter_filter, Finset.filter_filter]
    congr 1
    · -- diagonal: `sh x = sh y ∧ a = b ↔ x = y`
      rw [← hD]
      apply Finset.card_bij (fun p _ => p.1)
      · intro p hp
        exact (mem_product.mp (mem_filter.mp hp).1).1
      · intro p hp q hq hpq
        have diag : ∀ u ∈ (D ×ˢ D).filter (fun p : (ℤ × ℕ) × (ℤ × ℕ) => sh p.1 = sh p.2 ∧ p.1.2 = p.2.2),
            u.2 = u.1 := by
          intro u hu
          obtain ⟨-, h1, h2⟩ := mem_filter.mp hu
          simp only [sh] at h1
          ext
          · rw [h2] at h1; linarith
          · exact h2.symm
        have e1 := diag p hp
        have e2 := diag q hq
        ext
        · rw [hpq]
        · rw [hpq]
        · rw [e1, e2, hpq]
        · rw [e1, e2, hpq]
      · intro x hx
        refine ⟨(x, x), ?_, rfl⟩
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, rfl, rfl⟩
    · -- off-diagonal: reindex `((a,b),(n,n')) ↦ ((n,a),(n',b))`
      have hoff : offdiag E L = ∑ q ∈ (Icc 1 L ×ˢ Icc 1 L) ×ˢ (E ×ˢ E),
          (if q.1.1 ≠ q.1.2 ∧ q.2.1 - q.2.2 = (2:ℤ) ^ q.1.1 - (2:ℤ) ^ q.1.2 then (1:ℕ) else 0) := by
        unfold offdiag
        rw [Finset.sum_product, Finset.sum_product]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro b _
        by_cases hab : a = b
        · simp [hab]
        · simp only [hab, ite_false, ne_eq, not_false_eq_true, true_and]
          rw [Finset.card_filter]
      rw [hoff, Finset.card_filter]
      symm
      apply Finset.sum_nbij' (fun q => ((q.2.1, q.1.1), (q.2.2, q.1.2)))
        (fun p => ((p.1.2, p.2.2), (p.1.1, p.2.1)))
      · intro q hq
        simp only [mem_coe, mem_product, D] at hq ⊢
        tauto
      · intro p hp
        simp only [mem_coe, mem_product, D] at hp ⊢
        tauto
      · intro q _; rfl
      · intro p _; rfl
      · intro q _
        simp only [sh, ne_eq]
        congr 1
        apply propext
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
  -- Cauchy–Schwarz
  have hcs := sq_sum_le_card_mul_sum_sq (s := E') (f := fun m => r m)
  rw [hsum, hsq, hpairs, hD] at hcs
  exact hcs

/-! ### the concrete exceptional sets -/

/-- `m = p + (at most j powers of 2)` with `p` an odd prime (powers `2^c`, `c ≥ 0`) -/
def Rep (j : ℕ) (m : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ ∃ c : List ℕ, c.length ≤ j ∧ m = p + (c.map (fun i => (2:ℤ) ^ i)).sum

lemma rep_succ {j : ℕ} {m : ℤ} (a : ℕ) (h : Rep j (m - (2:ℤ) ^ a)) : Rep (j + 1) m := by
  obtain ⟨p, hp, hp2, c, hc, he⟩ := h
  refine ⟨p, hp, hp2, a :: c, by simp; omega, ?_⟩
  simp only [List.map_cons, List.sum_cons]
  linarith

open Classical in
/-- `E_k(X)`: odd `n ∈ (X, 2X]` that are not an odd prime plus at most `k` powers of 2 -/
noncomputable def Ek (k X : ℕ) : Finset ℤ :=
  (Ioc (X : ℤ) (2 * X)).filter (fun n => Odd n ∧ ¬Rep k n)

open Classical in
/-- `E_{k−1}` counted on `(3X/4, 2X]` -/
noncomputable def Ek' (k X : ℕ) : Finset ℤ :=
  (Ioc (X : ℤ) (2 * X) ∪ (Icc (0 : ℤ) (2 * X)).filter (fun m => 3 * (X : ℤ) < 4 * m)).filter
    (fun m => 3 * (X : ℤ) < 4 * m ∧ m ≤ 2 * X ∧ Odd m ∧ ¬Rep (k - 1) m)

lemma mem_Ek' {k X : ℕ} {m : ℤ} :
    m ∈ Ek' k X ↔ 3 * (X : ℤ) < 4 * m ∧ m ≤ 2 * X ∧ Odd m ∧ ¬Rep (k - 1) m := by
  unfold Ek'
  simp only [mem_filter, mem_union, mem_Ioc, mem_Icc]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨Or.inr ⟨⟨by omega, h.2.1⟩, h.1⟩, h⟩

/-- the shift lemma: `n ∈ E_k ⇒ n − 2^a ∈ E_{k−1}` on `(3X/4, 2X]`, for `1 ≤ a ≤ L`,
`4·2^L ≤ X`, `k ≥ 1` -/
lemma shift_mem {k X L : ℕ} (hk : 1 ≤ k) (hL : 4 * 2 ^ L ≤ X) :
    ∀ n ∈ Ek k X, ∀ a ∈ Icc 1 L, n - (2:ℤ) ^ a ∈ Ek' k X := by
  intro n hn a ha
  unfold Ek at hn
  simp only [mem_filter, mem_Ioc] at hn
  obtain ⟨⟨h1, h2⟩, hodd, hnrep⟩ := hn
  obtain ⟨ha1, ha2⟩ := mem_Icc.mp ha
  have hpow : (2:ℤ) ^ a ≤ 2 ^ L := pow_le_pow_right₀ (by norm_num) ha2
  have hX : 4 * (2:ℤ) ^ L ≤ X := by exact_mod_cast hL
  have hpos : (0:ℤ) < 2 ^ a := by positivity
  rw [mem_Ek']
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  · have : Even ((2:ℤ) ^ a) := by
      rw [show a = (a - 1) + 1 by omega, pow_succ]; exact even_two.mul_left _
    exact hodd.sub_even this
  · intro hrep
    apply hnrep
    have := rep_succ a hrep
    rwa [show k - 1 + 1 = k by omega] at this

/-- **Kawada–Wooley inequality for the exceptional sets (counting form).** For `k ≥ 1` and
`4·2^L ≤ X`: `(L·|E_k|)² ≤ |E_{k−1}|·(L·|E_k| + Σ_{a≠b}#{n,n' ∈ E_k : n − n' = 2^a − 2^b})`,
with `E_{k−1}` counted on `(3X/4, 2X]`. -/
theorem kw_exceptional (k X L : ℕ) (hk : 1 ≤ k) (hL : 4 * 2 ^ L ≤ X) :
    (L * (Ek k X).card) ^ 2 ≤ (Ek' k X).card * (L * (Ek k X).card + offdiag (Ek k X) L) :=
  kw_abstract _ _ L (shift_mem hk hL)

/-- **Kawada–Wooley inequality, the paper's form.** With
`η_k = offdiag/(L²|E_k|)`: `|E_k| ≤ (1/L + η_k)·|E_{k−1}|` (for `L ≥ 1`; trivial if `E_k = ∅`). -/
theorem kw_exceptional_real (k X L : ℕ) (hk : 1 ≤ k) (hL1 : 1 ≤ L) (hL : 4 * 2 ^ L ≤ X) :
    ((Ek k X).card : ℝ) ≤
      (1 / L + (offdiag (Ek k X) L : ℝ) / ((L : ℝ) ^ 2 * (Ek k X).card)) * (Ek' k X).card := by
  have h := kw_exceptional k X L hk hL
  set e := (Ek k X).card
  set e' := (Ek' k X).card
  set o := offdiag (Ek k X) L
  rcases Nat.eq_zero_or_pos e with he | he
  · rw [he]; simp; positivity
  have hLr : (0:ℝ) < L := by exact_mod_cast hL1
  have her : (0:ℝ) < e := by exact_mod_cast he
  have hr : ((L : ℝ) * e) ^ 2 ≤ e' * (L * e + o) := by exact_mod_cast h
  have key : (1 / L + (o : ℝ) / ((L : ℝ) ^ 2 * e)) * e' = e' * (L * e + o) / ((L : ℝ) ^ 2 * e) := by
    field_simp
  rw [key, le_div_iff₀ (by positivity)]
  nlinarith

/-- `L = ⌊log₂(X/(4k))⌋` satisfies `4·2^L ≤ X` for `k ≥ 1` and `X ≥ 4k` -/
lemma L_ok (k X : ℕ) (hk : 1 ≤ k) (hX : 4 * k ≤ X) : 4 * 2 ^ Nat.log 2 (X / (4 * k)) ≤ X := by
  have h1 : 1 ≤ X / (4 * k) := (Nat.one_le_div_iff (by omega)).mpr hX
  have h2 : 2 ^ Nat.log 2 (X / (4 * k)) ≤ X / (4 * k) := Nat.pow_log_le_self 2 (by omega)
  have h3 : X / (4 * k) ≤ X / 4 := Nat.div_le_div_left (by omega) (by omega)
  have h4 : 4 * (X / 4) ≤ X := Nat.mul_div_le X 4
  omega

end E7.KW
