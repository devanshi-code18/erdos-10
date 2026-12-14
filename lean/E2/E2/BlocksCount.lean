import E2.Blocks

/-!
# Theorem 10.22, counting bound: words with far-from-uniform block statistics

For a word `W ∈ {0,1}^T` and `m ≥ 1`, `ν_m(W)` is the empirical law of its `T` cyclic `m`-blocks.
Split the block positions into `m` classes `r + m i` (`r < m`, `i < n = ⌊T/m⌋ − 1`), each made of
`n` disjoint, non-wrapping blocks, plus fewer than `2m` leftover positions:
`T ‖ν_m(W) − U‖₁ ≤ n Σ_r ‖ν^{(r)}(W) − U‖₁ + 4m` (`decompose`). A class reads `W` through an
injection `Fin n × Fin m → Fin T`, so each class pattern has exactly `2^{T−nm}` words above it
(`card_restrict`). With the Bretagnolle–Huber–Carol inequality (`BHC`, a named literature input):
`#{W : ‖ν_m(W) − U‖₁ ≥ τ} ≤ m 2^T 2^{2^m} exp(−n(τ − 4m/T)²/2)` (`count_far`).
-/

open Finset Real

namespace Erdos10.E2.BlocksCount

/-- **Bretagnolle–Huber–Carol inequality** (van der Vaart–Wellner, Prop. A.6.6), counting form:
for `n` independent uniform draws from a set of size `K`, the empirical law is `τ`-far from uniform
in `ℓ¹` with probability at most `2^K e^{−nτ²/2}`. -/
def BHC : Prop :=
  ∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (n : ℕ), 0 < n → ∀ τ : ℝ, 0 ≤ τ →
    ((univ.filter fun x : Fin n → Ω =>
        τ ≤ ∑ u : Ω, |((univ.filter fun i => x i = u).card : ℝ) / n - 1 / Fintype.card Ω|).card : ℝ) ≤
      (Fintype.card Ω : ℝ) ^ n * 2 ^ Fintype.card Ω * Real.exp (-(n * τ ^ 2 / 2))

variable {T : ℕ}

/-- The cyclic `m`-block of `W` starting at `a`. -/
def cb [NeZero T] (W : Fin T → Bool) (m a : ℕ) : Fin m → Bool :=
  fun j => W ⟨(a + j) % T, Nat.mod_lt _ (NeZero.pos T)⟩

/-- The empirical law of the `T` cyclic `m`-blocks. -/
noncomputable def nuW [NeZero T] (W : Fin T → Bool) (m : ℕ) (u : Fin m → Bool) : ℝ :=
  ((range T).filter fun a => cb W m a = u).card / T

/-- `‖ν_m(W) − U_m‖₁`. -/
noncomputable def devW [NeZero T] (W : Fin T → Bool) (m : ℕ) : ℝ := ∑ u : Fin m → Bool, |nuW W m u - 1 / 2 ^ m|

/-- The class-`r` blocks `r + m i`, `i < n`. -/
def cls [NeZero T] (W : Fin T → Bool) (m n r : ℕ) : Fin n → (Fin m → Bool) := fun i => cb W m (r + m * i)

/-- Their deviation from uniform. -/
noncomputable def devC [NeZero T] (W : Fin T → Bool) (m n r : ℕ) : ℝ :=
  ∑ u : Fin m → Bool, |(((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) / n - 1 / 2 ^ m|

/-! ## Restriction to an injectively embedded set of positions -/

theorem card_fiber {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (x : α → Bool) :
    (univ.filter fun W : β → Bool => W ∘ e = x).card = 2 ^ (Fintype.card β - Fintype.card α) := by
  classical
  let C := {b : β // b ∉ Set.range e}
  have hC : Fintype.card C = Fintype.card β - Fintype.card α := by
    have h1 : Fintype.card C = Fintype.card β - Fintype.card (Set.range e) := by
      rw [Fintype.card_subtype_compl]
    rw [h1, Set.card_range_of_injective e.injective]
  have equiv : {W : β → Bool // W ∘ e = x} ≃ (C → Bool) :=
    { toFun := fun W c => W.1 c.1
      invFun := fun g => ⟨fun b => if h : b ∈ Set.range e then x (Classical.choose h) else g ⟨b, h⟩,
        by
          funext a
          have h : e a ∈ Set.range e := ⟨a, rfl⟩
          simp only [Function.comp_apply, dif_pos h]
          congr 1
          exact e.injective (Classical.choose_spec h)⟩
      left_inv := by
        intro W
        apply Subtype.ext
        funext b
        by_cases h : b ∈ Set.range e
        · simp only [dif_pos h]
          have hx : x (Classical.choose h) = W.1 (e (Classical.choose h)) := (congrFun W.2 _).symm
          rw [hx, Classical.choose_spec h]
        · simp only [dif_neg h]
      right_inv := by
        intro g
        funext c
        simp only [dif_neg c.2] ; rfl }
  rw [← Fintype.card_subtype, Fintype.card_congr equiv, Fintype.card_fun, Fintype.card_bool, hC]

theorem card_restrict {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (e : α ↪ β) (P : (α → Bool) → Prop) [DecidablePred P] :
    (univ.filter fun W : β → Bool => P (W ∘ e)).card =
      2 ^ (Fintype.card β - Fintype.card α) * (univ.filter P).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun W : β → Bool => W ∘ e) (t := univ.filter P)
    (fun W hW => by simpa using hW)]
  rw [Finset.sum_const_nat (m := 2 ^ (Fintype.card β - Fintype.card α)), mul_comm]
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx
  rw [← card_fiber e x]
  congr 1
  ext W
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h; exact ⟨by rw [h]; exact hx, h⟩

/-! ## The class decomposition -/

theorem decompose [NeZero T] (W : Fin T → Bool) (m n : ℕ) (hmn : m * n ≤ T)
    (hrest : T - m * n ≤ 2 * m) :
    (T : ℝ) * devW W m ≤ n * ∑ r ∈ range m, devC W m n r + 4 * m := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set P : Finset ℕ := (range m ×ˢ range n).image fun ri => ri.1 + m * ri.2
  have hinj : Set.InjOn (fun ri : ℕ × ℕ => ri.1 + m * ri.2) ↑(range m ×ˢ range n) := by
    intro x hx y hy hxy
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hx hy
    simp only at hxy
    have h1 : (x.1 + m * x.2) % m = x.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1]
    have h2 : (y.1 + m * y.2) % m = y.1 := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy.1]
    have e1 : x.1 = y.1 := by rw [← h1, ← h2, hxy]
    have hm : 0 < m := by omega
    have e2 : x.2 = y.2 := by
      rw [e1] at hxy
      have := Nat.eq_of_mul_eq_mul_left hm (by omega : m * x.2 = m * y.2)
      exact this
    exact Prod.ext e1 e2
  have hPcard : P.card = m * n := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, card_range, card_range]
  have hPsub : P ⊆ range T := by
    intro a ha
    simp only [P, mem_image, mem_product, mem_range] at ha
    obtain ⟨⟨r, i⟩, ⟨hr, hi⟩, rfl⟩ := ha
    simp only [mem_range]
    have : m * i + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m hi
    omega
  set R : Finset ℕ := range T \ P
  have hRcard : R.card = T - m * n := by
    rw [Finset.card_sdiff_of_subset hPsub, card_range, hPcard]
  -- counts
  have hN : ∀ u : Fin m → Bool, (((range T).filter fun a => cb W m a = u).card : ℝ) =
      ∑ r ∈ range m, (((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) +
        ((R.filter fun a => cb W m a = u).card : ℝ) := by
    intro u
    have hsplit : (range T).filter (fun a => cb W m a = u) =
        P.filter (fun a => cb W m a = u) ∪ R.filter (fun a => cb W m a = u) := by
      rw [← Finset.filter_union, Finset.union_sdiff_of_subset hPsub]
    rw [hsplit, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter Finset.disjoint_sdiff)]
    push_cast
    congr 1
    rw [Finset.filter_image, Finset.card_image_of_injOn (hinj.mono (Finset.coe_subset.mpr
      (Finset.filter_subset _ _))), Finset.card_filter, Finset.sum_product]
    push_cast
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.card_filter]
    push_cast
    rfl
  have hcardU : (Fintype.card (Fin m → Bool) : ℝ) = 2 ^ m := by simp
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  -- `T devW = Σ_u |N(u) − T/2^m|`
  have hdev : (T : ℝ) * devW W m = ∑ u : Fin m → Bool,
      |(((range T).filter fun a => cb W m a = u).card : ℝ) - T / 2 ^ m| := by
    unfold devW nuW
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [← abs_of_pos hT, ← abs_mul, abs_of_pos hT]
    congr 1
    field_simp
  have hTsplit : (T : ℝ) = m * n + R.card := by
    rw [hRcard]; push_cast [Nat.cast_sub (by omega : m * n ≤ T)]; ring
  have hterm : ∀ u : Fin m → Bool,
      |(((range T).filter fun a => cb W m a = u).card : ℝ) - T / 2 ^ m| ≤
        ∑ r ∈ range m, |(((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m| +
          ((R.filter fun a => cb W m a = u).card : ℝ) + R.card / 2 ^ m := by
    intro u
    rw [hN u]
    have e : (∑ r ∈ range m, (((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) +
        ((R.filter fun a => cb W m a = u).card : ℝ)) - T / 2 ^ m =
        ∑ r ∈ range m, ((((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m) +
          (((R.filter fun a => cb W m a = u).card : ℝ) - R.card / 2 ^ m) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_range, nsmul_eq_mul, hTsplit]
      field_simp
      ring
    rw [e]
    calc |∑ r ∈ range m, ((((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m) +
          (((R.filter fun a => cb W m a = u).card : ℝ) - R.card / 2 ^ m)|
        ≤ |∑ r ∈ range m, ((((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m)| +
            |((R.filter fun a => cb W m a = u).card : ℝ) - R.card / 2 ^ m| := abs_add_le _ _
      _ ≤ _ := by
          have h1 := Finset.abs_sum_le_sum_abs (fun r => (((range n).filter fun i =>
            cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m) (range m)
          have h2 : |((R.filter fun a => cb W m a = u).card : ℝ) - R.card / 2 ^ m| ≤
              ((R.filter fun a => cb W m a = u).card : ℝ) + R.card / 2 ^ m := by
            rw [abs_le]; constructor <;> nlinarith [show (0 : ℝ) ≤ R.card / 2 ^ m by positivity,
              show (0 : ℝ) ≤ ((R.filter fun a => cb W m a = u).card : ℝ) by positivity]
          linarith
  have hclass : ∀ r, ∑ u : Fin m → Bool,
      |(((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m| = n * devC W m n r := by
    intro r
    unfold devC
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [← abs_of_pos hn', ← abs_mul, abs_of_pos hn']
      congr 1
      field_simp
  have hR1 : ∑ u : Fin m → Bool, ((R.filter fun a => cb W m a = u).card : ℝ) = R.card := by
    have := (Finset.card_eq_sum_card_fiberwise (f := fun a => cb W m a) (s := R) (t := univ)
      (fun _ _ => Finset.mem_univ _)).symm
    exact_mod_cast this
  have hR2 : ∑ _u : Fin m → Bool, (R.card : ℝ) / 2 ^ m = R.card := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardU]; field_simp
  rw [hdev]
  calc ∑ u : Fin m → Bool, |(((range T).filter fun a => cb W m a = u).card : ℝ) - T / 2 ^ m|
      ≤ ∑ u : Fin m → Bool, (∑ r ∈ range m,
          |(((range n).filter fun i => cb W m (r + m * i) = u).card : ℝ) - n / 2 ^ m| +
          ((R.filter fun a => cb W m a = u).card : ℝ) + R.card / 2 ^ m) := Finset.sum_le_sum (fun u _ => hterm u)
    _ = ∑ r ∈ range m, n * devC W m n r + R.card + R.card := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, hR1, hR2]
        congr 2
        exact Finset.sum_congr rfl (fun r _ => hclass r)
    _ ≤ n * ∑ r ∈ range m, devC W m n r + 4 * m := by
        rw [← Finset.mul_sum]
        have : (R.card : ℝ) ≤ 2 * m := by rw [hRcard]; exact_mod_cast hrest
        linarith

/-! ## Counting -/

/-- The class-`r` positions `r + m i + j`. -/
def emb [NeZero T] (m n r : ℕ) (hr : r < m) (h : m * (n + 1) ≤ T) : Fin n × Fin m ↪ Fin T where
  toFun ij := ⟨r + m * ij.1 + ij.2, by
    have h1 := ij.1.isLt; have h2 := ij.2.isLt
    have : m * (ij.1 : ℕ) + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m h1
    have : m * (n + 1) = m * n + m := by ring
    omega⟩
  inj' := by
    intro x y hxy
    simp only [Fin.mk.injEq] at hxy
    have hm : 0 < m := by omega
    have e : m * (x.1 : ℕ) + x.2 = m * y.1 + y.2 := by omega
    have hx2 := x.2.isLt; have hy2 := y.2.isLt
    have d1 : (m * (x.1 : ℕ) + x.2) / m = x.1 := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hx2, add_zero]
    have d2 : (m * (y.1 : ℕ) + y.2) / m = y.1 := by
      rw [Nat.mul_add_div hm, Nat.div_eq_of_lt hy2, add_zero]
    have m1 : (m * (x.1 : ℕ) + x.2) % m = x.2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hx2]
    have m2 : (m * (y.1 : ℕ) + y.2) % m = y.2 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy2]
    have ei : (x.1 : ℕ) = y.1 := by rw [← d1, ← d2, e]
    have ej : (x.2 : ℕ) = y.2 := by rw [← m1, ← m2, e]
    exact Prod.ext (Fin.ext ei) (Fin.ext ej)

/-- The class deviation as a function of the restricted word. -/
noncomputable def devF (m n : ℕ) (x : Fin n × Fin m → Bool) : ℝ :=
  ∑ u : Fin m → Bool, |((univ.filter fun i : Fin n => (fun j => x (i, j)) = u).card : ℝ) / n - 1 / 2 ^ m|

theorem devC_eq [NeZero T] (W : Fin T → Bool) (m n r : ℕ) (hr : r < m) (h : m * (n + 1) ≤ T) :
    devC W m n r = devF m n (W ∘ emb m n r hr h) := by
  unfold devC devF
  apply Finset.sum_congr rfl
  intro u _
  congr 3
  rw [Finset.card_filter, Finset.card_filter, ← Fin.sum_univ_eq_sum_range]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply propext
  constructor
  · intro hc; rw [← hc]; funext j
    simp only [cb, Function.comp_apply, emb, Function.Embedding.coeFn_mk]
    congr 1
    apply Fin.ext
    simp only
    have h1 := i.isLt; have h2 := j.isLt
    have : m * (i : ℕ) + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m h1
    have : m * (n + 1) = m * n + m := by ring
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  · intro hc; rw [← hc]; funext j
    simp only [cb, Function.comp_apply, emb, Function.Embedding.coeFn_mk]
    congr 1
    apply Fin.ext
    simp only
    have h1 := i.isLt; have h2 := j.isLt
    have : m * (i : ℕ) + m ≤ m * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m h1
    have : m * (n + 1) = m * n + m := by ring
    rw [Nat.mod_eq_of_lt (by omega)]; rfl

/-- One class: `#{x : devF x ≥ τ} ≤ 2^{mn} 2^{2^m} e^{−nτ²/2}` (BHC on `n` blocks). -/
theorem count_class (hB : BHC) (m n : ℕ) (hn : 0 < n) (τ : ℝ) (hτ : 0 ≤ τ) :
    ((univ.filter fun x : Fin n × Fin m → Bool => τ ≤ devF m n x).card : ℝ) ≤
      (2 : ℝ) ^ (m * n) * 2 ^ (2 ^ m) * Real.exp (-(n * τ ^ 2 / 2)) := by
  classical
  have h := hB (Fin m → Bool) n hn τ hτ
  have hc : Fintype.card (Fin m → Bool) = 2 ^ m := by simp
  rw [hc] at h
  have e : (univ.filter fun x : Fin n × Fin m → Bool => τ ≤ devF m n x).card =
      (univ.filter fun y : Fin n → (Fin m → Bool) =>
        τ ≤ ∑ u : Fin m → Bool, |((univ.filter fun i => y i = u).card : ℝ) / n - 1 / (2 ^ m : ℕ)|).card := by
    apply Finset.card_bij (fun x _ => Function.curry x)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hx.2
      unfold devF at this
      push_cast
      exact this
    · intro x _ y _ hxy
      exact Function.curry_injective hxy
    · intro y hy
      refine ⟨Function.uncurry y, ?_, Function.curry_uncurry y⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have := hy.2
      unfold devF
      push_cast at this
      exact this
  rw [e]
  refine h.trans (le_of_eq ?_)
  push_cast
  rw [← pow_mul, mul_comm m n]

/-- **The count**: `#{W : ‖ν_m(W) − U‖₁ ≥ τ} ≤ m 2^T 2^{2^m} exp(−n(τ − 4m/T)²/2)`. -/
theorem count_far (hB : BHC) [NeZero T] (m n : ℕ) (hm : 1 ≤ m) (hn : 0 < n) (h : m * (n + 1) ≤ T)
    (hrest : T - m * n ≤ 2 * m) (τ : ℝ) (hτ : 4 * m / T ≤ τ) :
    ((univ.filter fun W : Fin T → Bool => τ ≤ devW W m).card : ℝ) ≤
      m * 2 ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * (τ - 4 * m / T) ^ 2 / 2)) := by
  classical
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  set τ' := τ - 4 * m / T with hτ'
  have hτ'0 : 0 ≤ τ' := by rw [hτ']; linarith
  -- far overall ⟹ some class far
  have hsub : (univ.filter fun W : Fin T → Bool => τ ≤ devW W m) ⊆
      (range m).attach.biUnion (fun r => univ.filter fun W : Fin T → Bool =>
        τ' ≤ devC W m n r.1) := by
    intro W hW
    simp only [mem_filter, mem_univ, true_and] at hW
    simp only [mem_biUnion, mem_attach, true_and, mem_filter, mem_univ]
    by_contra hall
    push Not at hall
    have hdec := decompose W m n (by nlinarith) hrest
    have hlt : ∑ r ∈ range m, devC W m n r < m * τ' := by
      calc ∑ r ∈ range m, devC W m n r < ∑ _r ∈ range m, τ' :=
            Finset.sum_lt_sum_of_nonempty ⟨0, by simp; omega⟩
              (fun r hr => hall ⟨r, hr⟩)
        _ = m * τ' := by rw [Finset.sum_const, card_range, nsmul_eq_mul]
    have hnm : (n : ℝ) * m ≤ T := by exact_mod_cast (by nlinarith : n * m ≤ T)
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have : (T : ℝ) * τ ≤ n * (m * τ') + 4 * m := by nlinarith
    have hTτ : (T : ℝ) * τ' = T * τ - 4 * m := by rw [hτ']; field_simp
    nlinarith
  have hcard := Finset.card_le_card hsub
  have hunion := Finset.card_biUnion_le (s := (range m).attach) (t := fun r => univ.filter
    fun W : Fin T → Bool => τ' ≤ devC W m n r.1)
  have hclass : ∀ r : {x // x ∈ range m}, ((univ.filter fun W : Fin T → Bool =>
      τ' ≤ devC W m n r.1).card : ℝ) ≤
        (2 : ℝ) ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2)) := by
    intro r
    have hr : r.1 < m := Finset.mem_range.mp r.2
    have e1 : (univ.filter fun W : Fin T → Bool => τ' ≤ devC W m n r.1) =
        univ.filter fun W : Fin T → Bool => τ' ≤ devF m n (W ∘ emb m n r.1 hr h) := by
      ext W; simp only [mem_filter, mem_univ, true_and, devC_eq W m n r.1 hr h]
    rw [e1, card_restrict (emb m n r.1 hr h) (fun x => τ' ≤ devF m n x)]
    simp only [Fintype.card_fin, Fintype.card_prod]
    have hc := count_class hB m n hn τ' hτ'0
    have hle : n * m ≤ T := by nlinarith
    push_cast
    calc (2 : ℝ) ^ (T - n * m) * ((univ.filter fun x : Fin n × Fin m → Bool => τ' ≤ devF m n x).card : ℝ)
        ≤ (2 : ℝ) ^ (T - n * m) * ((2 : ℝ) ^ (m * n) * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
      _ = (2 : ℝ) ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, mul_comm m n, Nat.sub_add_cancel hle]
  calc ((univ.filter fun W : Fin T → Bool => τ ≤ devW W m).card : ℝ)
      ≤ (((range m).attach.biUnion (fun r => univ.filter fun W : Fin T → Bool =>
          τ' ≤ devC W m n r.1)).card : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ r ∈ (range m).attach, ((univ.filter fun W : Fin T → Bool => τ' ≤ devC W m n r.1).card : ℝ) := by
        exact_mod_cast hunion
    _ ≤ ∑ _r ∈ (range m).attach, (2 : ℝ) ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2)) :=
        Finset.sum_le_sum (fun r _ => hclass r)
    _ = m * 2 ^ T * 2 ^ (2 ^ m) * Real.exp (-(n * τ' ^ 2 / 2)) := by
        rw [Finset.sum_const, card_attach, card_range, nsmul_eq_mul]; ring

end Erdos10.E2.BlocksCount
