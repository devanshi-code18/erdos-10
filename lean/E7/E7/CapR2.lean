import E7.CapCrit

/-!
# E7 / Lemma 10.8 `lem:barriers-r2` (capacity through `R_2`)

For an odd prime `q`, `d = ord_q(2)`, `G = ⟨2⟩`: `r_2(c) = #{(x,y) ∈ G² : x+y = c}`,
`R_2(q) = max_{c≠0} r_2(c)`, `R_2^{(H)}(q)` the same with `x, y ∈ {2^a : 0 ≤ a < H}`.
We count exponent pairs: `a ↦ 2^a` is a bijection `[0,d) → G`, and injective on `[0,H)` for `H ≤ d`
(all uses below have `H ≤ d`), so `r2`/`r2H` are the paper's counts.

* (i) `M_3(q) ≤ (1 + R_2(q))/d²` (`r2_i`);
* (ii) `d ≥ 2H`: `#{a ∈ [0,H)^K : Σ 2^{a_i} ≡ β} ≤ H^{K−2} R_2^{(H)} ≤ H^{K−2} min(H, R_2)` (`r2_ii`);
* (iii) `q > 2^{H+1}`: `R_2^{(H)} ≤ 2` (`r2_iii`);
* (iv) `d ≥ 2H`, `q ≥ 4t(t^{1/3}+1)`, `8(t^{1/3}+1)² ≤ cH`: `R_2^{(H)} ≤ R_2 ≤ cH` (`r2_iv`, modulo
  `ShparlinskiL3`).
-/

open Finset BigOperators E7.Korobov E7.Capacity

namespace E7.CapR2

section
variable {q : ℕ} [hq : Fact q.Prime]

/-- `r_2^{(H)}(c)`: ordered exponent pairs in `[0,H)²` -/
noncomputable def r2H (q H : ℕ) (c : ZMod q) : ℕ :=
  (univ.filter (fun a : Fin 2 → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = c)).card

/-- `r_2(c) = r_2^{(d)}(c)` -/
noncomputable def r2 (q : ℕ) (c : ZMod q) : ℕ := r2H q (ordT q) c

/-- `R_2^{(H)}(q) = max_{c ≠ 0} r_2^{(H)}(c)` -/
noncomputable def R2H (q H : ℕ) [NeZero q] : ℕ := (univ.filter (fun c : ZMod q => c ≠ 0)).sup (r2H q H)

/-- `R_2(q)` -/
noncomputable def R2 (q : ℕ) [NeZero q] : ℕ := R2H q (ordT q)

lemma r2H_le_R2H (H : ℕ) (c : ZMod q) (hc : c ≠ 0) : r2H q H c ≤ R2H q H :=
  le_sup (f := r2H q H) (mem_filter.mpr ⟨mem_univ _, hc⟩)

lemma R2H_le (H B : ℕ) (h : ∀ c : ZMod q, c ≠ 0 → r2H q H c ≤ B) : R2H q H ≤ B :=
  Finset.sup_le (fun c hc => h c (mem_filter.mp hc).2)

lemma r2_zero_le (hq2 : q ≠ 2) : r2 q 0 ≤ ordT q := E7.Capacity.pairs_zero hq2

/-- **(i)** `M_3(q) ≤ (1 + R_2(q))/d²` -/
theorem r2_i (hq2 : q ≠ 2) : M q 3 ≤ (1 + R2 q) / (ordT q : ℝ) ^ 2 := by
  have hqodd : Odd q := hq.out.odd_of_ne_two hq2
  have hT : 0 < ordT q := ordT_pos hqodd
  have hdr : (0:ℝ) < ordT q := by exact_mod_cast hT
  rw [M_le_iff]; intro r
  rw [conv_succ q 2 hqodd r]
  have h2 : ∀ c : ZMod q, conv q 2 c ≤ (R2 q : ℝ) / (ordT q : ℝ) ^ 2 + (if c = 0 then 1 / (ordT q : ℝ) else 0) := by
    intro c
    have e : conv q 2 c = (r2 q c : ℝ) / (ordT q : ℝ) ^ 2 := rfl
    rw [e]
    split_ifs with hc
    · subst hc
      have h' : (r2 q 0 : ℝ) ≤ ordT q := by exact_mod_cast r2_zero_le hq2
      calc (r2 q 0 : ℝ) / (ordT q : ℝ) ^ 2 ≤ (ordT q : ℝ) / (ordT q : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right h' (by positivity)
        _ = 1 / (ordT q : ℝ) := by field_simp
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · rw [add_zero]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast r2H_le_R2H (ordT q) c hc
  have hone : ((univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card : ℝ) ≤ 1 := by
    have : (univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card ≤ 1 := by
      rw [card_le_one]
      intro a ha a' ha'
      simp only [mem_filter, mem_univ, true_and] at ha ha'
      exact Fin.ext (pow_inj' hq2 a.isLt a'.isLt (by linear_combination ha' - ha))
    exact_mod_cast this
  set B := (R2 q : ℝ)
  calc (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), conv q 2 (r - 2 ^ (a : ℕ))
      ≤ (ordT q : ℝ)⁻¹ * ∑ a : Fin (ordT q), (B / (ordT q : ℝ) ^ 2 +
          (if r - 2 ^ (a : ℕ) = 0 then 1 / (ordT q : ℝ) else 0)) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => h2 _) (by positivity)
    _ = (ordT q : ℝ)⁻¹ * (ordT q * (B / (ordT q : ℝ) ^ 2) +
          ((univ.filter (fun a : Fin (ordT q) => r - 2 ^ (a : ℕ) = 0)).card : ℝ) * (1 / (ordT q : ℝ))) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_filter, sum_const,
          nsmul_eq_mul]
    _ ≤ (ordT q : ℝ)⁻¹ * (ordT q * (B / (ordT q : ℝ) ^ 2) + 1 * (1 / (ordT q : ℝ))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have := mul_le_mul_of_nonneg_right hone (show (0:ℝ) ≤ 1 / (ordT q : ℝ) by positivity)
        linarith
    _ = (1 + B) / (ordT q : ℝ) ^ 2 := by field_simp; ring

/-- `r_2^{(H)}(c) ≤ H` (the first exponent determines the second) -/
lemma r2H_le_H (hq2 : q ≠ 2) (H : ℕ) (hH : H ≤ ordT q) (c : ZMod q) : r2H q H c ≤ H := by
  unfold r2H
  calc _ ≤ (univ : Finset (Fin H)).card := by
        apply card_le_card_of_injOn (fun a => a 0)
        · intro a _; exact mem_coe.mpr (mem_univ _)
        · intro a ha a' ha' h
          rw [mem_coe, mem_filter] at ha ha'
          rw [Fin.sum_univ_two] at ha ha'; push_cast at ha ha'
          simp only at h
          have h1 : (2 : ZMod q) ^ (a 1 : ℕ) = 2 ^ (a' 1 : ℕ) := by rw [h] at ha; linear_combination ha.2 - ha'.2
          have e1 : a 1 = a' 1 := Fin.ext (pow_inj' hq2 (lt_of_lt_of_le (a 1).isLt hH)
            (lt_of_lt_of_le (a' 1).isLt hH) h1)
          funext i; fin_cases i
          · exact h
          · exact e1
    _ = H := by rw [card_univ, Fintype.card_fin]

/-- `r_2^{(H)}(c) ≤ r_2(c)` for `H ≤ d` -/
lemma r2H_le_r2 (H : ℕ) (hH : H ≤ ordT q) (c : ZMod q) : r2H q H c ≤ r2 q c := by
  unfold r2 r2H
  apply card_le_card_of_injOn (fun a => fun i => (⟨a i, lt_of_lt_of_le (a i).isLt hH⟩ : Fin (ordT q)))
  · intro a ha
    rw [mem_coe, mem_filter] at ha ⊢
    exact ⟨mem_univ _, ha.2⟩
  · intro a _ a' _ h
    funext i; have := congrFun h i; simp only [Fin.mk.injEq] at this; exact Fin.ext this

lemma R2H_le_R2 (H : ℕ) (hH : H ≤ ordT q) : R2H q H ≤ R2 q :=
  R2H_le H _ (fun c hc => (r2H_le_r2 H hH c).trans (r2H_le_R2H (ordT q) c hc))

lemma R2H_le_H (hq2 : q ≠ 2) (H : ℕ) (hH : H ≤ ordT q) : R2H q H ≤ H :=
  R2H_le H H (fun c _ => r2H_le_H hq2 H hH c)

/-- `2^a + 2^b ≢ 0` for `a, b < H ≤ d/2` -/
lemma pair_ne_zero (hq2 : q ≠ 2) (H : ℕ) (hdH : 2 * H ≤ ordT q) (a b : ℕ) (ha : a < H) (hb : b < H) :
    (2 : ZMod q) ^ a + 2 ^ b ≠ 0 := by
  have hu : IsUnit (2 : ZMod q) := isUnit_two (hq.out.odd_of_ne_two hq2)
  wlog hab : a ≤ b generalizing a b
  · rw [add_comm]; exact this b a hb ha (by omega)
  intro h
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hab
  have h1 : (2 : ZMod q) ^ i = -1 := by
    have : (2 : ZMod q) ^ a * (1 + 2 ^ i) = 0 := by rw [mul_add, mul_one, ← pow_add]; exact h
    rcases mul_eq_zero.mp this with h0 | h0
    · exact absurd h0 (hu.pow a).ne_zero
    · exact eq_neg_of_add_eq_zero_right h0
  have h2 : (2 : ZMod q) ^ (2 * i) = 1 := by rw [pow_mul', h1]; norm_num
  have hd : ordT q ∣ 2 * i := orderOf_dvd_of_pow_eq_one h2
  have hi0 : 2 * i = 0 := Nat.eq_zero_of_dvd_of_lt hd (by omega)
  have : i = 0 := by omega
  subst this
  rw [pow_zero] at h1
  have : (2 : ZMod q) = 0 := by linear_combination h1
  exact hu.ne_zero this

/-- **(ii)** -/
theorem r2_ii (hq2 : q ≠ 2) (H K : ℕ) (hK : 2 ≤ K) (hdH : 2 * H ≤ ordT q) (β : ZMod q) :
    (univ.filter (fun a : Fin K → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = β)).card ≤
      H ^ (K - 2) * R2H q H ∧ R2H q H ≤ min H (R2 q) := by
  refine ⟨?_, le_min (R2H_le_H hq2 H (by omega)) (R2H_le_R2 H (by omega))⟩
  obtain ⟨m, rfl⟩ : ∃ m, K = 2 + m := ⟨K - 2, by omega⟩
  set S := univ.filter (fun a : Fin (2 + m) → Fin H => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = β)
  set ρ : (Fin (2 + m) → Fin H) → (Fin m → Fin H) := fun a j => a (Fin.natAdd 2 j)
  rw [card_eq_sum_card_fiberwise (f := ρ) (t := univ) (fun _ _ => mem_coe.mpr (mem_univ _))]
  rw [show 2 + m - 2 = m by omega]
  refine le_trans (sum_le_sum (g := fun _ => R2H q H) ?_) (le_of_eq (by
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, smul_eq_mul]))
  intro w _
  have hsplit : ∀ a : Fin (2 + m) → Fin H, (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) =
      (((∑ i : Fin 2, 2 ^ (a (Fin.castAdd m i) : ℕ) : ℕ)) : ZMod q) +
        (((∑ j : Fin m, 2 ^ (a (Fin.natAdd 2 j) : ℕ) : ℕ)) : ZMod q) := by
    intro a
    push_cast
    rw [← Fin.sum_univ_add (f := fun i => (2 : ZMod q) ^ (a i : ℕ))]
  set γ : ZMod q := β - (((∑ j : Fin m, 2 ^ (w j : ℕ) : ℕ)) : ZMod q)
  by_cases hγ : γ = 0
  · -- empty fiber
    have : S.filter (fun a => ρ a = w) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro a ha hρ
      simp only [S, mem_filter, mem_univ, true_and] at ha
      rw [hsplit] at ha
      have hw : (((∑ j : Fin m, 2 ^ (a (Fin.natAdd 2 j) : ℕ) : ℕ)) : ZMod q) =
          (((∑ j : Fin m, 2 ^ (w j : ℕ) : ℕ)) : ZMod q) := by rw [← hρ]
      rw [hw] at ha
      have h0 : (((∑ i : Fin 2, 2 ^ (a (Fin.castAdd m i) : ℕ) : ℕ)) : ZMod q) = 0 := by
        rw [← hγ]; simp only [γ]; linear_combination ha
      rw [Fin.sum_univ_two] at h0; push_cast at h0
      exact pair_ne_zero hq2 H hdH _ _ (a _).isLt (a _).isLt h0
    rw [this, card_empty]; exact Nat.zero_le _
  · refine le_trans ?_ (r2H_le_R2H H γ hγ)
    unfold r2H
    apply card_le_card_of_injOn (fun a => fun i : Fin 2 => a (Fin.castAdd m i))
    · intro a ha
      rw [mem_coe, mem_filter] at ha
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have h1 := (mem_filter.mp ha.1).2
      rw [hsplit] at h1
      have hw : (((∑ j : Fin m, 2 ^ (a (Fin.natAdd 2 j) : ℕ) : ℕ)) : ZMod q) =
          (((∑ j : Fin m, 2 ^ (w j : ℕ) : ℕ)) : ZMod q) := by rw [← ha.2]
      rw [hw] at h1
      simp only [γ]; linear_combination h1
    · intro a ha a' ha' h
      rw [mem_coe, mem_filter] at ha ha'
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · exact congrFun h i
      · have e1 : a (Fin.natAdd 2 j) = w j := congrFun ha.2 j
        have e2 : a' (Fin.natAdd 2 j) = w j := congrFun ha'.2 j
        rw [e1, e2]

/-- binary uniqueness of a sum of two powers of two -/
lemma pow_pair_inj {a0 a1 b0 b1 : ℕ} (ha : a0 ≤ a1) (hb : b0 ≤ b1)
    (h : 2 ^ a0 + 2 ^ a1 = 2 ^ b0 + 2 ^ b1) : a0 = b0 ∧ a1 = b1 := by
  wlog hab : a0 ≤ b0 generalizing a0 a1 b0 b1
  · have := this hb ha h.symm (by omega); exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hb
  have h' : 2 ^ a0 * (1 + 2 ^ i) = 2 ^ a0 * (2 ^ j + 2 ^ (j + l)) := by
    rw [mul_add, mul_add, mul_one, ← pow_add, ← pow_add, ← pow_add, ← add_assoc]; exact h
  have h2 := Nat.eq_of_mul_eq_mul_left (by positivity) h'
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    simp only [pow_zero, zero_add] at h2
    have : 2 ^ i = 2 ^ l := by omega
    have hil := Nat.pow_right_injective (le_refl 2) this
    subst hil; exact ⟨by omega, rfl⟩
  · exfalso
    have hev : Even (2 ^ j + 2 ^ (j + l)) :=
      (Nat.even_pow.mpr ⟨even_two, by omega⟩).add (Nat.even_pow.mpr ⟨even_two, by omega⟩)
    rcases Nat.eq_zero_or_pos i with hi | hi
    · subst hi
      have h3 : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have h4 : 2 ≤ 2 ^ (j + l) := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (j + l) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simp at h2; omega
    · have hodd : Odd (1 + 2 ^ i) := by
        rw [add_comm]; exact (Nat.even_pow.mpr ⟨even_two, by omega⟩).add_one
      rw [h2] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) hev

/-- **(iii)** `q > 2^{H+1}` ⟹ `R_2^{(H)}(q) ≤ 2` -/
theorem r2_iii (H : ℕ) (hqH : 2 ^ (H + 1) < q) : R2H q H ≤ 2 := by
  apply R2H_le; intro c _
  unfold r2H
  calc _ ≤ (univ : Finset (Fin 2)).card := by
        apply card_le_card_of_injOn (fun a : Fin 2 → Fin H => if (a 0 : ℕ) ≤ a 1 then (0 : Fin 2) else 1)
        · intro a _; exact mem_coe.mpr (mem_univ _)
        · intro a ha a' ha' h
          rw [mem_coe, mem_filter, Fin.sum_univ_two] at ha ha'
          have hlt : ∀ x y : Fin H, 2 ^ (x : ℕ) + 2 ^ (y : ℕ) < q := by
            intro x y
            have h1 : 2 ^ (x : ℕ) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) x.isLt.le
            have h2 : 2 ^ (y : ℕ) ≤ 2 ^ H := Nat.pow_le_pow_right (by norm_num) y.isLt.le
            rw [pow_succ] at hqH; omega
          have heq : 2 ^ (a 0 : ℕ) + 2 ^ (a 1 : ℕ) = 2 ^ (a' 0 : ℕ) + 2 ^ (a' 1 : ℕ) := by
            have : ((2 ^ (a 0 : ℕ) + 2 ^ (a 1 : ℕ) : ℕ) : ZMod q) = ((2 ^ (a' 0 : ℕ) + 2 ^ (a' 1 : ℕ) : ℕ) : ZMod q) :=
              ha.2.trans ha'.2.symm
            rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at this
            exact this
          simp only at h
          funext i
          split_ifs at h with h1 h2 h2
          · have := pow_pair_inj h1 h2 heq
            fin_cases i
            · exact Fin.ext this.1
            · exact Fin.ext this.2
          · exact absurd h (by decide)
          · exact absurd h (by decide)
          · have := pow_pair_inj (by omega : (a 1 : ℕ) ≤ a 0) (by omega : (a' 1 : ℕ) ≤ a' 0) (by omega)
            fin_cases i
            · exact Fin.ext this.2
            · exact Fin.ext this.1
    _ = 2 := by simp

/-- **(iv)** modulo `ShparlinskiL3` -/
theorem r2_iv (hSV : ShparlinskiL3) (hq2 : q ≠ 2) (H : ℕ) (c : ℝ) (hdH : 2 * H ≤ ordT q)
    (hqt : 4 * (tq q : ℝ) * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ≤ q)
    (hc : 8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2 ≤ c * H) :
    R2H q H ≤ R2 q ∧ (R2 q : ℝ) ≤ c * H := by
  refine ⟨R2H_le_R2 H (by omega), ?_⟩
  set B := 8 * ((tq q : ℝ) ^ (1 / 3 : ℝ) + 1) ^ 2
  have hB0 : 0 ≤ B := by positivity
  have h1 : R2 q ≤ ⌊B⌋₊ := by
    apply R2H_le; intro c' hc'
    apply Nat.le_floor
    exact E7.Capacity.pairs_le hSV hq2 hqt c' hc'
  have h2 : (R2 q : ℝ) ≤ B := by
    calc (R2 q : ℝ) ≤ (⌊B⌋₊ : ℝ) := by exact_mod_cast h1
      _ ≤ B := Nat.floor_le hB0
  linarith

end

end E7.CapR2
