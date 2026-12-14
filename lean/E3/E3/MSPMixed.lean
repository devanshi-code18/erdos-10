import E3.MSPFourier
import E3.MSnatPieces
import E3.HUIter

/-!
# Theorem 10.31 (MS♮), piece P_d (`MixedTail`): combinatorial lemmas

* `prod_primes_modEq_iff`: for a finite set `T` of primes, `s ≡ R (mod q)` for all `q ∈ T` iff
  `s ≡ R (mod ∏ T)`.
* `exists_crt_primes`: a common solution of `R ≡ r_q (mod q)`, `q ∈ T`.
* `cellBox_eq_pi`, `cellCplx_sum_eq`: cells are products of progressions.
* `absorb`: the greedy absorption of middle orders of small relative order.
-/

namespace E3

namespace MSP

open Finset E3.MS

lemma prod_primes_modEq_iff (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (s R : ℕ) :
    (∀ q ∈ T, s % q = R % q) ↔ s % (∏ q ∈ T, q) = R % (∏ q ∈ T, q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [Nat.mod_one]
  | insert a T ha ih =>
    have hTp : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hap : a.Prime := hT a (mem_insert_self a T)
    have hcop : Nat.Coprime a (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hap (hTp q hq)).2 (fun h => ha (h ▸ hq))
    rw [prod_insert ha]
    have h := Nat.modEq_and_modEq_iff_modEq_mul (a := s) (b := R) hcop
    unfold Nat.ModEq at h
    rw [← h, ← ih hTp]
    simp only [mem_insert, forall_eq_or_imp]

lemma exists_crt_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (r : ℕ → ℕ) :
    ∃ R : ℕ, ∀ q ∈ T, R % q = r q % q := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T ha ih =>
    have hTp : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    have hap : a.Prime := hT a (mem_insert_self a T)
    obtain ⟨R', hR'⟩ := ih hTp
    have hcop : Nat.Coprime a (∏ q ∈ T, q) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hap (hTp q hq)).2 (fun h => ha (h ▸ hq))
    obtain ⟨R, hR1, hR2⟩ := Nat.chineseRemainder hcop (r a) R'
    refine ⟨R, ?_⟩
    intro q hq
    rcases mem_insert.1 hq with rfl | hq
    · exact hR1
    · have h2 : R % (∏ q ∈ T, q) = R' % (∏ q ∈ T, q) := hR2
      have h3 := (prod_primes_modEq_iff T hTp R R').2 h2 q hq
      rw [h3, hR' q hq]

/-! ## Cells as products of progressions -/

lemma cellBox_eq_pi (K H : ℕ) (Mv bv : Fin K → ℕ) (hM : ∀ j, 1 ≤ Mv j) :
    cellBox K H Mv bv = Fintype.piFinset (fun j => prog H (Mv j) (bv j % Mv j)) := by
  ext x
  simp only [cellBox, mem_filter, box, Fintype.mem_piFinset, mem_range]
  constructor
  · rintro ⟨h1, h2⟩ j
    exact (mem_prog (hM j) (Nat.mod_lt _ (hM j))).2 ⟨h1 j, h2 j⟩
  · intro h
    exact ⟨fun j => ((mem_prog (hM j) (Nat.mod_lt _ (hM j))).1 (h j)).1,
      fun j => ((mem_prog (hM j) (Nat.mod_lt _ (hM j))).1 (h j)).2⟩

lemma cellCplx_sum_eq (K M : ℕ) (hM0 : 0 < M) (Mv bv : Fin K → ℕ) (hM : ∀ j, 1 ≤ Mv j) (f : (Fin K → ℕ) → ℝ) :
    ∑ c ∈ cellCplx K M Mv bv, f (fun i => (c i : ℕ))
      = ∑ x ∈ Fintype.piFinset (fun j => prog M (Mv j) (bv j % Mv j)), f x := by
  apply Finset.sum_nbij' (fun (c : Fin K → Fin M) => fun i => (c i : ℕ))
    (fun (x : Fin K → ℕ) => fun i => if h : x i < M then (⟨x i, h⟩ : Fin M) else (⟨0, hM0⟩ : Fin M))
  · intro c hc
    simp only [cellCplx, mem_filter, mem_univ, true_and] at hc
    simp only [Fintype.mem_piFinset]
    intro j
    exact (mem_prog (hM j) (Nat.mod_lt _ (hM j))).2 ⟨(c j).isLt, hc j⟩
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    simp only [cellCplx, mem_filter, mem_univ, true_and]
    intro j
    have := (mem_prog (hM j) (Nat.mod_lt _ (hM j))).1 (hx j)
    simp only [this.1, dite_true]
    exact this.2
  · intro c _
    funext i
    simp [(c i).isLt]
  · intro x hx
    simp only [Fintype.mem_piFinset] at hx
    funext i
    have := (mem_prog (hM i) (Nat.mod_lt _ (hM i))).1 (hx i)
    simp [this.1]
  · intro c _; rfl

lemma cellCplx_card_eq (K M : ℕ) (hM0 : 0 < M) (Mv bv : Fin K → ℕ) (hM : ∀ j, 1 ≤ Mv j) :
    ((cellCplx K M Mv bv).card : ℝ) = ((Fintype.piFinset (fun j => prog M (Mv j) (bv j % Mv j))).card : ℝ) := by
  have := cellCplx_sum_eq K M hM0 Mv bv hM (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact this

/-! ## Greedy absorption -/

/-- **Absorption.** For a finite set `Lg`, positive `d`, `M₀ ≥ 1` and `X ≥ 1` there is `A ⊆ Lg` with
`lcm(M₀, lcm_{q∈A} d_q) ≤ M₀ X^{|A|}` and `d_q / gcd(d_q, lcm(M₀, lcm_A d)) ≥ X` for `q ∈ Lg ∖ A`. -/
lemma absorb (Lg : Finset ℕ) (d : ℕ → ℕ) (hd : ∀ q ∈ Lg, 0 < d q) (M₀ : ℕ) (hM₀ : 0 < M₀) (X : ℝ) (hX : 1 ≤ X) :
    ∃ A ⊆ Lg, ((Nat.lcm M₀ (A.lcm d) : ℕ) : ℝ) ≤ M₀ * X ^ A.card ∧
      ∀ q ∈ Lg \ A, X ≤ ((d q / Nat.gcd (d q) (Nat.lcm M₀ (A.lcm d)) : ℕ) : ℝ) := by
  classical
  have key : ∀ n : ℕ, ∀ A ⊆ Lg, (Lg \ A).card = n →
      ((Nat.lcm M₀ (A.lcm d) : ℕ) : ℝ) ≤ M₀ * X ^ A.card →
      ∃ A' ⊆ Lg, ((Nat.lcm M₀ (A'.lcm d) : ℕ) : ℝ) ≤ M₀ * X ^ A'.card ∧
        ∀ q ∈ Lg \ A', X ≤ ((d q / Nat.gcd (d q) (Nat.lcm M₀ (A'.lcm d)) : ℕ) : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro A hA hcard hb
      refine ⟨A, hA, hb, fun q hq => ?_⟩
      rw [card_eq_zero] at hcard
      rw [hcard] at hq; simp at hq
    | succ n ih =>
      intro A hA hcard hb
      by_cases hall : ∀ q ∈ Lg \ A, X ≤ ((d q / Nat.gcd (d q) (Nat.lcm M₀ (A.lcm d)) : ℕ) : ℝ)
      · exact ⟨A, hA, hb, hall⟩
      push_neg at hall
      obtain ⟨q, hq, hlt⟩ := hall
      rw [mem_sdiff] at hq
      set L := Nat.lcm M₀ (A.lcm d) with hL
      have hL0 : 0 < L := Nat.lcm_pos hM₀ (by
        apply Nat.pos_of_ne_zero; rw [Ne, Finset.lcm_eq_zero_iff]; rintro ⟨x, hxA, hx⟩; exact (hd x (hA hxA)).ne' hx)
      have hnew : Nat.lcm M₀ ((insert q A).lcm d) = Nat.lcm L (d q) := by
        rw [Finset.lcm_insert, hL]
        change Nat.lcm M₀ (Nat.lcm (d q) (A.lcm d)) = Nat.lcm (Nat.lcm M₀ (A.lcm d)) (d q)
        rw [Nat.lcm_comm (d q), ← Nat.lcm_assoc]
      have hlcm : Nat.lcm L (d q) = L * (d q / Nat.gcd (d q) L) := by
        rw [Nat.lcm, Nat.gcd_comm, Nat.mul_div_assoc _ (Nat.gcd_dvd_left _ _)]
      refine ih (insert q A) (insert_subset hq.1 hA) ?_ ?_
      · have : (Lg \ insert q A).card + 1 = (Lg \ A).card := by
          rw [show Lg \ A = insert q (Lg \ insert q A) by
            ext x; simp only [mem_sdiff, mem_insert]; constructor
            · rintro ⟨h1, h2⟩; by_cases hx : x = q
              · left; exact hx
              · right; exact ⟨h1, fun h => h.elim hx h2⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hq.1, hq.2⟩
              · exact ⟨h1, fun h => h2 (Or.inr h)⟩]
          rw [card_insert_of_notMem (by simp)]
        omega
      · rw [hnew, hlcm, card_insert_of_notMem hq.2]
        push_cast
        have hX0 : 0 ≤ X := by linarith
        calc (L : ℝ) * ((d q / Nat.gcd (d q) L : ℕ) : ℝ) ≤ (M₀ * X ^ A.card) * X := by
              apply mul_le_mul hb hlt.le (Nat.cast_nonneg _) (by positivity)
          _ = M₀ * X ^ (A.card + 1) := by ring
  exact key _ ∅ (empty_subset _) rfl (by simp [Nat.lcm_zero_right])

/-! ## Orders of powers of two -/

lemma orderOf_two_pow_cast (p M : ℕ) (hM : M ≠ 0) :
    orderOf ((2 ^ M : ℕ) : ZMod p) = ord2 p / Nat.gcd (ord2 p) M := by
  push_cast
  unfold ord2
  exact orderOf_pow' _ hM

lemma prod_primes_dvd_two_pow_sub (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) (M : ℕ)
    (h : ∀ q ∈ T, ord2 q ∣ M) : ord2 (∏ q ∈ T, q) ∣ M := by
  rw [HU.ord2_dvd_iff]
  apply Finset.prod_primes_dvd
  · intro q hq; exact (hT q hq).prime
  · intro q hq; exact (HU.ord2_dvd_iff q M).1 (h q hq)

lemma card_primeFactorsList_prod (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime) :
    (Nat.primeFactorsList (∏ q ∈ T, q)).length = T.card := by
  classical
  rw [← ArithmeticFunction.cardFactors_apply]
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha, ArithmeticFunction.cardFactors_mul (hT a (mem_insert_self a T)).ne_zero
      (Finset.prod_ne_zero_iff.2 (fun q hq => (hT q (mem_insert_of_mem hq)).ne_zero)),
      ArithmeticFunction.cardFactors_apply_prime (hT a (mem_insert_self a T)),
      ih (fun q hq => hT q (mem_insert_of_mem hq)), card_insert_of_notMem ha]
    ring

lemma odd_prod_primes (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) : Odd (∏ q ∈ T, q) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [prod_insert ha]
    exact Odd.mul ((hT a (mem_insert_self a T)).1.odd_of_ne_two (hT a (mem_insert_self a T)).2)
      (ih (fun q hq => hT q (mem_insert_of_mem hq)))

lemma lcm_le_prod_ord (T : Finset ℕ) (hT : ∀ q ∈ T, q.Prime ∧ q ≠ 2) :
    ((T.lcm ord2 : ℕ) : ℝ) ≤ ∏ q ∈ T, (q : ℝ) := by
  have h1 : T.lcm ord2 ∣ ∏ q ∈ T, ord2 q := Finset.lcm_dvd_prod T ord2
  have hpos : 0 < ∏ q ∈ T, ord2 q := Finset.prod_pos (fun q hq => by
    haveI : NeZero q := ⟨(hT q hq).1.ne_zero⟩
    exact HU.ord2_pos_of_odd ((hT q hq).1.odd_of_ne_two (hT q hq).2))
  have h2 : ((T.lcm ord2 : ℕ) : ℝ) ≤ ((∏ q ∈ T, ord2 q : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hpos h1
  refine h2.trans ?_
  push_cast
  apply Finset.prod_le_prod₀ (fun q _ => Nat.cast_nonneg _)
  intro q hq
  have := Nat.le_of_dvd (by have := (hT q hq).1.two_le; omega) (HU.ord2_dvd_sub_one (hT q hq).1 (hT q hq).2)
  exact_mod_cast (show ord2 q ≤ q by omega)

/-! ## The one-coordinate bound -/

/-- Number of large middle primes allowed. -/
noncomputable def B1 (a ω : ℝ) : ℕ := ⌊a / ω⌋₊

/-- Absorption threshold exponent `χ`. -/
noncomputable def chiP (a η ω : ℝ) : ℝ := η / (16 * ((B1 a ω : ℝ) + 1))

/-- Bourgain–Chang exponent `δ`. -/
noncomputable def deltaP (a η ω : ℝ) (r : ℕ) : ℝ := chiP a η ω / (4 * (a + 2 * r + 2))

lemma chiP_pos {a η ω : ℝ} (hη : 0 < η) : 0 < chiP a η ω := by unfold chiP; positivity

lemma chiP_mul_le (a η ω : ℝ) (hη : 0 < η) : chiP a η ω * (B1 a ω : ℝ) ≤ η / 16 := by
  unfold chiP
  have h : (0 : ℝ) < (B1 a ω : ℝ) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma chiP_le (a η ω : ℝ) (hη : 0 < η) : chiP a η ω ≤ η / 16 := by
  unfold chiP
  have h : (1 : ℝ) ≤ (B1 a ω : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (B1 a ω); linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma deltaP_pos {a η ω : ℝ} (r : ℕ) (ha : 0 < a) (hη : 0 < η) : 0 < deltaP a η ω r := by
  unfold deltaP; have := chiP_pos (a := a) (ω := ω) hη; positivity

lemma deltaP_mul_le (a η ω : ℝ) (r : ℕ) (ha : 0 < a) (hη : 0 < η) :
    deltaP a η ω r * (a + 2 * r) ≤ chiP a η ω / 4 := by
  unfold deltaP
  have hc := chiP_pos (a := a) (ω := ω) hη
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

lemma rpow_le_of_le {H : ℕ} (hH : 1 < H) {x y : ℝ} (h : x ≤ y) : (H : ℝ) ^ x ≤ (H : ℝ) ^ y :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH.le) h

lemma rpow_lt_of_lt {H : ℕ} (hH : 1 < H) {x y : ℝ} (h : x < y) : (H : ℝ) ^ x < (H : ℝ) ^ y :=
  Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hH) h

/-- **One-coordinate bound.** -/
theorem coord_bound (hBC : BourgainChangCor45) (a η ω : ℝ) (r : ℕ) (ha : 0 < a) (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (H : ℕ) (S J : Finset ℕ) (Mj c n ξ : ℕ),
      1 < H →
      (∀ q ∈ S, q.Prime ∧ q ≠ 2 ∧ (ord2 q : ℝ) < (H : ℝ) ^ η) →
      (∀ p ∈ J, p.Prime ∧ p ≠ 2 ∧ (H : ℝ) ^ η ≤ ord2 p) →
      (∏ q ∈ S ∪ J, (q : ℝ)) ≤ (H : ℝ) ^ (a + 2 * r) →
      (∏ q ∈ S.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω), (q : ℝ)) ≤ (H : ℝ) ^ (η / 4) →
      (S.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (H : ℝ) ^ ω)).card ≤ B1 a ω →
      J.card ≤ r → 1 ≤ Mj → (Mj : ℝ) ≤ (H : ℝ) ^ (η / 16) → (∃ p₀ ∈ J, ¬ p₀ ∣ ξ) →
      ∃ T k mr : ℕ, (H : ℝ) ^ (5 * η / 8) ≤ T ∧ 1 ≤ k ∧ (k : ℝ) ≤ (H : ℝ) ^ (3 * η / 8) ∧
        (mr : ℝ) ^ deltaP a η ω r ≤ (H : ℝ) ^ (η / 64) ∧
        ‖∑ t ∈ range n, eN (∏ q ∈ S ∪ J, q) ((ξ * 2 ^ (c + Mj * t) : ℕ) : ℤ)‖
          ≤ (n : ℝ) * (T : ℝ) ^ (-ε) + k * (((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + (mr : ℝ) ^ deltaP a η ω r + 2) := by
  classical
  set δ := deltaP a η ω r with hδdef
  set χ := chiP a η ω with hχdef
  have hδ : 0 < δ := deltaP_pos r ha hη
  have hχ : 0 < χ := chiP_pos hη
  obtain ⟨ε, hε, hε2, hpa⟩ := prog_sum_absorbed hBC δ hδ (r + B1 a ω + 1)
  refine ⟨ε, hε, hε2, fun H S J Mj c n ξ hH hS hJ hN hsmall hlarge hJr hMj1 hMj ⟨p₀, hp₀J, hp₀ξ⟩ => ?_⟩
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  -- disjointness
  have hdisj : ∀ q, q ∈ S → q ∉ J := by
    intro q hqS hqJ
    have h1 := (hS q hqS).2.2
    have h2 := (hJ q hqJ).2.2
    linarith
  set U := S ∪ J with hUdef
  have hU : ∀ q ∈ U, q.Prime ∧ q ≠ 2 := by
    intro q hq
    rcases mem_union.1 hq with h | h
    · exact ⟨(hS q h).1, (hS q h).2.1⟩
    · exact ⟨(hJ q h).1, (hJ q h).2.1⟩
  -- conductor
  set Dv := U.filter (fun q => q ∣ ξ) with hDvdef
  set T' := U.filter (fun q => ¬ q ∣ ξ) with hT'def
  set g := ∏ q ∈ Dv, q with hgdef
  set m := ∏ q ∈ T', q with hmdef
  have hNgm : ∏ q ∈ U, q = g * m := (prod_filter_mul_prod_filter_not U (fun q => q ∣ ξ) (f := fun q => q)).symm
  have hg0 : g ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hU q (mem_filter.1 hq).1).1.ne_zero)
  have hgξ : g ∣ ξ := Finset.prod_primes_dvd ξ (fun q hq => (hU q (mem_filter.1 hq).1).1.prime)
    (fun q hq => (mem_filter.1 hq).2)
  obtain ⟨ξ', hξ'⟩ := hgξ
  have hξ'cop : Nat.Coprime ξ' m := by
    apply Nat.Coprime.prod_right
    intro q hq
    rw [mem_filter] at hq
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd (hU q hq.1).1]
    intro hd; exact hq.2 (hξ' ▸ Dvd.dvd.mul_left hd g)
  have hred : ∀ y : ℕ, eN (∏ q ∈ U, q) ((ξ * y : ℕ) : ℤ) = eN m ((ξ' * y : ℕ) : ℤ) := by
    intro y
    rw [hNgm, hξ', show ((g * ξ' * y : ℕ) : ℤ) = (g : ℤ) * ((ξ' * y : ℕ) : ℤ) by push_cast; ring]
    exact HU.eN_mul_left g m hg0 _
  -- absorption
  set Small := S.filter (fun q : ℕ => (q : ℝ) ≤ (H : ℝ) ^ ω) with hSmalldef
  set M₀ := Nat.lcm Mj (Small.lcm ord2) with hM₀def
  have hSmallpos : 0 < Small.lcm ord2 := by
    apply Nat.pos_of_ne_zero; rw [Ne, Finset.lcm_eq_zero_iff]; rintro ⟨q, hq, h0⟩
    have hqS := (mem_filter.1 hq).1
    haveI : NeZero q := ⟨(hS q hqS).1.ne_zero⟩
    exact (HU.ord2_pos_of_odd ((hS q hqS).1.odd_of_ne_two (hS q hqS).2.1)).ne' h0
  have hM₀pos : 0 < M₀ := Nat.lcm_pos hMj1 hSmallpos
  set Large := T'.filter (fun q : ℕ => q ∈ S ∧ ¬ (q : ℝ) ≤ (H : ℝ) ^ ω) with hLargedef
  have hLargeS : Large ⊆ S.filter (fun q : ℕ => ¬ (q : ℝ) ≤ (H : ℝ) ^ ω) := by
    intro q hq; simp only [hLargedef, mem_filter] at hq ⊢; exact ⟨hq.2.1, hq.2.2⟩
  have hLargepos : ∀ q ∈ Large, 0 < ord2 q := by
    intro q hq
    have hqS := (mem_filter.1 hq).2.1
    haveI : NeZero q := ⟨(hS q hqS).1.ne_zero⟩
    exact HU.ord2_pos_of_odd ((hS q hqS).1.odd_of_ne_two (hS q hqS).2.1)
  have hX1 : (1 : ℝ) ≤ (H : ℝ) ^ χ := Real.one_le_rpow hH1.le hχ.le
  obtain ⟨A, hAL, hAbound, hAstop⟩ := absorb Large ord2 hLargepos M₀ hM₀pos ((H : ℝ) ^ χ) hX1
  set Mst := Nat.lcm M₀ (A.lcm ord2) with hMstdef
  have hMjM₀ : Mj ∣ M₀ := Nat.dvd_lcm_left _ _
  have hM₀Mst : M₀ ∣ Mst := Nat.dvd_lcm_left _ _
  have hMjMst : Mj ∣ Mst := hMjM₀.trans hM₀Mst
  have hApos : 0 < A.lcm ord2 := by
    apply Nat.pos_of_ne_zero; rw [Ne, Finset.lcm_eq_zero_iff]; rintro ⟨q, hq, h0⟩
    exact (hLargepos q (hAL hq)).ne' h0
  have hMstpos : 0 < Mst := Nat.lcm_pos hM₀pos hApos
  -- (F1) size of `M*`
  have hM₀le : (M₀ : ℝ) ≤ (H : ℝ) ^ (η / 16 + η / 4) := by
    have h1 : M₀ ≤ Mj * Small.lcm ord2 := Nat.le_of_dvd (Nat.mul_pos hMj1 hSmallpos) (Nat.lcm_dvd_mul _ _)
    have h2 : ((Small.lcm ord2 : ℕ) : ℝ) ≤ (H : ℝ) ^ (η / 4) :=
      (lcm_le_prod_ord Small (fun q hq => ⟨(hS q (mem_filter.1 hq).1).1, (hS q (mem_filter.1 hq).1).2.1⟩)).trans hsmall
    calc (M₀ : ℝ) ≤ ((Mj * Small.lcm ord2 : ℕ) : ℝ) := by exact_mod_cast h1
      _ = (Mj : ℝ) * ((Small.lcm ord2 : ℕ) : ℝ) := by push_cast; ring
      _ ≤ (H : ℝ) ^ (η / 16) * (H : ℝ) ^ (η / 4) := mul_le_mul hMj h2 (Nat.cast_nonneg _) (by positivity)
      _ = (H : ℝ) ^ (η / 16 + η / 4) := (Real.rpow_add hH0 _ _).symm
  have hAcard : A.card ≤ B1 a ω := (card_le_card hAL).trans ((card_le_card hLargeS).trans hlarge)
  have hXA : ((H : ℝ) ^ χ) ^ A.card ≤ (H : ℝ) ^ (η / 16) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le]
    apply rpow_le_of_le hH
    calc χ * (A.card : ℝ) ≤ χ * (B1 a ω : ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hAcard) hχ.le
      _ ≤ η / 16 := chiP_mul_le a η ω hη
  have hMstle : (Mst : ℝ) ≤ (H : ℝ) ^ (3 * η / 8) := by
    calc (Mst : ℝ) ≤ M₀ * ((H : ℝ) ^ χ) ^ A.card := hAbound
      _ ≤ (H : ℝ) ^ (η / 16 + η / 4) * (H : ℝ) ^ (η / 16) :=
          mul_le_mul hM₀le hXA (by positivity) (by positivity)
      _ = (H : ℝ) ^ (3 * η / 8) := by rw [← Real.rpow_add hH0]; ring_nf
  -- the split of the conductor
  set Pa : ℕ → Prop := fun q => q ∈ S ∧ ((q : ℝ) ≤ (H : ℝ) ^ ω ∨ q ∈ A) with hPadef
  set Ta := T'.filter Pa with hTadef
  set Tr := T'.filter (fun q => ¬ Pa q) with hTrdef
  set ma := ∏ q ∈ Ta, q with hmadef
  set mr := ∏ q ∈ Tr, q with hmrdef
  have hT'U : T' ⊆ U := filter_subset _ _
  have hTaP : ∀ q ∈ Ta, q.Prime ∧ q ≠ 2 := fun q hq => hU q (hT'U (mem_filter.1 hq).1)
  have hTrP : ∀ q ∈ Tr, q.Prime ∧ q ≠ 2 := fun q hq => hU q (hT'U (mem_filter.1 hq).1)
  have hm_eq : m = ma * mr := (prod_filter_mul_prod_filter_not T' Pa (f := fun q => q)).symm
  have hma0 : ma ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hTaP q hq).1.ne_zero)
  have hp₀Tr : p₀ ∈ Tr := by
    simp only [hTrdef, hT'def, mem_filter, hUdef, mem_union]
    refine ⟨⟨Or.inr hp₀J, hp₀ξ⟩, fun h => hdisj p₀ h.1 hp₀J⟩
  have hmr0 : mr ≠ 0 := Finset.prod_ne_zero_iff.2 (fun q hq => (hTrP q hq).1.ne_zero)
  have hp₀mr : p₀ ∣ mr := Finset.dvd_prod_of_mem _ hp₀Tr
  have hmr1 : 1 < mr := lt_of_lt_of_le (hJ p₀ hp₀J).1.one_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hmr0) hp₀mr)
  have hcop : Nat.Coprime ma mr := by
    apply Nat.Coprime.prod_left; intro a' ha'
    apply Nat.Coprime.prod_right; intro b' hb'
    have hab : a' ≠ b' := by
      rintro rfl
      exact (mem_filter.1 hb').2 (mem_filter.1 ha').2
    exact (Nat.coprime_primes (hTaP a' ha').1 (hTrP b' hb').1).2 hab
  have hξ'mr : Nat.Coprime ξ' mr := Nat.Coprime.coprime_dvd_right (hm_eq ▸ dvd_mul_left mr ma) hξ'cop
  obtain ⟨ξa, ξr, hξr, hsplit⟩ := char_split ma mr ξ' hma0 hmr0 hcop hξ'mr
  -- k
  set k := Mst / Mj with hkdef
  have hMjk : Mj * k = Mst := Nat.mul_div_cancel' hMjMst
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, mul_zero] at hMjk; omega
    · exact h
  have hkle : (k : ℝ) ≤ (H : ℝ) ^ (3 * η / 8) := by
    have : k ≤ Mst := by rw [← hMjk]; exact Nat.le_mul_of_pos_left k hMj1
    exact (by exact_mod_cast this : (k : ℝ) ≤ Mst).trans hMstle
  -- size of `mr`
  have hmrle : (mr : ℝ) ≤ (H : ℝ) ^ (a + 2 * r) := by
    have h1 : mr ∣ ∏ q ∈ U, q := by
      rw [hNgm, hm_eq]; exact ⟨g * ma, by ring⟩
    have hUpos : 0 < ∏ q ∈ U, q := Finset.prod_pos (fun q hq => (hU q hq).1.pos)
    have h2 : (mr : ℝ) ≤ ((∏ q ∈ U, q : ℕ) : ℝ) := by exact_mod_cast Nat.le_of_dvd hUpos h1
    refine h2.trans ?_
    push_cast; exact hN
  have hmrδ : (mr : ℝ) ^ δ ≤ (H : ℝ) ^ (χ / 4) := by
    calc (mr : ℝ) ^ δ ≤ ((H : ℝ) ^ (a + 2 * r)) ^ δ := Real.rpow_le_rpow (Nat.cast_nonneg _) hmrle hδ.le
      _ = (H : ℝ) ^ (δ * (a + 2 * r)) := by rw [← Real.rpow_mul hH0.le]; ring_nf
      _ ≤ (H : ℝ) ^ (χ / 4) := rpow_le_of_le hH (deltaP_mul_le a η ω r ha hη)
  have hmrδ' : (mr : ℝ) ^ δ ≤ (H : ℝ) ^ (η / 64) :=
    hmrδ.trans (rpow_le_of_le hH (by have := chiP_le a η ω hη; linarith))
  -- orders
  have hord_tail : ∀ p ∈ J, (H : ℝ) ^ (5 * η / 8) ≤ (orderOf ((2 ^ Mst : ℕ) : ZMod p) : ℝ) := by
    intro p hp
    rw [orderOf_two_pow_cast p Mst hMstpos.ne']
    have hd := (hJ p hp).2.2
    have hgle : Nat.gcd (ord2 p) Mst ≤ Mst := Nat.le_of_dvd hMstpos (Nat.gcd_dvd_right _ _)
    have hgpos : 0 < Nat.gcd (ord2 p) Mst := Nat.gcd_pos_of_pos_right _ hMstpos
    rw [Nat.cast_div (Nat.gcd_dvd_left _ _) (by exact_mod_cast hgpos.ne')]
    have hgr : (Nat.gcd (ord2 p) Mst : ℝ) ≤ (H : ℝ) ^ (3 * η / 8) := (by exact_mod_cast hgle : _ ≤ (Mst : ℝ)).trans hMstle
    have hgr0 : (0 : ℝ) < Nat.gcd (ord2 p) Mst := by exact_mod_cast hgpos
    rw [le_div_iff₀ hgr0]
    calc (H : ℝ) ^ (5 * η / 8) * (Nat.gcd (ord2 p) Mst : ℝ) ≤ (H : ℝ) ^ (5 * η / 8) * (H : ℝ) ^ (3 * η / 8) :=
          mul_le_mul_of_nonneg_left hgr (by positivity)
      _ = (H : ℝ) ^ η := by rw [← Real.rpow_add hH0]; ring_nf
      _ ≤ ord2 p := hd
  have hBC_hyp : ∀ p ∈ mr.primeFactors, (mr : ℝ) ^ δ < (orderOf ((2 ^ (Mj * k) : ℕ) : ZMod p) : ℝ) := by
    intro p hp
    rw [hmrdef, Nat.primeFactors_prod (fun q hq => (hTrP q hq).1)] at hp
    rw [hMjk]
    have hpT' := (mem_filter.1 hp).1
    have hpU := hT'U hpT'
    have hnP := (mem_filter.1 hp).2
    rcases mem_union.1 hpU with hpS | hpJ
    · -- unabsorbed large middle prime
      have hpbig : ¬ (p : ℝ) ≤ (H : ℝ) ^ ω := fun h => hnP ⟨hpS, Or.inl h⟩
      have hpA : p ∉ A := fun h => hnP ⟨hpS, Or.inr h⟩
      have hpL : p ∈ Large \ A := mem_sdiff.2 ⟨mem_filter.2 ⟨hpT', hpS, hpbig⟩, hpA⟩
      have h1 := hAstop p hpL
      rw [orderOf_two_pow_cast p Mst hMstpos.ne']
      calc (mr : ℝ) ^ δ ≤ (H : ℝ) ^ (χ / 4) := hmrδ
        _ < (H : ℝ) ^ χ := rpow_lt_of_lt hH (by linarith)
        _ ≤ _ := h1
    · calc (mr : ℝ) ^ δ ≤ (H : ℝ) ^ (η / 64) := hmrδ'
        _ < (H : ℝ) ^ (5 * η / 8) := rpow_lt_of_lt hH (by linarith)
        _ ≤ _ := hord_tail p hpJ
  have hΩ : (Nat.primeFactorsList mr).length < r + B1 a ω + 1 := by
    rw [hmrdef, card_primeFactorsList_prod Tr (fun q hq => (hTrP q hq).1)]
    have hsub : Tr ⊆ J ∪ Large := by
      intro q hq
      have hqT' := (mem_filter.1 hq).1
      have hnP := (mem_filter.1 hq).2
      rcases mem_union.1 (hT'U hqT') with hqS | hqJ
      · exact mem_union_right _ (mem_filter.2 ⟨hqT', hqS, fun h => hnP ⟨hqS, Or.inl h⟩⟩)
      · exact mem_union_left _ hqJ
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := (card_le_card hLargeS).trans hlarge
    omega
  have hodd : Odd mr := odd_prod_primes Tr hTrP
  have hordma : ord2 ma ∣ Mj * k := by
    rw [hMjk]
    apply prod_primes_dvd_two_pow_sub Ta (fun q hq => (hTaP q hq).1)
    intro q hq
    have hPq := (mem_filter.1 hq).2
    rcases hPq.2 with hsm | hA
    · have hqSm : q ∈ Small := mem_filter.2 ⟨hPq.1, hsm⟩
      exact (Finset.dvd_lcm hqSm).trans ((Nat.dvd_lcm_right _ _).trans hM₀Mst)
    · exact (Finset.dvd_lcm hA).trans (Nat.dvd_lcm_right _ _)
  -- T
  set T := orderOf ((2 ^ (Mj * k) : ℕ) : ZMod mr) with hTdef
  have hTge : (H : ℝ) ^ (5 * η / 8) ≤ T := by
    have h1 : orderOf ((2 ^ Mst : ℕ) : ZMod p₀) ∣ T := by
      rw [hTdef, hMjk]
      have := orderOf_map_dvd (ZMod.castHom hp₀mr (ZMod p₀)).toMonoidHom ((2 ^ Mst : ℕ) : ZMod mr)
      have hmap : (ZMod.castHom hp₀mr (ZMod p₀)).toMonoidHom ((2 ^ Mst : ℕ) : ZMod mr) = ((2 ^ Mst : ℕ) : ZMod p₀) := by
        change (ZMod.castHom hp₀mr (ZMod p₀)) ((2 ^ Mst : ℕ) : ZMod mr) = _
        exact map_natCast _ _
      rwa [hmap] at this
    haveI : NeZero mr := ⟨hmr0⟩
    have hTpos : 0 < T := by
      rw [hTdef]
      apply orderOf_pos_iff.2
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨ord2 mr, HU.ord2_pos_of_odd hodd, ?_⟩
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]
      unfold ord2
      rw [pow_orderOf_eq_one, one_pow]
    exact (hord_tail p₀ hp₀J).trans (by exact_mod_cast Nat.le_of_dvd hTpos h1)
  refine ⟨T, k, mr, hTge, hk1, hkle, hmrδ', ?_⟩
  have hterm : ∀ t, eN (∏ q ∈ U, q) ((ξ * 2 ^ (c + Mj * t) : ℕ) : ℤ)
      = eN ma ((ξa * 2 ^ (c + Mj * t) : ℕ) : ℤ) * eN mr ((ξr * 2 ^ (c + Mj * t) : ℕ) : ℤ) := by
    intro t
    rw [hred, hm_eq, hsplit]
  simp only [hterm]
  exact hpa ma mr ξa ξr Mj k c n hma0 hmr1 (by omega) hΩ hodd hBC_hyp hξr hordma

/-! ## Numerics of the one-coordinate bound -/

lemma coord_numeric (H n k T mr : ℕ) (η ε δ : ℝ) (hη : 0 < η) (hε : 0 < ε) (hε2 : ε ≤ 1 / 2) (hδ : 0 < δ)
    (hH : 1 < H) (hn : (H : ℝ) ^ (15 * η / 16) ≤ n) (hT : (H : ℝ) ^ (5 * η / 8) ≤ T) (hk1 : 1 ≤ k)
    (hk : (k : ℝ) ≤ (H : ℝ) ^ (3 * η / 8)) (hmr : (mr : ℝ) ^ δ ≤ (H : ℝ) ^ (η / 64))
    (h6 : 6 ≤ (H : ℝ) ^ (η * ε / 16)) :
    (n : ℝ) * (T : ℝ) ^ (-ε) + k * (((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + (mr : ℝ) ^ δ + 2)
      ≤ (n : ℝ) * (H : ℝ) ^ (-(η * ε / 2)) := by
  have hH1 : (1 : ℝ) < H := by exact_mod_cast hH
  have hH0 : (0 : ℝ) < H := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  set E := (H : ℝ) ^ (-(9 * η * ε / 16)) with hEdef
  have hE0 : 0 < E := by positivity
  -- term 1
  have h1 : (n : ℝ) * (T : ℝ) ^ (-ε) ≤ n * E := by
    apply mul_le_mul_of_nonneg_left _ hn0.le
    calc (T : ℝ) ^ (-ε) ≤ ((H : ℝ) ^ (5 * η / 8)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hT (by linarith)
      _ = (H : ℝ) ^ (-(5 * η * ε / 8)) := by rw [← Real.rpow_mul hH0.le]; ring_nf
      _ ≤ E := rpow_le_of_le hH (by nlinarith)
  -- n/k ≥ H^{9η/16}
  have hnk : (H : ℝ) ^ (9 * η / 16) ≤ (n : ℝ) / k := by
    rw [le_div_iff₀ hk0]
    calc (H : ℝ) ^ (9 * η / 16) * k ≤ (H : ℝ) ^ (9 * η / 16) * (H : ℝ) ^ (3 * η / 8) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = (H : ℝ) ^ (15 * η / 16) := by rw [← Real.rpow_add hH0]; ring_nf
      _ ≤ n := hn
  have hnk1 : (1 : ℝ) ≤ (n : ℝ) / k := le_trans (Real.one_le_rpow hH1.le (by positivity)) hnk
  have hkn : k ≤ n := by
    have : (k : ℝ) ≤ n := by rw [one_le_div hk0] at hnk1; exact hnk1
    exact_mod_cast this
  have hdiv1 : 1 ≤ n / k := (Nat.one_le_div_iff (by omega)).2 hkn
  have hfl : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
  have hcnt : ((n / k + 1 : ℕ) : ℝ) ≤ 2 * ((n : ℝ) / k) := by
    push_cast
    have : (1 : ℝ) ≤ ((n / k : ℕ) : ℝ) := by exact_mod_cast hdiv1
    linarith
  -- term 2
  have h2 : (k : ℝ) * ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) ≤ 2 * n * E := by
    have hx0 : (0 : ℝ) < 2 * ((n : ℝ) / k) := by positivity
    have step1 : ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) ≤ (2 * ((n : ℝ) / k)) ^ (1 - ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcnt (by linarith)
    have step2 : (2 * ((n : ℝ) / k)) ^ (1 - ε) = 2 * ((n : ℝ) / k) * (2 * ((n : ℝ) / k)) ^ (-ε) := by
      rw [show (1 : ℝ) - ε = 1 + (-ε) by ring, Real.rpow_add hx0, Real.rpow_one]
    have step3 : (2 * ((n : ℝ) / k)) ^ (-ε) ≤ E := by
      calc (2 * ((n : ℝ) / k)) ^ (-ε) ≤ ((H : ℝ) ^ (9 * η / 16)) ^ (-ε) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = E := by rw [← Real.rpow_mul hH0.le, hEdef]; ring_nf
    calc (k : ℝ) * ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) ≤ k * (2 * ((n : ℝ) / k) * (2 * ((n : ℝ) / k)) ^ (-ε)) := by
          rw [← step2]; exact mul_le_mul_of_nonneg_left step1 hk0.le
      _ = 2 * n * (2 * ((n : ℝ) / k)) ^ (-ε) := by field_simp
      _ ≤ 2 * n * E := mul_le_mul_of_nonneg_left step3 (by positivity)
  -- term 3
  have h3 : (k : ℝ) * ((mr : ℝ) ^ δ + 2) ≤ 3 * n * E := by
    have hb : (mr : ℝ) ^ δ + 2 ≤ 3 * (H : ℝ) ^ (η / 64) := by
      have : (1 : ℝ) ≤ (H : ℝ) ^ (η / 64) := Real.one_le_rpow hH1.le (by positivity)
      linarith
    have hE' : (H : ℝ) ^ (3 * η / 8) * (H : ℝ) ^ (η / 64) ≤ n * E := by
      calc (H : ℝ) ^ (3 * η / 8) * (H : ℝ) ^ (η / 64) = (H : ℝ) ^ (15 * η / 16) * (H : ℝ) ^ (-(35 * η / 64)) := by
            rw [← Real.rpow_add hH0, ← Real.rpow_add hH0]; ring_nf
        _ ≤ n * E := by
            apply mul_le_mul hn (rpow_le_of_le hH (by nlinarith)) (by positivity) hn0.le
    calc (k : ℝ) * ((mr : ℝ) ^ δ + 2) ≤ (H : ℝ) ^ (3 * η / 8) * (3 * (H : ℝ) ^ (η / 64)) :=
          mul_le_mul hk hb (by positivity) (by positivity)
      _ = 3 * ((H : ℝ) ^ (3 * η / 8) * (H : ℝ) ^ (η / 64)) := by ring
      _ ≤ 3 * (n * E) := by linarith
      _ = 3 * n * E := by ring
  have hEsplit : E = (H : ℝ) ^ (-(η * ε / 16)) * (H : ℝ) ^ (-(η * ε / 2)) := by
    rw [hEdef, ← Real.rpow_add hH0]; ring_nf
  have h6' : 6 * (H : ℝ) ^ (-(η * ε / 16)) ≤ 1 := by
    rw [Real.rpow_neg hH0.le]
    have : 0 < (H : ℝ) ^ (η * ε / 16) := by positivity
    rw [← div_eq_mul_inv, div_le_one this]; exact h6
  have htot : (n : ℝ) * (T : ℝ) ^ (-ε) + k * (((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + (mr : ℝ) ^ δ + 2) ≤ 6 * n * E := by
    have : (k : ℝ) * (((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + (mr : ℝ) ^ δ + 2)
        = k * ((n / k + 1 : ℕ) : ℝ) ^ (1 - ε) + k * ((mr : ℝ) ^ δ + 2) := by ring
    rw [this]; linarith
  refine htot.trans ?_
  rw [hEsplit]
  have hpos : 0 ≤ (n : ℝ) * (H : ℝ) ^ (-(η * ε / 2)) := by positivity
  nlinarith

end MSP

end E3
