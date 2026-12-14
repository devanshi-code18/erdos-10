import E7.Pairs
import E7.KorobovLevel

/-!
# E7 / Lemma 10.15 (`lem:barriers-pairs`) (b) and consequence (b)

(b) `|Σ|² ≤ d[H + d(J²/d'' + J) + J²(d/d' + 1 + log q')√q']`.
Consequence (b), coordinator-corrected form (14 Dec 2026): for every `A > 0`, `η > 0` there is
`H₀` such that for `H ≥ H₀`, if `q' ≤ AH`, `d' ≥ √q'·H^{2η}`, `d'' ≥ H^{2η}` and
`√(AH)·H^{2η}·log H ≤ d ≤ H^{1−2η}`, then `|Σ| ≤ 3H^{1−η}` (the paper's `H^{1−η}` does not follow:
its first term `dH` alone can equal `H^{2−2η}`).
Tier T1, kernel (via Korobov's bound).
-/

open Finset Complex BigOperators E7.Char E7.Korobov Filter

namespace E7.PairsB

open E7.KorobovGen (ordB ordB_pos)
open E7.Pairs

/-- an initial-segment lemma: a downward-closed predicate cuts `range d` in an initial segment -/
lemma filter_range_initial (P : ℕ → Prop) [DecidablePred P] (h : ∀ r, P (r + 1) → P r) :
    ∀ d, (range d).filter P = range ((range d).filter P).card := by
  have hdown : ∀ n r, r ≤ n → P n → P r := by
    intro n
    induction n with
    | zero => intro r hr hp; rw [Nat.le_zero.mp hr]; exact hp
    | succ n ih =>
      intro r hr hp
      rcases Nat.lt_or_ge r (n + 1) with h1 | h1
      · exact ih r (by omega) (h n hp)
      · rw [show r = n + 1 by omega]; exact hp
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    rw [range_add_one, filter_insert]
    by_cases hd : P d
    · rw [if_pos hd]
      have hall : (range d).filter P = range d := by
        apply filter_true_of_mem
        intro r hr
        exact hdown d r (by have := mem_range.mp hr; omega) hd
      rw [hall, card_insert_of_notMem (by simp), card_range, range_add_one]
    · rw [if_neg hd]; exact ih

/-- `β^j ≡ β^{j'} (mod q')` forces `j ≡ j' (mod ord)` -/
lemma pow_modEq {m β : ℕ} (hβ : Nat.Coprime β m) {j j' : ℕ}
    (h : (m : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j') : j ≡ j' [MOD ordB m β] := by
  have h1 : ((β : ZMod m)) ^ j = (β : ZMod m) ^ j' := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ m).mpr h
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨u, hu⟩ := E7.KorobovGen.isUnit_base hβ
  have hu' : orderOf u = ordB m β := by unfold ordB; rw [← hu, orderOf_units]
  have h2 : u ^ j = u ^ j' := by apply Units.ext; push_cast; rw [hu]; exact h1
  have h3 := (pow_eq_pow_iff_modEq).mp h2
  rwa [hu'] at h3

/-- `#{j' < J : j' ≡ c (mod D)} ≤ J/D + 1` -/
lemma card_modEq_le (J D c : ℕ) (hD : 0 < D) :
    (((range J).filter (fun j' => j' ≡ c [MOD D])).card : ℝ) ≤ J / D + 1 := by
  have h1 : ((range J).filter (fun j' => j' ≡ c [MOD D])).card ≤ J / D + 1 := by
    calc ((range J).filter (fun j' => j' ≡ c [MOD D])).card
        ≤ (range (J / D + 1)).card := by
          apply card_le_card_of_injOn (fun j' => j' / D)
          · intro j' hj'
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hj'
            simp only [coe_range, Set.mem_Iio]
            have := Nat.div_le_div_right (c := D) (show j' ≤ J by omega)
            omega
          · intro x hx y hy hxy
            simp only [coe_filter, mem_range, Set.mem_setOf_eq] at hx hy
            have h1 : x % D = y % D := hx.2.trans hy.2.symm
            have hx' := Nat.div_add_mod x D
            have hy' := Nat.div_add_mod y D
            simp only at hxy
            rw [← hx', ← hy', hxy, h1]
      _ = J / D + 1 := card_range _
  calc (((range J).filter (fun j' => j' ≡ c [MOD D])).card : ℝ) ≤ ((J / D + 1 : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = ((J / D : ℕ) : ℝ) + 1 := by push_cast; ring
    _ ≤ J / D + 1 := by linarith [Nat.cast_div_le (α := ℝ) (m := J) (n := D)]

/-- **Lemma 10.15 (b).** `|Σ|² ≤ d[H + d(J²/d'' + J) + J²(d/d' + 1 + log q')√q']`. -/
theorem pairs_b (q q' : ℕ) (hq : q.Prime) (hq' : q'.Prime) (hq2 : q ≠ 2) (hq'2 : q' ≠ 2)
    (H : ℕ) (hdH : ordT q ≤ H) (t t' : ℤ) (ht' : ¬ (q' : ℤ) ∣ t') :
    ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ^ 2 ≤
      ordT q * (H + ordT q * ((((H + ordT q - 1) / ordT q : ℕ) : ℝ) ^ 2 / ordB q' (2 ^ ordT q) +
        ((H + ordT q - 1) / ordT q : ℕ)) +
        (((H + ordT q - 1) / ordT q : ℕ) : ℝ) ^ 2 *
          ((ordT q : ℝ) / ordT q' + 1 + Real.log q') * Real.sqrt q') := by
  set d := ordT q
  set d' := ordT q'
  set β := 2 ^ d
  set d'' := ordB q' β
  set J := (H + d - 1) / d
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hq'odd : Odd q' := hq'.odd_of_ne_two hq'2
  have hd : 0 < d := ordT_pos hqodd
  have hd'pos : 0 < d' := ordT_pos hq'odd
  have hq'0 : 0 < q' := hq'.pos
  have hβ : Nat.Coprime β q' := Nat.Coprime.pow_left _ ((Nat.coprime_two_left).mpr hq'odd)
  have hdpp : 0 < d'' := ordB_pos hq'0 hβ
  have hq'prime : Prime (q' : ℤ) := Nat.prime_iff_prime_int.mp hq'
  -- S_r
  set S : ℕ → ℂ := fun r => ∑ j ∈ range (Jr H d r), ee (((t' * 2 ^ r : ℤ) : ℝ) * ((β : ℤ) : ℝ) ^ j / q')
  have hdec : ∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q') =
      ∑ r ∈ range d, ee (t * 2 ^ r / q) * S r := by
    rw [sum_decomp _ H d hd hdH]
    apply Finset.sum_congr rfl; intro r _
    simp only [S]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    rw [q_part, ← ee_add]
    congr 1
    simp only [β]
    push_cast
    rw [pow_add, pow_mul]
    ring
  -- Cauchy–Schwarz
  have hCS : ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ^ 2 ≤ d * ∑ r ∈ range d, ‖S r‖ ^ 2 := by
    rw [hdec]
    have h1 : ‖∑ r ∈ range d, ee (t * 2 ^ r / q) * S r‖ ≤ ∑ r ∈ range d, ‖S r‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun r _ => ?_))
      rw [norm_mul, norm_ee, one_mul]
    have h2 := sq_sum_le_card_mul_sum_sq (s := range d) (f := fun r => ‖S r‖)
    rw [card_range] at h2
    calc ‖∑ r ∈ range d, ee (t * 2 ^ r / q) * S r‖ ^ 2 ≤ (∑ r ∈ range d, ‖S r‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ _ := h2
  -- expand Σ_r |S_r|² over pairs (j, j')
  set F : ℕ → ℕ → ℕ → ℂ := fun r j j' =>
    ee (((t' * (β ^ j - β ^ j') : ℤ) : ℝ) * 2 ^ r / q')
  have hexp : ∑ r ∈ range d, ((‖S r‖ ^ 2 : ℝ) : ℂ) =
      ∑ j ∈ range J, ∑ j' ∈ range J, ∑ r ∈ (range d).filter (fun r => max j j' < Jr H d r), F r j j' := by
    have e1 : ∀ r, ((‖S r‖ ^ 2 : ℝ) : ℂ) = ∑ j ∈ range (Jr H d r), ∑ j' ∈ range (Jr H d r), F r j j' := by
      intro r
      rw [Complex.ofReal_pow, ← Complex.mul_conj']
      simp only [S]
      rw [map_sum, Finset.sum_mul_sum]
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro j' _
      rw [← ee_neg, ← ee_add]
      simp only [F]
      congr 1
      push_cast
      ring
    simp only [e1]
    -- extend the j, j' ranges to J and swap
    have e2 : ∀ r ∈ range d, ∑ j ∈ range (Jr H d r), ∑ j' ∈ range (Jr H d r), F r j j' =
        ∑ j ∈ range J, ∑ j' ∈ range J, if max j j' < Jr H d r then F r j j' else 0 := by
      intro r _
      have hJ : Jr H d r ≤ J := Jr_le H d r
      rw [← Finset.sum_range_add_sum_Ico _ hJ]
      rw [Finset.sum_eq_zero (s := Ico (Jr H d r) J) (fun j hj => by
        apply Finset.sum_eq_zero; intro j' _
        rw [if_neg]; simp only [mem_Ico] at hj; omega), add_zero]
      apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.sum_range_add_sum_Ico _ hJ]
      rw [Finset.sum_eq_zero (s := Ico (Jr H d r) J) (fun j' hj' => by
        rw [if_neg]; simp only [mem_Ico] at hj'; omega), add_zero]
      apply Finset.sum_congr rfl; intro j' hj'
      rw [if_pos (by simp only [mem_range] at hj hj'; omega)]
    rw [Finset.sum_congr rfl e2, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro j' _
    rw [Finset.sum_filter]
  -- the initial segment for each pair
  set R : ℕ → ℕ → ℕ := fun j j' => ((range d).filter (fun r => max j j' < Jr H d r)).card
  have hseg : ∀ j j', (range d).filter (fun r => max j j' < Jr H d r) = range (R j j') := by
    intro j j'
    apply filter_range_initial
    intro r hr
    exact lt_of_lt_of_le hr (Nat.div_le_div_right (by omega))
  have hRd : ∀ j j', R j j' ≤ d := fun j j' => by
    simp only [R]; exact (card_filter_le _ _).trans (by simp)
  -- bound each pair
  set B : ℝ := ((d : ℝ) / d' + 1 + Real.log q') * Real.sqrt q'
  have hpair : ∀ j j', ‖∑ r ∈ range (R j j'), F r j j'‖ ≤
      if (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (R j j' : ℝ) else B := by
    intro j j'
    split_ifs with hdv
    · -- every term is 1
      have : ∀ r ∈ range (R j j'), F r j j' = 1 := by
        intro r _
        simp only [F]
        obtain ⟨k, hk⟩ := hdv
        have e : (((t' * (β ^ j - β ^ j') : ℤ) : ℝ) * 2 ^ r / q') = ((t' * k * 2 ^ r : ℤ) : ℝ) := by
          have hk' : (((β : ℤ) ^ j - (β : ℤ) ^ j' : ℤ) : ℝ) = ((q' * k : ℤ) : ℝ) := by rw [hk]
          push_cast at hk' ⊢
          rw [hk']
          field_simp
        rw [e, ee_int]
      rw [Finset.sum_congr rfl this]; simp
    · -- Korobov with base 2
      have hcop : IsCoprime (t' * (β ^ j - β ^ j') : ℤ) (q' : ℤ) := by
        apply IsCoprime.mul_left
        · exact ((Irreducible.coprime_iff_not_dvd hq'prime.irreducible).mpr ht').symm
        · exact ((Irreducible.coprime_iff_not_dvd hq'prime.irreducible).mpr (by simpa using hdv)).symm
      have hK := korobov q' hq'odd _ hcop (R j j')
      simp only [F]
      have e : ∀ r, ee (((t' * (β ^ j - β ^ j') : ℤ) : ℝ) * 2 ^ r / q') =
          ee (((t' * (β ^ j - β ^ j') : ℤ) : ℝ) * 2 ^ r / q') := fun r => rfl
      refine hK.trans ?_
      apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
      have h1 : ((R j j' / d' : ℕ) : ℝ) ≤ d / d' := by
        calc ((R j j' / d' : ℕ) : ℝ) ≤ (R j j' : ℝ) / d' := Nat.cast_div_le
          _ ≤ d / d' := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            exact_mod_cast hRd j j'
      have h2 : Real.log d' ≤ Real.log q' :=
        Real.log_le_log (by exact_mod_cast hd'pos) (by exact_mod_cast E7.KorobovLevel.ordT_le q' hq'0)
      linarith
  -- assemble
  have hsum : ∑ r ∈ range d, ‖S r‖ ^ 2 ≤
      H + d * ((J : ℝ) ^ 2 / d'' + J) + (J : ℝ) ^ 2 * B := by
    have hre : ∑ r ∈ range d, ‖S r‖ ^ 2 =
        (∑ j ∈ range J, ∑ j' ∈ range J, ∑ r ∈ range (R j j'), F r j j').re := by
      have := congrArg Complex.re hexp
      simp only [hseg] at this
      rw [← this]
      simp only [Complex.re_sum]
      apply Finset.sum_congr rfl; intro r _
      rw [Complex.ofReal_re]
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j ∈ range J, ‖∑ j' ∈ range J, ∑ r ∈ range (R j j'), F r j j'‖
        ≤ ∑ j ∈ range J, ∑ j' ∈ range J, ‖∑ r ∈ range (R j j'), F r j j'‖ :=
          Finset.sum_le_sum (fun j _ => norm_sum_le _ _)
      _ ≤ ∑ j ∈ range J, ∑ j' ∈ range J,
            ((if j = j' then (R j j' : ℝ) else 0) +
             (if j ≠ j' ∧ (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (d : ℝ) else 0) + B) := by
          apply Finset.sum_le_sum; intro j _
          apply Finset.sum_le_sum; intro j' _
          refine (hpair j j').trans ?_
          have hB : 0 ≤ B := by
            have : 0 ≤ Real.log q' := Real.log_nonneg (by exact_mod_cast hq'0)
            positivity
          have hR := hRd j j'
          have hRr : (R j j' : ℝ) ≤ d := by exact_mod_cast hR
          by_cases hdv : (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j'
          · rw [if_pos hdv]
            by_cases hjj : j = j'
            · rw [if_pos hjj, if_neg (fun h => h.1 hjj)]; linarith
            · rw [if_neg hjj, if_pos ⟨hjj, hdv⟩]; linarith
          · rw [if_neg hdv]
            have hjj : j ≠ j' := by
              intro h; apply hdv; rw [h, sub_self]; exact dvd_zero _
            rw [if_neg hjj, if_neg (fun h => hdv h.2)]; linarith
      _ = ∑ j ∈ range J, (R j j : ℝ) +
            d * (∑ j ∈ range J, ∑ j' ∈ range J,
              (if j ≠ j' ∧ (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (1 : ℝ) else 0)) + (J : ℝ) ^ 2 * B := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, mem_range, Finset.sum_const, card_range,
            nsmul_eq_mul, Finset.mul_sum]
          congr 1
          · congr 1
            · apply Finset.sum_congr rfl; intro j hj; simp [mem_range.mp hj]
            · apply Finset.sum_congr rfl; intro j _; apply Finset.sum_congr rfl; intro j' _
              split_ifs <;> simp
          · push_cast; ring
      _ ≤ H + d * ((J : ℝ) ^ 2 / d'' + J) + (J : ℝ) ^ 2 * B := by
          gcongr
          · -- diagonal: Σ_j R(j,j) = Σ_r J_r = H
            have hdiag : ∑ j ∈ range J, (R j j : ℝ) = H := by
              have h1 : ∑ j ∈ range J, R j j = ∑ r ∈ range d, Jr H d r := by
                simp only [R, max_self, card_eq_sum_ones, Finset.sum_filter]
                rw [Finset.sum_comm]
                apply Finset.sum_congr rfl; intro r _
                rw [← Finset.sum_filter, ← card_eq_sum_ones]
                have : (range J).filter (fun j => j < Jr H d r) = range (Jr H d r) := by
                  ext j; simp only [mem_filter, mem_range]
                  constructor
                  · rintro ⟨_, h⟩; exact h
                  · intro h; exact ⟨lt_of_lt_of_le h (Jr_le H d r), h⟩
                rw [this, card_range]
              have h2 : ∑ r ∈ range d, Jr H d r = H := by
                have := sum_decomp (fun _ => (1 : ℂ)) H d hd hdH
                simp only [Finset.sum_const, card_range, nsmul_eq_mul, mul_one] at this
                exact_mod_cast this.symm
              rw [← h2]; exact_mod_cast h1
            rw [hdiag]
          · -- off-diagonal coincidences: ≤ J(J/d'' + 1)
            have hcount : ∀ j ∈ range J, ∑ j' ∈ range J,
                (if j ≠ j' ∧ (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (1 : ℝ) else 0) ≤ J / d'' + 1 := by
              intro j _
              calc ∑ j' ∈ range J, (if j ≠ j' ∧ (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (1 : ℝ) else 0)
                  ≤ ∑ j' ∈ range J, (if j' ≡ j [MOD d''] then (1 : ℝ) else 0) := by
                    apply Finset.sum_le_sum; intro j' _
                    split_ifs with h1 h2
                    · exact le_refl _
                    · exact absurd (pow_modEq hβ h1.2).symm h2
                    · norm_num
                    · exact le_refl _
                _ = (((range J).filter (fun j' => j' ≡ j [MOD d''])).card : ℝ) := by
                    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
                _ ≤ J / d'' + 1 := card_modEq_le J d'' j hdpp
            calc ∑ j ∈ range J, ∑ j' ∈ range J,
                  (if j ≠ j' ∧ (q' : ℤ) ∣ (β : ℤ) ^ j - (β : ℤ) ^ j' then (1 : ℝ) else 0)
                ≤ ∑ j ∈ range J, ((J : ℝ) / d'' + 1) := Finset.sum_le_sum hcount
              _ = (J : ℝ) ^ 2 / d'' + J := by simp; ring
  calc _ ≤ d * ∑ r ∈ range d, ‖S r‖ ^ 2 := hCS
    _ ≤ d * (H + d * ((J : ℝ) ^ 2 / d'' + J) + (J : ℝ) ^ 2 * B) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by simp only [B]; ring

/-- the arithmetic behind consequence (b): with `P = dJ ≤ H(1 + 1/u)`, `u ≥ 10`, the bound of (b)
is at most `9H²/u` -/
lemma cons_b_arith (Hr u d P dpp dp sq lq : ℝ) (hu : 10 ≤ u) (hH : 0 < Hr) (hd0 : 0 < d)
    (hd : d ≤ Hr / u) (hP0 : 0 ≤ P) (hP : P ≤ Hr * (1 + 1 / u)) (hdpp : u ≤ dpp)
    (hsq0 : 0 ≤ sq) (hdp0 : 0 < dp) (hdp : sq * u ≤ dp) (hlq0 : 0 ≤ 1 + lq) (hlq : (1 + lq) * sq ≤ 2.1 * d / u) :
    d * Hr + P ^ 2 / dpp + d * P + P ^ 2 * sq / dp + P ^ 2 * (1 + lq) * sq / d ≤ 9 * (Hr ^ 2 / u) := by
  have hu0 : 0 < u := by linarith
  have hv : 1 / u ≤ 1 / 10 := one_div_le_one_div_of_le (by norm_num) hu
  have hv0 : 0 ≤ 1 / u := by positivity
  have hP2 : P ^ 2 ≤ Hr ^ 2 * (1 + 1 / u) ^ 2 := by
    calc P ^ 2 ≤ (Hr * (1 + 1 / u)) ^ 2 := pow_le_pow_left₀ hP0 hP 2
      _ = Hr ^ 2 * (1 + 1 / u) ^ 2 := by ring
  have hdpp0 : 0 < dpp := by linarith
  have hw : (1 + 1 / u) ^ 2 ≤ 1.21 := by nlinarith
  -- T1
  have t1 : d * Hr ≤ Hr ^ 2 / u := by
    calc d * Hr ≤ Hr / u * Hr := mul_le_mul_of_nonneg_right hd hH.le
      _ = Hr ^ 2 / u := by ring
  -- T2
  have t2 : P ^ 2 / dpp ≤ 1.21 * (Hr ^ 2 / u) := by
    calc P ^ 2 / dpp ≤ P ^ 2 / u := div_le_div_of_nonneg_left (by positivity) hu0 hdpp
      _ ≤ Hr ^ 2 * (1 + 1 / u) ^ 2 / u := div_le_div_of_nonneg_right hP2 hu0.le
      _ ≤ Hr ^ 2 * 1.21 / u := by gcongr
      _ = 1.21 * (Hr ^ 2 / u) := by ring
  -- T3
  have t3 : d * P ≤ 1.1 * (Hr ^ 2 / u) := by
    calc d * P ≤ Hr / u * (Hr * (1 + 1 / u)) := mul_le_mul hd hP hP0 (by positivity)
      _ ≤ Hr / u * (Hr * 1.1) := by gcongr; linarith
      _ = 1.1 * (Hr ^ 2 / u) := by ring
  -- T4a: sq/dp ≤ 1/u
  have t4a : P ^ 2 * sq / dp ≤ 1.21 * (Hr ^ 2 / u) := by
    have h1 : sq / dp ≤ 1 / u := by
      rw [div_le_div_iff₀ hdp0 hu0]; linarith
    calc P ^ 2 * sq / dp = P ^ 2 * (sq / dp) := by ring
      _ ≤ P ^ 2 * (1 / u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Hr ^ 2 * (1 + 1 / u) ^ 2 * (1 / u) := mul_le_mul_of_nonneg_right hP2 hv0
      _ ≤ Hr ^ 2 * 1.21 * (1 / u) := by gcongr
      _ = 1.21 * (Hr ^ 2 / u) := by ring
  -- T4b: (1+lq) sq / d ≤ 2.1/u
  have t4b : P ^ 2 * (1 + lq) * sq / d ≤ 2.1 * 1.21 * (Hr ^ 2 / u) := by
    have h1 : (1 + lq) * sq / d ≤ 2.1 / u := by
      rw [div_le_div_iff₀ hd0 hu0]
      have := (le_div_iff₀ hu0).mp hlq
      linarith
    calc P ^ 2 * (1 + lq) * sq / d = P ^ 2 * ((1 + lq) * sq / d) := by ring
      _ ≤ P ^ 2 * (2.1 / u) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ Hr ^ 2 * (1 + 1 / u) ^ 2 * (2.1 / u) := mul_le_mul_of_nonneg_right hP2 (by positivity)
      _ ≤ Hr ^ 2 * 1.21 * (2.1 / u) := by gcongr
      _ = 2.1 * 1.21 * (Hr ^ 2 / u) := by ring
  have hpos : 0 ≤ Hr ^ 2 / u := by positivity
  linarith

/-- **Lemma 10.15, consequence (b)**, coordinator-corrected form: for every `A > 0` and `η > 0`
there is `H₀` such that for `H ≥ H₀`, if `q' ≤ AH`, `d' ≥ √q'·H^{2η}`, `d'' ≥ H^{2η}` and
`√(AH)·H^{2η}·log H ≤ d ≤ H^{1−2η}`, then `|Σ| ≤ 3H^{1−η}`. -/
theorem pairs_cons_b (A η : ℝ) (hA : 0 < A) (hη : 0 < η) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ (q q' : ℕ), q.Prime → q'.Prime → q ≠ 2 → q' ≠ 2 → q ≠ q' →
      ∀ t t' : ℤ, ¬ (q' : ℤ) ∣ t' →
      (q' : ℝ) ≤ A * H → Real.sqrt q' * (H : ℝ) ^ (2 * η) ≤ ordT q' →
      (H : ℝ) ^ (2 * η) ≤ ordB q' (2 ^ ordT q) →
      Real.sqrt (A * H) * (H : ℝ) ^ (2 * η) * Real.log H ≤ ordT q →
      (ordT q : ℝ) ≤ (H : ℝ) ^ (1 - 2 * η) →
      ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ≤ 3 * (H : ℝ) ^ (1 - η) := by
  obtain ⟨H₁, hH₁⟩ := eventually_atTop.mp ((tendsto_rpow_atTop (by positivity : (0:ℝ) < 2 * η)).comp
    tendsto_natCast_atTop_atTop |>.eventually_ge_atTop 10)
  obtain ⟨H₂, hH₂⟩ := eventually_atTop.mp ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    |>.eventually_ge_atTop 10)
  refine ⟨max (max H₁ H₂) 2, fun H hH q q' hq hq' hq2 hq'2 hqq' t t' ht' hq'A hd' hdpp hdlo hdup => ?_⟩
  have hH2 : 2 ≤ H := le_of_max_le_right hH
  have hHr : (2:ℝ) ≤ H := by exact_mod_cast hH2
  have hH0 : (0:ℝ) < H := by linarith
  set u := (H : ℝ) ^ (2 * η) with hu_def
  have hu : 10 ≤ u := hH₁ H (le_trans (le_max_left _ _) (le_of_max_le_left hH))
  have hlog : 10 ≤ Real.log H := hH₂ H (le_trans (le_max_right _ _) (le_of_max_le_left hH))
  have hu0 : 0 < u := by linarith
  set d := ordT q
  set d' := ordT q'
  set d'' := ordB q' (2 ^ d)
  set J := (H + d - 1) / d
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  have hd0 : 0 < d := ordT_pos hqodd
  have hd0r : (0:ℝ) < d := by exact_mod_cast hd0
  have hq'0 : (0:ℝ) < q' := by exact_mod_cast hq'.pos
  have e1 : (H : ℝ) ^ (1 - 2 * η) = H / u := by rw [Real.rpow_sub hH0, Real.rpow_one]
  rw [e1] at hdup
  -- d ≤ H
  have hdH : d ≤ H := by
    have : (d : ℝ) ≤ H := hdup.trans (div_le_self hH0.le (by linarith))
    exact_mod_cast this
  have hb := pairs_b q q' hq hq' hq2 hq'2 H hdH t t' ht'
  -- AH ≤ H²
  have hAH : A * H ≤ (H : ℝ) ^ 2 := by
    have hlogpos : (1:ℝ) ≤ u * Real.log H := by nlinarith
    have h1 : Real.sqrt (A * H) ≤ H := by
      have h2 : Real.sqrt (A * H) * (u * Real.log H) ≤ H / u := by
        calc Real.sqrt (A * H) * (u * Real.log H) = Real.sqrt (A * H) * u * Real.log H := by ring
          _ ≤ d := hdlo
          _ ≤ H / u := hdup
      have h3 : H / u ≤ H := div_le_self hH0.le (by linarith)
      nlinarith [Real.sqrt_nonneg (A * H)]
    have := Real.sq_sqrt (show 0 ≤ A * H by positivity)
    nlinarith [Real.sqrt_nonneg (A * H)]
  -- the ingredients for `cons_b_arith`
  set P : ℝ := (d : ℝ) * J
  have hP : P ≤ H * (1 + 1 / u) := by
    have h1 : d * J ≤ H + d - 1 := Nat.mul_div_le _ _
    have h2 : (d * J : ℕ) ≤ H + d := by omega
    have h3 : P ≤ H + d := by simp only [P]; exact_mod_cast h2
    have h4 : (H : ℝ) + d ≤ H * (1 + 1 / u) := by
      have : (d : ℝ) ≤ H * (1 / u) := by rw [mul_one_div]; exact hdup
      linarith
    linarith
  have hsq0 : 0 ≤ Real.sqrt q' := Real.sqrt_nonneg _
  have hlq0 : 0 ≤ 1 + Real.log q' := by
    have := Real.log_nonneg (show (1:ℝ) ≤ q' by exact_mod_cast hq'.one_lt.le); linarith
  have hlq : (1 + Real.log q') * Real.sqrt q' ≤ 2.1 * d / u := by
    -- (1 + log q') ≤ 1 + 2 log H ≤ 2.1 log H, √q' ≤ √(AH), and √(AH)·u·log H ≤ d
    have h1 : Real.log q' ≤ 2 * Real.log H := by
      have : Real.log q' ≤ Real.log ((H : ℝ) ^ 2) := Real.log_le_log hq'0 (hq'A.trans hAH)
      rwa [Real.log_pow] at this
    have h2 : Real.sqrt q' ≤ Real.sqrt (A * H) := Real.sqrt_le_sqrt hq'A
    have h3 : 1 + Real.log q' ≤ 2.1 * Real.log H := by linarith
    have hl0 : 0 < Real.log H := by linarith
    rw [le_div_iff₀ hu0]
    calc (1 + Real.log q') * Real.sqrt q' * u ≤ (2.1 * Real.log H) * Real.sqrt (A * H) * u := by
          gcongr
      _ = 2.1 * (Real.sqrt (A * H) * u * Real.log H) := by ring
      _ ≤ 2.1 * d := by linarith
  have hd'0 : (0:ℝ) < d' := by
    have : (0:ℝ) < Real.sqrt q' * u := by
      have : 0 < Real.sqrt q' := Real.sqrt_pos.mpr hq'0
      positivity
    linarith
  have harith := cons_b_arith H u d P d'' d' (Real.sqrt q') (Real.log q') hu hH0 hd0r hdup
    (by positivity) hP hdpp hsq0 hd'0 hd' hlq0 hlq
  -- rewrite the bound of (b) into these five terms
  have hb' : ‖∑ a ∈ range H, ee (t * 2 ^ a / q + t' * 2 ^ a / q')‖ ^ 2 ≤ 9 * ((H : ℝ) ^ 2 / u) := by
    rw [show ordT q = d from rfl, show ordT q' = d' from rfl, show (H + d - 1) / d = J from rfl,
      show ordB q' (2 ^ d) = d'' from rfl] at hb
    refine hb.trans (le_trans (le_of_eq ?_) harith)
    simp only [P]
    have hdpp0 : (0:ℝ) < d'' := by linarith
    field_simp
    ring
  -- conclude: |Σ| ≤ 3 H^{1−η}
  have e2 : ((H : ℝ) ^ (1 - η)) ^ 2 = (H : ℝ) ^ 2 / u := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH0.le, hu_def, ← Real.rpow_natCast (H : ℝ) 2,
      ← Real.rpow_sub hH0]
    congr 1; push_cast; ring
  have h3 : (3 * (H : ℝ) ^ (1 - η)) ^ 2 = 9 * ((H : ℝ) ^ 2 / u) := by rw [mul_pow, e2]; norm_num
  rw [← h3] at hb'
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hb'

end E7.PairsB
