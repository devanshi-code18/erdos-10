import E7.NearbyW

/-!
# E7 / Theorem 9.11: `Σ_m w(m)/ord_m(2)` is bounded (modulo `MertensIII`)

For a set `T` of odd primes: `w(T) = Π_{ℓ∈T} 1/(ℓ−2)`, `o(T) = ord_{ΠT}(2)`.
* `S_le`: `Σ_{T ⊆ P_y, o(T) ≤ Y} w(T) ≤ W(P_Y)`, `P_Y = Π_{j ≤ Y} (2^j − 1)`;
* `W_PY_le`: `W(P_Y) ≤ C log Y` (`Y ≥ 2`; Mertens below `Y²`, the large-prime factor above);
* `dyadic`: `1/o ≤ 2 Σ_{j ≤ J} 2^{−j} [o ≤ 2^j]`;
* `sum_w_div_o`: `Σ_{T ⊆ P_y} w(T)/o(T) ≤ C` uniformly in `y`.
-/

open Finset

namespace E7.Nearby

/-- `w(T)` -/
noncomputable def wT (T : Finset ℕ) : ℝ := ∏ ℓ ∈ T, 1 / ((ℓ : ℝ) - 2)

/-- `o(T) = ord_{ΠT}(2)` -/
noncomputable def oT (T : Finset ℕ) : ℕ := orderOf (2 : ZMod (∏ ℓ ∈ T, ℓ))

/-- the odd primes up to `y` -/
def Py (y : ℕ) : Finset ℕ := (Nat.primesLE y).filter (· ≠ 2)

/-- `P_Y = Π_{1 ≤ j ≤ Y} (2^j − 1)` -/
def PY (Y : ℕ) : ℕ := ∏ j ∈ Icc 1 Y, (2 ^ j - 1)

lemma Py_three {y ℓ : ℕ} (h : ℓ ∈ Py y) : 3 ≤ ℓ ∧ ℓ.Prime := by
  simp only [Py, mem_filter, Nat.mem_primesLE] at h
  have := h.1.2.two_le; exact ⟨by omega, h.1.2⟩

lemma wT_nonneg (T : Finset ℕ) (hT : ∀ ℓ ∈ T, 3 ≤ ℓ) : 0 ≤ wT T := by
  unfold wT; apply prod_nonneg; intro ℓ hℓ
  have : (3 : ℝ) ≤ ℓ := by exact_mod_cast hT ℓ hℓ
  apply div_nonneg one_pos.le; linarith

lemma prod_odd (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2) : Odd (∏ ℓ ∈ T, ℓ) := by
  exact Finset.prod_induction (p := Odd) _ (fun a b ha hb => ha.mul hb) odd_one
    (fun ℓ hℓ => (hT ℓ hℓ).1.odd_of_ne_two (hT ℓ hℓ).2)

lemma oT_pos (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2) : 0 < oT T := by
  have hodd := prod_odd T hT
  have hcop : Nat.Coprime 2 (∏ ℓ ∈ T, ℓ) := Nat.coprime_two_left.mpr hodd
  haveI : NeZero (∏ ℓ ∈ T, ℓ) := ⟨by have := hodd.pos; omega⟩
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod (∏ ℓ ∈ T, ℓ)) = 2 := by simp [u]
  unfold oT; rw [← hu, orderOf_units]
  exact orderOf_pos u

lemma prod_dvd_two_pow (T : Finset ℕ) : (∏ ℓ ∈ T, ℓ) ∣ 2 ^ oT T - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (Nat.one_le_two_pow), Nat.cast_pow]
  unfold oT; push_cast; rw [pow_orderOf_eq_one, sub_self]

lemma PY_pos (Y : ℕ) : 1 ≤ PY Y := by
  unfold PY; apply Nat.one_le_iff_ne_zero.mpr
  rw [prod_ne_zero_iff]; intro j hj
  rw [mem_Icc] at hj
  have : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
  omega

lemma PY_le (Y : ℕ) : PY Y ≤ 2 ^ (Y * Y) := by
  unfold PY
  calc ∏ j ∈ Icc 1 Y, (2 ^ j - 1) ≤ ∏ _j ∈ Icc 1 Y, 2 ^ Y := by
        apply prod_le_prod' ; intro j hj
        rw [mem_Icc] at hj
        exact (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by norm_num) hj.2)
    _ = 2 ^ (Y * Y) := by rw [prod_const, Nat.card_Icc, ← pow_mul]; congr 1

/-- `Σ_{T ⊆ P_y, o(T) ≤ Y} w(T) ≤ W(P_Y)` -/
theorem S_le (y Y : ℕ) :
    ∑ T ∈ (Py y).powerset.filter (fun T => oT T ≤ Y), wT T ≤ Wf (PY Y) := by
  classical
  set F := (PY Y).primeFactors.filter (· ≠ 2)
  have hsub : (Py y).powerset.filter (fun T => oT T ≤ Y) ⊆ F.powerset := by
    intro T hT
    rw [mem_filter, mem_powerset] at hT
    rw [mem_powerset]
    intro ℓ hℓ
    have hℓ' := Py_three (hT.1 hℓ)
    have hTp : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2 := fun ℓ hl => by
      have := Py_three (hT.1 hl); exact ⟨this.2, by omega⟩
    have h1 : ℓ ∣ ∏ ℓ ∈ T, ℓ := dvd_prod_of_mem _ hℓ
    have h2 := prod_dvd_two_pow T
    have ho := oT_pos T hTp
    have h3 : 2 ^ oT T - 1 ∣ PY Y := dvd_prod_of_mem (fun j => 2 ^ j - 1) (by rw [mem_Icc]; omega)
    simp only [F, mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hℓ'.2, h1.trans (h2.trans h3), by have := PY_pos Y; omega⟩, by omega⟩
  have hF3 : ∀ T ∈ F.powerset, 0 ≤ wT T := by
    intro T hT
    apply wT_nonneg
    intro ℓ hℓ
    have := mem_powerset.mp hT hℓ
    simp only [F, mem_filter, Nat.mem_primeFactors] at this
    have := this.1.1.two_le; omega
  calc ∑ T ∈ (Py y).powerset.filter (fun T => oT T ≤ Y), wT T ≤ ∑ T ∈ F.powerset, wT T :=
        sum_le_sum_of_subset_of_nonneg hsub (fun T hT _ => hF3 T hT)
    _ = Wf (PY Y) := by unfold Wf wT; rw [prod_one_add]

/-- `W(P_Y) ≤ C log Y` -/
theorem W_PY_le (hM : E7.Scale.MertensIII) : ∃ C : ℝ, 0 < C ∧ ∀ Y : ℕ, 2 ≤ Y → Wf (PY Y) ≤ C * Real.log Y := by
  obtain ⟨C, hC0, hC⟩ := mertens_W hM
  refine ⟨2 * Real.exp 1 * C, by positivity, fun Y hY => ?_⟩
  set z := Y * Y
  have hz : 4 ≤ z := by simp only [z]; nlinarith
  set F := (PY Y).primeFactors.filter (· ≠ 2)
  have hsplit : Wf (PY Y) = (∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ z), (1 + 1 / ((ℓ : ℝ) - 2))) *
      ∏ ℓ ∈ F.filter (fun ℓ => ¬ ℓ ≤ z), (1 + 1 / ((ℓ : ℝ) - 2)) := by
    unfold Wf; rw [prod_filter_mul_prod_filter_not]
  have hfac : ∀ ℓ ∈ F, 1 ≤ 1 + 1 / ((ℓ : ℝ) - 2) := by
    intro ℓ hℓ
    simp only [F, mem_filter, Nat.mem_primeFactors] at hℓ
    exact one_le_factor ℓ hℓ.1.1 hℓ.2
  have hsmall : ∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ z), (1 + 1 / ((ℓ : ℝ) - 2)) ≤ C * Real.log z := by
    refine le_trans ?_ (hC z (by omega))
    apply prod_le_prod_of_subset_of_one_le₀
    · intro ℓ hℓ
      simp only [F, mem_filter, Nat.mem_primeFactors] at hℓ
      simp only [mem_filter, Nat.mem_primesLE]
      exact ⟨⟨hℓ.2, hℓ.1.1.1⟩, hℓ.1.2⟩
    · intro ℓ hℓ; linarith [hfac ℓ (mem_filter.mp hℓ).1]
    · intro ℓ hℓ _
      simp only [mem_filter, Nat.mem_primesLE] at hℓ
      exact one_le_factor ℓ hℓ.1.2 hℓ.2
  have hlarge := large_primes (PY Y) (PY Y) z (PY_pos Y) le_rfl (by omega)
  have hYr : (2 : ℝ) ≤ Y := by exact_mod_cast hY
  have hlogY : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) hYr
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hzr : (z : ℝ) = (Y : ℝ) * Y := by simp only [z]; push_cast; ring
  have hlogz : Real.log z = 2 * Real.log Y := by
    rw [hzr, Real.log_mul (by positivity) (by positivity)]; ring
  have hlogP : Real.log (PY Y) ≤ (Y : ℝ) * Y * Real.log 2 := by
    have h1 : ((PY Y : ℕ) : ℝ) ≤ ((2 ^ (Y * Y) : ℕ) : ℝ) := by exact_mod_cast PY_le Y
    have h2 := Real.log_le_log (by exact_mod_cast PY_pos Y) h1
    rw [Nat.cast_pow, Real.log_pow] at h2; push_cast at h2; linarith
  have hexp : Real.log (PY Y) / (((z : ℝ) - 2) * Real.log z) ≤ 1 := by
    have hYY : (4 : ℝ) ≤ (Y : ℝ) * Y := by nlinarith
    have hpos : 0 < ((Y : ℝ) * Y - 2) * (2 * Real.log Y) := mul_pos (by linarith) (by linarith)
    rw [div_le_one (by rw [hlogz, hzr]; exact hpos)]
    rw [hlogz, hzr]
    have h1 : ((Y : ℝ) * Y - 2) * (2 * Real.log 2) ≤ ((Y : ℝ) * Y - 2) * (2 * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h2 : 0 ≤ ((Y : ℝ) * Y - 4) * Real.log 2 := mul_nonneg (by linarith) hl2.le
    nlinarith
  have hlarge' : ∏ ℓ ∈ F.filter (fun ℓ => ¬ ℓ ≤ z), (1 + 1 / ((ℓ : ℝ) - 2)) ≤ Real.exp 1 := by
    have e : F.filter (fun ℓ => ¬ ℓ ≤ z) = ((PY Y).primeFactors.filter (· ≠ 2)).filter (fun ℓ => z < ℓ) := by
      ext ℓ; simp only [F, mem_filter, not_le]
    rw [e]; exact hlarge.trans (Real.exp_le_exp.mpr hexp)
  have hp0 : 0 ≤ ∏ ℓ ∈ F.filter (fun ℓ => ℓ ≤ z), (1 + 1 / ((ℓ : ℝ) - 2)) :=
    prod_nonneg (fun ℓ hℓ => by linarith [hfac ℓ (mem_filter.mp hℓ).1])
  rw [hsplit]
  calc _ ≤ (C * Real.log z) * Real.exp 1 := mul_le_mul hsmall hlarge' (prod_nonneg (fun ℓ hℓ => by
          linarith [hfac ℓ (mem_filter.mp hℓ).1])) (by rw [hlogz]; positivity)
    _ = 2 * Real.exp 1 * C * Real.log Y := by rw [hlogz]; ring

/-- `1/o ≤ 2 Σ_{j ≤ J} 2^{−j} [o ≤ 2^j]` -/
theorem dyadic (o J : ℕ) (ho : 1 ≤ o) (hJ : o ≤ 2 ^ J) :
    (1 : ℝ) / o ≤ 2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (if o ≤ 2 ^ j then 1 else 0) := by
  set j₀ := Nat.clog 2 o
  have hj₀ : o ≤ 2 ^ j₀ := Nat.le_pow_clog (by norm_num) o
  have hj₀J : j₀ ≤ J := Nat.clog_le_of_le_pow hJ
  have hpow : 2 ^ j₀ ≤ 2 * o := by
    rcases Nat.eq_or_lt_of_le ho with h | h
    · subst h; simp [j₀]
    · have hlt : 2 ^ j₀.pred < o := Nat.pow_pred_clog_lt_self 2 h
      have hj1 : 0 < j₀ := Nat.clog_pos (by norm_num) h
      have e : j₀ = j₀.pred + 1 := (Nat.succ_pred_eq_of_pos hj1).symm
      have : 2 ^ j₀ = 2 * 2 ^ j₀.pred := by
        conv_lhs => rw [e]
        rw [pow_succ]; ring
      omega
  have hterm : (1 / 2 : ℝ) ^ j₀ * (if o ≤ 2 ^ j₀ then 1 else 0) ≤
      ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (if o ≤ 2 ^ j then 1 else 0) :=
    single_le_sum (f := fun j => (1 / 2 : ℝ) ^ j * (if o ≤ 2 ^ j then 1 else 0))
      (fun j _ => mul_nonneg (by positivity) (by split_ifs <;> norm_num)) (mem_range.mpr (by omega))
  rw [if_pos hj₀, mul_one] at hterm
  have hor : (0 : ℝ) < o := by exact_mod_cast ho
  have h2 : (1 : ℝ) / o ≤ 2 * (1 / 2 : ℝ) ^ j₀ := by
    have : ((2 ^ j₀ : ℕ) : ℝ) ≤ 2 * o := by exact_mod_cast hpow
    push_cast at this
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ hor (by positivity)]
    linarith
  linarith

lemma oT_le_prod (T : Finset ℕ) (hT : ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2) : oT T ≤ ∏ ℓ ∈ T, ℓ := by
  have hodd := prod_odd T hT
  have hcop : Nat.Coprime 2 (∏ ℓ ∈ T, ℓ) := Nat.coprime_two_left.mpr hodd
  haveI : NeZero (∏ ℓ ∈ T, ℓ) := ⟨by have := hodd.pos; omega⟩
  set u := ZMod.unitOfCoprime 2 hcop
  have hu : (u : ZMod (∏ ℓ ∈ T, ℓ)) = 2 := by simp [u]
  unfold oT; rw [← hu, orderOf_units]
  calc orderOf u ≤ Fintype.card (ZMod (∏ ℓ ∈ T, ℓ))ˣ := orderOf_le_card_univ
    _ = Nat.totient (∏ ℓ ∈ T, ℓ) := ZMod.card_units_eq_totient _
    _ ≤ ∏ ℓ ∈ T, ℓ := Nat.totient_le _

/-- **`Σ_m w(m)/ord_m(2)` is bounded** (`MertensIII`) -/
theorem sum_w_div_o (hM : E7.Scale.MertensIII) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℕ, ∑ T ∈ (Py y).powerset, wT T / oT T ≤ C := by
  classical
  obtain ⟨C, hC0, hC⟩ := W_PY_le hM
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgeo : Summable (fun n : ℕ => (n : ℝ) * (1 / 2 : ℝ) ^ n) := by
    have := (hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).summable
    exact this
  have hgeo_val : ∑' n : ℕ, (n : ℝ) * (1 / 2 : ℝ) ^ n = 2 := by
    rw [(hasSum_coe_mul_geometric_of_norm_lt_one (r := (1 / 2 : ℝ)) (by norm_num)).tsum_eq]; norm_num
  refine ⟨2 * (2 + 2 * C * Real.log 2), by positivity, fun y => ?_⟩
  set J := ∏ ℓ ∈ Py y, ℓ
  have hTp : ∀ T ∈ (Py y).powerset, ∀ ℓ ∈ T, ℓ.Prime ∧ ℓ ≠ 2 := by
    intro T hT ℓ hℓ
    have := Py_three (mem_powerset.mp hT hℓ); exact ⟨this.2, by omega⟩
  have hoJ : ∀ T ∈ (Py y).powerset, oT T ≤ 2 ^ J := by
    intro T hT
    have h1 := oT_le_prod T (hTp T hT)
    have h2 : ∏ ℓ ∈ T, ℓ ≤ J := by
      apply prod_le_prod_of_subset_of_one_le' (mem_powerset.mp hT)
      intro ℓ hℓ _; have := Py_three hℓ; omega
    exact (h1.trans h2).trans (Nat.lt_two_pow_self).le
  have hw0 : ∀ T ∈ (Py y).powerset, 0 ≤ wT T := fun T hT =>
    wT_nonneg T (fun ℓ hℓ => (Py_three (mem_powerset.mp hT hℓ)).1)
  -- step 1: dyadic
  have h1 : ∑ T ∈ (Py y).powerset, wT T / oT T ≤
      ∑ T ∈ (Py y).powerset, wT T * (2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (if oT T ≤ 2 ^ j then 1 else 0)) := by
    apply sum_le_sum; intro T hT
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (dyadic (oT T) J (oT_pos T (hTp T hT)) (hoJ T hT)) (hw0 T hT)
  -- step 2: swap
  have h2 : ∑ T ∈ (Py y).powerset, wT T * (2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (if oT T ≤ 2 ^ j then 1 else 0)) =
      2 * ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j *
        ∑ T ∈ (Py y).powerset.filter (fun T => oT T ≤ 2 ^ j), wT T := by
    simp_rw [mul_sum, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl; intro j _
    apply sum_congr rfl; intro T _
    split_ifs <;> ring
  -- step 3: `S(2^j) ≤ W(P_{2^j})`
  have h3 : ∀ j : ℕ, ∑ T ∈ (Py y).powerset.filter (fun T => oT T ≤ 2 ^ j), wT T ≤ 1 + C * (j * Real.log 2) := by
    intro j
    refine (S_le y (2 ^ j)).trans ?_
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      have : PY (2 ^ 0) = 1 := by simp [PY]
      rw [this]; simp [Wf]
    · have hY : 2 ≤ 2 ^ j := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
      have := hC (2 ^ j) hY
      rw [Nat.cast_pow, Real.log_pow] at this
      push_cast at this
      linarith
  rw [h2] at h1
  refine h1.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * ∑ T ∈ (Py y).powerset.filter (fun T => oT T ≤ 2 ^ j), wT T
      ≤ ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j * (1 + C * (j * Real.log 2)) :=
        sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (h3 j) (by positivity))
    _ = ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j + C * Real.log 2 * ∑ j ∈ range (J + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j := by
        rw [mul_sum, ← sum_add_distrib]; apply sum_congr rfl; intro j _; ring
    _ ≤ 2 + C * Real.log 2 * 2 := by
        apply add_le_add
        · calc ∑ j ∈ range (J + 1), (1 / 2 : ℝ) ^ j ≤ ∑' j : ℕ, (1 / 2 : ℝ) ^ j :=
                (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ (fun j _ => by positivity)
            _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        · apply mul_le_mul_of_nonneg_left _ (by positivity)
          calc ∑ j ∈ range (J + 1), (j : ℝ) * (1 / 2 : ℝ) ^ j ≤ ∑' j : ℕ, (j : ℝ) * (1 / 2 : ℝ) ^ j :=
                hgeo.sum_le_tsum _ (fun j _ => by positivity)
            _ = 2 := hgeo_val
    _ = 2 + 2 * C * Real.log 2 := by ring

end E7.Nearby
