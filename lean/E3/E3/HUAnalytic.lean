import E3.HUDet

/-!
# Theorem 10.20 (3b), upper half: elementary analytic estimates

* `sum_inv_mul_pred_le`: `∑_{d∈D} 1/(d(d-1)) ≤ 1/(N-1)` for naturals `d ≥ N ≥ 2`.
* `card_ord_eq_le`: at most `d` primes have `ord_p 2 = d`.
* `sum_comp_ord_le`: `∑_{p∈S} f(ord_p 2) ≤ ∑_{d ∈ ord(S)} d f(d)` for `f ≥ 0`.
* `prod_one_sub_ge`: `∏(1 - x_i) ≥ 1 - ∑ x_i` for `x_i ∈ [0,1]`.
* `one_sub_ge_exp`: `1 - x ≥ e^{-2x}` for `0 ≤ x ≤ 1/2`.
* `factor_le`: `1 - (1/q - C/q²) ≤ (1 - 1/q) e^{2C/q²}` for `q ≥ 2`, `C ≥ 0`.
* `mertens_upper`: `∑_{p ∈ S} 1/p ≤ log log x + B'` for primes `p ≤ x`.
-/

namespace E3

namespace HU

open Finset

lemma sum_Ico_telescope (N U : ℕ) (hN : 2 ≤ N) (hU : N ≤ U) :
    ∑ d ∈ Ico N U, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) = 1 / ((N : ℝ) - 1) - 1 / ((U : ℝ) - 1) := by
  induction U, hU using Nat.le_induction with
  | base => simp
  | succ U hNU ih =>
    rw [Finset.sum_Ico_succ_top hNU, ih]
    have hU2 : (2 : ℝ) ≤ U := by exact_mod_cast hN.trans hNU
    have h1 : (U : ℝ) - 1 ≠ 0 := by linarith
    have h2 : (U : ℝ) ≠ 0 := by linarith
    have e : ((U + 1 : ℕ) : ℝ) - 1 = U := by push_cast; ring
    rw [e]
    have : -(1 / ((U : ℝ) - 1)) + 1 / ((U : ℝ) * ((U : ℝ) - 1)) = -(1 / (U : ℝ)) := by
      field_simp; ring
    linarith

/-- `∑_{d∈D} 1/(d(d-1)) ≤ 1/(N-1)` for a finite set of naturals `d ≥ N ≥ 2`. -/
lemma sum_inv_mul_pred_le (D : Finset ℕ) (N : ℕ) (hN : 2 ≤ N) (hD : ∀ d ∈ D, N ≤ d) :
    ∑ d ∈ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) ≤ 1 / ((N : ℝ) - 1) := by
  set U := D.sup id + 1 + N
  have hsub : D ⊆ Ico N U := by
    intro d hd
    simp only [mem_Ico]
    refine ⟨hD d hd, ?_⟩
    have : d ≤ D.sup id := le_sup (f := id) hd
    omega
  have hpos : ∀ d ∈ Ico N U, (0 : ℝ) ≤ 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
    intro d hd
    have : (2 : ℝ) ≤ d := by exact_mod_cast hN.trans (mem_Ico.1 hd).1
    have : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    positivity
  calc ∑ d ∈ D, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) ≤ ∑ d ∈ Ico N U, (1 : ℝ) / ((d : ℝ) * ((d : ℝ) - 1)) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun d hd _ => hpos d hd)
    _ = 1 / ((N : ℝ) - 1) - 1 / ((U : ℝ) - 1) := sum_Ico_telescope N U hN (by omega)
    _ ≤ 1 / ((N : ℝ) - 1) := by
        have : (N : ℝ) ≤ U := by exact_mod_cast (show N ≤ U by omega)
        have : (2 : ℝ) ≤ N := by exact_mod_cast hN
        have : 0 ≤ 1 / ((U : ℝ) - 1) := by apply div_nonneg zero_le_one; linarith
        linarith

/-- At most `d` primes have `ord_p 2 = d` (they divide `2^d - 1`). -/
lemma card_ord_eq_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (d : ℕ) (hd : 0 < d) :
    (S.filter (fun p => ord2 p = d)).card ≤ d := by
  have hdvd : ∏ p ∈ S.filter (fun p => ord2 p = d), p ∣ 2 ^ d - 1 := by
    apply Finset.prod_primes_dvd
    · intro a ha; exact (hS a (mem_filter.1 ha).1).prime
    · intro a ha
      have h := (mem_filter.1 ha).2
      have : ord2 a ∣ d := h ▸ dvd_refl _
      exact (ord2_dvd_iff a d).1 this
  have hpos : 0 < 2 ^ d - 1 := by
    have : 2 ≤ 2 ^ d := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    omega
  have h1 := Nat.le_of_dvd hpos hdvd
  have h2 : 2 ^ (S.filter (fun p => ord2 p = d)).card ≤ ∏ p ∈ S.filter (fun p => ord2 p = d), p := by
    rw [← prod_const]
    exact prod_le_prod' (fun p hp => (hS p (mem_filter.1 hp).1).two_le)
  have h3 : 2 ^ (S.filter (fun p => ord2 p = d)).card < 2 ^ d := by omega
  exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 h3 |>.le

/-- `∑_{p∈S} f(ord_p 2) ≤ ∑_{d ∈ ord(S)} d f(d)`. -/
lemma sum_comp_ord_le (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (f : ℕ → ℝ) (hf : ∀ d, 0 ≤ f d) :
    ∑ p ∈ S, f (ord2 p) ≤ ∑ d ∈ S.image ord2, (d : ℝ) * f d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := ord2) (t := S.image ord2) (fun p hp => mem_image_of_mem _ hp)]
  apply sum_le_sum
  intro d hd
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
  have hpos : 0 < ord2 p := by
    haveI : NeZero p := ⟨(hS p hp).1.ne_zero⟩
    exact ord2_pos_of_odd ((hS p hp).1.odd_of_ne_two (hS p hp).2)
  have : ∑ x ∈ S.filter (fun x => ord2 x = ord2 p), f (ord2 x)
      = (S.filter (fun x => ord2 x = ord2 p)).card * f (ord2 p) := by
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.1 hx).2]), sum_const, nsmul_eq_mul]
  rw [this]
  apply mul_le_mul_of_nonneg_right _ (hf _)
  exact_mod_cast card_ord_eq_le S (fun x hx => (hS x hx).1) (ord2 p) hpos

/-- Weierstrass product inequality. -/
lemma prod_one_sub_ge {ι : Type*} (s : Finset ι) (x : ι → ℝ) (h0 : ∀ i ∈ s, 0 ≤ x i) (h1 : ∀ i ∈ s, x i ≤ 1) :
    1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 - x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have ih' := ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    have hxa0 := h0 a (mem_insert_self a s)
    have hxa1 := h1 a (mem_insert_self a s)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - x i) := prod_nonneg (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
    have hP1 : ∏ i ∈ s, (1 - x i) ≤ 1 := prod_le_one₀ (fun i hi => by linarith [h1 i (mem_insert_of_mem hi)])
      (fun i hi => by linarith [h0 i (mem_insert_of_mem hi)])
    nlinarith

lemma one_sub_ge_exp (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : Real.exp (-2 * x) ≤ 1 - x := by
  -- `e^{-2x} ≤ 1/(1+2x) ≤ 1 - x` on `[0, 1/2]`
  have h2 : 0 < 1 + 2 * x := by linarith
  have h3 : Real.exp (2 * x) ≥ 1 + 2 * x := by linarith [Real.add_one_le_exp (2 * x)]
  have h4 : Real.exp (-2 * x) = 1 / Real.exp (2 * x) := by rw [neg_mul, Real.exp_neg, one_div]
  rw [h4, div_le_iff₀ (Real.exp_pos _)]
  have : (1 - x) * (1 + 2 * x) ≥ 1 := by nlinarith
  nlinarith

lemma factor_le (q C : ℝ) (hq : 2 ≤ q) (hC : 0 ≤ C) :
    1 - (1 / q - C / q ^ 2) ≤ (1 - 1 / q) * Real.exp (2 * C / q ^ 2) := by
  have hq0 : 0 < q := by linarith
  have h1 : 1 + 2 * C / q ^ 2 ≤ Real.exp (2 * C / q ^ 2) := by linarith [Real.add_one_le_exp (2 * C / q ^ 2)]
  have h2 : 0 ≤ 1 - 1 / q := by rw [sub_nonneg, div_le_one hq0]; linarith
  have h3 : 1 - (1 / q - C / q ^ 2) ≤ (1 - 1 / q) * (1 + 2 * C / q ^ 2) := by
    have : (1 - 1 / q) * (1 + 2 * C / q ^ 2) - (1 - (1 / q - C / q ^ 2)) = C * (q - 2) / q ^ 3 := by
      field_simp; ring
    have : 0 ≤ C * (q - 2) / q ^ 3 := by apply div_nonneg (mul_nonneg hC (by linarith)); positivity
    linarith
  exact h3.trans (mul_le_mul_of_nonneg_left h1 h2)

/-- The upper half of Mertens' estimate, in the form used here. -/
def MertensUpper : Prop :=
  ∃ B' : ℝ, 0 ≤ B' ∧ ∀ (x : ℝ) (S : Finset ℕ), 3 ≤ x →
    (∀ p ∈ S, p.Prime ∧ (p : ℝ) ≤ x) → ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log x) + B'

/-- Mertens upper bound in the form used here. -/
lemma mertens_upper (hM : Mertens2) : MertensUpper := by
  obtain ⟨B, C, hBC⟩ := hM
  refine ⟨|B| + |C|, by positivity, fun x S hx hS => ?_⟩
  have h := hBC x (by linarith)
  have hlog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  have hC : C / Real.log x ≤ |C| := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [le_abs_self C, abs_nonneg C]
  have hsub : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ (range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / p := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro p hp
      simp only [mem_filter, mem_range]
      exact ⟨Nat.lt_succ_of_le (Nat.le_floor (hS p hp).2), (hS p hp).1⟩
    · intro _ _ _; positivity
  have := (abs_le.1 h).2
  linarith [le_abs_self B]

/-! ## The pieces of the final estimate -/

lemma rpow_neg_nat (d : ℕ) (k : ℕ) (hd : 0 < d) : (d : ℝ) ^ (-(k : ℝ)) = 1 / (d : ℝ) ^ k := by
  rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, one_div]

/-- **Old sparse tests of order `> Y`.** -/
lemma sparse_old_le (hA : AtomLemma) :
    ∃ (K_A : ℕ) (C_A : ℝ), 0 ≤ C_A ∧ ∀ K : ℕ, K_A ≤ K → Even K → ∀ (Y : ℝ) (S : Finset ℕ) (t : ℕ → ℕ), 2 ≤ Y →
      (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ^ 10 ≤ p ∧ Y < ord2 p) →
      ∑ p ∈ S, hitProb K p t ≤ 2 * C_A / Y ^ 2 := by
  obtain ⟨K_A, C_A, hat⟩ := hitProb_le_sparse hA
  refine ⟨K_A, max C_A 0, le_max_right _ _, fun K hK hKe Y S t hY hS => ?_⟩
  have hY0 : 0 < Y := by linarith
  have h1 : ∑ p ∈ S, hitProb K p t ≤ ∑ p ∈ S, max C_A 0 * (1 / (ord2 p : ℝ) ^ 4) := by
    apply sum_le_sum
    intro p hp
    obtain ⟨hpp, hp2, hsp, _⟩ := hS p hp
    haveI : NeZero p := ⟨hpp.ne_zero⟩
    have hd := ord2_pos_of_odd (hpp.odd_of_ne_two hp2)
    have := hat K hK hKe p hpp hp2 hsp t
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, rpow_neg_nat _ 4 hd] at this
    exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  rw [← mul_sum] at h1
  have h2 := sum_comp_ord_le S (fun p hp => ⟨(hS p hp).1, (hS p hp).2.1⟩) (fun d => 1 / (d : ℝ) ^ 4)
    (fun d => by positivity)
  set N := ⌊Y⌋₊ + 1
  have hN2 : 2 ≤ N := by have := Nat.le_floor (show ((2 : ℕ) : ℝ) ≤ Y by exact_mod_cast hY); omega
  have himg : ∀ d ∈ S.image ord2, N ≤ d ∧ Y < d := by
    intro d hd
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
    have hYd := (hS p hp).2.2.2
    refine ⟨?_, hYd⟩
    have : ⌊Y⌋₊ < ord2 p := (Nat.floor_lt hY0.le).2 hYd
    omega
  have h3 : ∑ d ∈ S.image ord2, (d : ℝ) * (1 / (d : ℝ) ^ 4)
      ≤ ∑ d ∈ S.image ord2, (1 / Y) * (1 / ((d : ℝ) * ((d : ℝ) - 1))) := by
    apply sum_le_sum
    intro d hd
    obtain ⟨hNd, hYd⟩ := himg d hd
    have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hN2.trans hNd
    have hd0 : (0 : ℝ) < d := by linarith
    have hdd : (0 : ℝ) < (d : ℝ) * ((d : ℝ) - 1) := by nlinarith
    rw [show (d : ℝ) * (1 / (d : ℝ) ^ 4) = 1 / (d : ℝ) ^ 3 by field_simp]
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hY0 hdd]
  rw [← mul_sum] at h3
  have h4 := sum_inv_mul_pred_le (S.image ord2) N hN2 (fun d hd => (himg d hd).1)
  have hN1 : (N : ℝ) - 1 ≥ Y / 2 := by
    have := Nat.lt_floor_add_one Y
    push_cast [N]; linarith
  have h5 : 1 / ((N : ℝ) - 1) ≤ 2 / Y := by
    rw [div_le_div_iff₀ (by linarith) hY0]; linarith
  calc ∑ p ∈ S, hitProb K p t ≤ max C_A 0 * ∑ p ∈ S, 1 / (ord2 p : ℝ) ^ 4 := h1
    _ ≤ max C_A 0 * ((1 / Y) * (2 / Y)) := by
        apply mul_le_mul_of_nonneg_left _ (le_max_right _ _)
        refine h2.trans (h3.trans ?_)
        exact mul_le_mul_of_nonneg_left (h4.trans h5) (by positivity)
    _ = 2 * max C_A 0 / Y ^ 2 := by field_simp

/-- **The product of the step factors.** -/
lemma prod_factor_le (G : Finset ℕ) (C : ℝ) (hC : 0 ≤ C) (N : ℕ) (hN : 2 ≤ N) (hG : ∀ q ∈ G, N ≤ q) :
    ∏ q ∈ G, (1 - (1 / (q : ℝ) - C / (q : ℝ) ^ 2)) ≤ Vprod G * Real.exp (2 * C / ((N : ℝ) - 1)) := by
  have hq2 : ∀ q ∈ G, (2 : ℝ) ≤ q := fun q hq => by exact_mod_cast hN.trans (hG q hq)
  have h1 : ∏ q ∈ G, (1 - (1 / (q : ℝ) - C / (q : ℝ) ^ 2))
      ≤ ∏ q ∈ G, ((1 - 1 / (q : ℝ)) * Real.exp (2 * C / (q : ℝ) ^ 2)) := by
    apply prod_le_prod₀
    · intro q hq
      have := hq2 q hq
      have : 1 / (q : ℝ) - C / (q : ℝ) ^ 2 ≤ 1 := by
        have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        have : 0 ≤ C / (q : ℝ) ^ 2 := by positivity
        linarith
      linarith
    · intro q hq; exact factor_le q C (hq2 q hq) hC
  rw [prod_mul_distrib, ← Real.exp_sum] at h1
  refine h1.trans ?_
  unfold Vprod
  apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun q hq => by
    have := hq2 q hq; rw [sub_nonneg, div_le_one (by linarith)]; linarith))
  apply Real.exp_le_exp.2
  have : ∑ q ∈ G, 2 * C / (q : ℝ) ^ 2 = 2 * C * ∑ q ∈ G, 1 / (q : ℝ) ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl (fun q _ => by ring)
  rw [this, show 2 * C / ((N : ℝ) - 1) = 2 * C * (1 / ((N : ℝ) - 1)) by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h2 : ∑ q ∈ G, 1 / (q : ℝ) ^ 2 ≤ ∑ q ∈ G, 1 / ((q : ℝ) * ((q : ℝ) - 1)) := by
    apply sum_le_sum
    intro q hq
    have := hq2 q hq
    apply one_div_le_one_div_of_le (by nlinarith)
    nlinarith
  exact h2.trans (sum_inv_mul_pred_le G N hN hG)

/-- Dropping a set of small reciprocal mass from a product. -/
lemma Vprod_sdiff_le (S Bd : Finset ℕ) (hBd : Bd ⊆ S) (hS : ∀ p ∈ S, 1 ≤ p)
    (hlam : ∑ p ∈ Bd, (1 : ℝ) / p ≤ 1 / 2) :
    Vprod (S \ Bd) ≤ Vprod S * (1 + 2 * ∑ p ∈ Bd, (1 : ℝ) / p) := by
  set lam := ∑ p ∈ Bd, (1 : ℝ) / p
  have hlam0 : 0 ≤ lam := sum_nonneg (fun p _ => by positivity)
  have hsplit : Vprod S = Vprod (S \ Bd) * Vprod Bd := by
    unfold Vprod; rw [prod_sdiff hBd]
  have hx : ∀ p ∈ Bd, (0 : ℝ) ≤ 1 / p ∧ (1 : ℝ) / p ≤ 1 := by
    intro p hp
    have : (1 : ℝ) ≤ p := by exact_mod_cast hS p (hBd hp)
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  have hVB : 1 - lam ≤ Vprod Bd := prod_one_sub_ge Bd (fun p => 1 / (p : ℝ)) (fun p hp => (hx p hp).1) (fun p hp => (hx p hp).2)
  have hVsd : 0 ≤ Vprod (S \ Bd) := Vprod_nonneg _ (fun p hp => hS p (mem_sdiff.1 hp).1)
  rw [hsplit]
  have h1 : Vprod (S \ Bd) ≤ Vprod (S \ Bd) * ((1 - lam) * (1 + 2 * lam)) := by
    have : 1 ≤ (1 - lam) * (1 + 2 * lam) := by nlinarith
    nlinarith
  calc Vprod (S \ Bd) ≤ Vprod (S \ Bd) * ((1 - lam) * (1 + 2 * lam)) := h1
    _ ≤ Vprod (S \ Bd) * (Vprod Bd * (1 + 2 * lam)) := by
        apply mul_le_mul_of_nonneg_left _ hVsd
        exact mul_le_mul_of_nonneg_right hVB (by linarith)
    _ = Vprod (S \ Bd) * Vprod Bd * (1 + 2 * lam) := by ring

/-- **Lower bound for the reference product.** -/
lemma Vprod_lower (hM : MertensUpper) : ∃ B' : ℝ, 0 ≤ B' ∧ ∀ (z : ℝ) (S : Finset ℕ), 3 ≤ z ^ 10 →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) →
    Real.exp (-2 * (Real.log (Real.log (z ^ 10)) + B' + 1)) ≤ Vprod S := by
  obtain ⟨B', hB', hmer⟩ := hM
  refine ⟨B', hB', fun z S hz hS => ?_⟩
  classical
  set Dn := S.filter (fun p : ℕ => (p : ℝ) < (ord2 p : ℝ) ^ 10)
  set Sp := S.filter (fun p : ℕ => ¬ (p : ℝ) < (ord2 p : ℝ) ^ 10)
  have hsum : ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log (z ^ 10)) + B' + 1 := by
    rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => (p : ℝ) < (ord2 p : ℝ) ^ 10)]
    have hd : ∑ p ∈ Dn, (1 : ℝ) / p ≤ Real.log (Real.log (z ^ 10)) + B' := by
      apply hmer (z ^ 10) Dn hz
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨hpp, _, hpz⟩ := hS p hp.1
      exact ⟨hpp, hp.2.le.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hpz 10)⟩
    have hs : ∑ p ∈ Sp, (1 : ℝ) / p ≤ 1 := by
      have h1 : ∑ p ∈ Sp, (1 : ℝ) / p ≤ ∑ p ∈ Sp, 1 / (ord2 p : ℝ) ^ 10 := by
        apply sum_le_sum
        intro p hp
        rw [mem_filter] at hp
        obtain ⟨hpp, hp2, _⟩ := hS p hp.1
        haveI : NeZero p := ⟨hpp.ne_zero⟩
        have hd := ord2_pos_of_odd (hpp.odd_of_ne_two hp2)
        apply one_div_le_one_div_of_le (by positivity)
        push_neg at hp; exact hp.2
      have h2 := sum_comp_ord_le Sp (fun p hp => ⟨(hS p (mem_filter.1 hp).1).1, (hS p (mem_filter.1 hp).1).2.1⟩)
        (fun d => 1 / (d : ℝ) ^ 10) (fun d => by positivity)
      have himg : ∀ d ∈ Sp.image ord2, 2 ≤ d := by
        intro d hd
        obtain ⟨p, hp, rfl⟩ := mem_image.1 hd
        exact ord2_ge_two (hS p (mem_filter.1 hp).1).1 (hS p (mem_filter.1 hp).1).2.1
      have h3 : ∑ d ∈ Sp.image ord2, (d : ℝ) * (1 / (d : ℝ) ^ 10) ≤ ∑ d ∈ Sp.image ord2, 1 / ((d : ℝ) * ((d : ℝ) - 1)) := by
        apply sum_le_sum
        intro d hd
        have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast himg d hd
        rw [show (d : ℝ) * (1 / (d : ℝ) ^ 10) = 1 / (d : ℝ) ^ 9 by field_simp]
        apply one_div_le_one_div_of_le (by nlinarith)
        have : (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := by nlinarith
        calc (d : ℝ) * ((d : ℝ) - 1) ≤ (d : ℝ) ^ 2 := this
          _ ≤ (d : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h4 := sum_inv_mul_pred_le (Sp.image ord2) 2 le_rfl himg
      have h5 : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
      rw [h5] at h4
      linarith
    linarith
  have hfac : ∀ p ∈ S, Real.exp (-2 * (1 / (p : ℝ))) ≤ 1 - 1 / (p : ℝ) := by
    intro p hp
    have h3 : (3 : ℝ) ≤ p := by
      have := (hS p hp).1.two_le; have := (hS p hp).2.1
      exact_mod_cast (show 3 ≤ p by omega)
    apply one_sub_ge_exp _ (by positivity)
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  unfold Vprod
  calc Real.exp (-2 * (Real.log (Real.log (z ^ 10)) + B' + 1))
      ≤ Real.exp (-2 * ∑ p ∈ S, (1 : ℝ) / p) := Real.exp_le_exp.2 (by linarith)
    _ = ∏ p ∈ S, Real.exp (-2 * (1 / (p : ℝ))) := by rw [mul_sum, Real.exp_sum]
    _ ≤ ∏ p ∈ S, (1 - 1 / (p : ℝ)) := prod_le_prod₀ (fun p _ => (Real.exp_pos _).le) hfac

end HU

end E3
