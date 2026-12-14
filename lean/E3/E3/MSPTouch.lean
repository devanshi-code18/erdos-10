import E3.MSnatPieces
import E3.HeadLowerBounds
import E3.HeadConv
import E3.HeadLowerAux

/-!
# Touched-head weight for the complete moments (5) of Theorem 10.31 (MS♮)

* `costH b p`: `1/p` for a dense head prime (`p < (ord_p 2)^{4b+5}`), `(ord_p 2)^{-4}` otherwise.
* `block_cost_le`: the weight of the head primes whose order is divisible by a prime `ℓ` is
  `≤ (C_T (1 + log log X) + 1)/(ℓ − 1)`, `X = z^{4b+5}`: dense primes by the touching weight
  (`p ≡ 1 (mod ℓ)`), sparse ones by `#{p : ord_p 2 = d} ≤ d`.
* `touch_sum`: union bound over `q ∈ S` and `ℓ ∈ I(q)`: `≤ C |S| Δ`.
* `hit_touch_sum`: the same for complete-model hit probabilities, via the atom lemma at `A = 4b+5`.
-/

namespace E3.MSP

open Finset Real

/-- Head cost: `1/p` for dense head primes, `(ord_p 2)^{-4}` for sparse ones. -/
noncomputable def costH (b : ℝ) (p : ℕ) : ℝ :=
  if (p : ℝ) < (ord2 p : ℝ) ^ (4 * b + 5) then 1 / (p : ℝ) else (ord2 p : ℝ) ^ (-4 : ℝ)

theorem costH_nonneg (b : ℝ) (p : ℕ) : 0 ≤ costH b p := by
  unfold costH; split_ifs
  · positivity
  · exact Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- The weight of the head primes whose order is divisible by `ℓ`. -/
theorem block_cost_le (b z : ℝ) (hb : 0 < b) (hz : 3 ≤ z) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z) (C_T : ℝ)
    (hTW : ∀ (ℓ : ℕ) (X : ℝ), ℓ.Prime → 3 ≤ X →
      ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p
        ≤ C_T * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1))
    (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∑ p ∈ P.filter (fun p => ℓ ∣ ord2 p), costH b p
      ≤ (max C_T 0 * (1 + Real.log (Real.log (z ^ (4 * b + 5)))) + 1) / ((ℓ : ℝ) - 1) := by
  classical
  set e := 4 * b + 5
  have he1 : 1 ≤ e := by simp only [e]; linarith
  have hℓ2 : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ.two_le
  have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  set X := z ^ e
  have hX : 3 ≤ X := by
    have : z ≤ z ^ e := by
      calc z = z ^ (1 : ℝ) := (Real.rpow_one z).symm
        _ ≤ z ^ e := Real.rpow_le_rpow_of_exponent_le (by linarith) he1
    linarith
  set Pl := P.filter (fun p => ℓ ∣ ord2 p)
  set Dn := Pl.filter (fun p : ℕ => (p : ℝ) < (ord2 p : ℝ) ^ e)
  set Sp := Pl.filter (fun p : ℕ => ¬ (p : ℝ) < (ord2 p : ℝ) ^ e)
  have hsplit : ∑ p ∈ Pl, costH b p = ∑ p ∈ Dn, 1 / (p : ℝ) + ∑ p ∈ Sp, (ord2 p : ℝ) ^ (-4 : ℝ) := by
    unfold costH
    rw [Finset.sum_ite]
  -- dense
  have hdense : ∑ p ∈ Dn, 1 / (p : ℝ) ≤ max C_T 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := by
    have hsub : Dn ⊆ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1) := by
      intro p hp
      have hp1 := Finset.mem_filter.1 hp
      have hp2 := Finset.mem_filter.1 hp1.1
      obtain ⟨hpp, hpne, hdz⟩ := hP p hp2.1
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.lt_succ_of_le (Nat.le_floor ?_), hpp, ?_⟩
      · have : (ord2 p : ℝ) ^ e ≤ z ^ e := Real.rpow_le_rpow (Nat.cast_nonneg _) hdz (by linarith)
        linarith [hp1.2]
      · have hdvd : ord2 p ∣ p - 1 := by
          haveI : Fact p.Prime := ⟨hpp⟩
          exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (two_ne_zero_zmod hpp hpne))
        have hℓp : ℓ ∣ p - 1 := dvd_trans hp2.2 hdvd
        have h1 : p % ℓ = 1 % ℓ := ((Nat.modEq_iff_dvd' hpp.one_lt.le).2 hℓp).symm
        rw [h1, Nat.mod_eq_of_lt hℓ.one_lt]
    have hlog : 0 ≤ 1 + Real.log (Real.log X) := by
      have h1 : 1 ≤ Real.log X := by
        rw [Real.le_log_iff_exp_le (by linarith)]; have := Real.exp_one_lt_d9; linarith
      have := Real.log_nonneg h1; linarith
    calc ∑ p ∈ Dn, 1 / (p : ℝ)
        ≤ ∑ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % ℓ = 1), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ C_T * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) := hTW ℓ X hℓ hX
      _ ≤ max C_T 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hlog) hℓ1.le
  -- sparse
  have hPrime : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP p hp).1, (hP p hp).2.1⟩
  have hsparse : ∑ p ∈ Sp, (ord2 p : ℝ) ^ (-4 : ℝ) ≤ 1 / ((ℓ : ℝ) - 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p => ord2 p) (t := Sp.image ord2)
      (fun p hp => Finset.mem_image_of_mem _ hp)]
    calc ∑ d ∈ Sp.image ord2, ∑ p ∈ Sp.filter (fun p => ord2 p = d), (ord2 p : ℝ) ^ (-4 : ℝ)
        = ∑ d ∈ Sp.image ord2, ((Sp.filter (fun p => ord2 p = d)).card : ℝ) * (d : ℝ) ^ (-4 : ℝ) := by
          refine Finset.sum_congr rfl (fun d _ => ?_)
          rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.1 hp).2]), Finset.sum_const,
            nsmul_eq_mul]
      _ ≤ ∑ d ∈ Sp.image ord2, (d : ℝ) * (d : ℝ) ^ (-4 : ℝ) := by
          refine Finset.sum_le_sum (fun d _ => mul_le_mul_of_nonneg_right ?_ (by positivity))
          have : (Sp.filter (fun p => ord2 p = d)).card ≤ d :=
            le_trans (Finset.card_le_card (fun p hp => by
              simp only [Finset.mem_filter] at hp ⊢
              exact ⟨(Finset.mem_filter.1 (Finset.mem_filter.1 hp.1).1).1, hp.2⟩))
              (card_ord_eq_le P hPrime d)
          exact_mod_cast this
      _ ≤ ∑ d ∈ Sp.image ord2, 1 / (d : ℝ) ^ 2 := by
          refine Finset.sum_le_sum (fun d hd => ?_)
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hpp := hP p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
          have hd1 : (1 : ℝ) ≤ ord2 p := by exact_mod_cast (ord2_pos' hpp.1 hpp.2.1)
          have hd0 : (0 : ℝ) < ord2 p := by linarith
          have e1 : (ord2 p : ℝ) * (ord2 p : ℝ) ^ (-4 : ℝ) = (ord2 p : ℝ) ^ (-3 : ℝ) := by
            rw [show (-3 : ℝ) = 1 + (-4) by norm_num, Real.rpow_add hd0, Real.rpow_one]
          have e2 : 1 / (ord2 p : ℝ) ^ 2 = (ord2 p : ℝ) ^ (-2 : ℝ) := by
            rw [Real.rpow_neg hd0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, one_div]
          rw [e1, e2]
          exact Real.rpow_le_rpow_of_exponent_le hd1 (by norm_num)
      _ ≤ 1 / ((ℓ : ℝ) - 1) := by
          apply sum_inv_sq_le _ ℓ hℓ.two_le
          intro d hd
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hd
          have hdiv := (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).2
          have hpp := hP p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1
          exact Nat.le_of_dvd (ord2_pos' hpp.1 hpp.2.1) hdiv
  rw [hsplit]
  calc ∑ p ∈ Dn, 1 / (p : ℝ) + ∑ p ∈ Sp, (ord2 p : ℝ) ^ (-4 : ℝ)
      ≤ max C_T 0 * (1 + Real.log (Real.log X)) / ((ℓ : ℝ) - 1) + 1 / ((ℓ : ℝ) - 1) :=
        add_le_add hdense hsparse
    _ = (max C_T 0 * (1 + Real.log (Real.log (z ^ (4 * b + 5)))) + 1) / ((ℓ : ℝ) - 1) := by
        rw [add_div]

open Classical in
/-- Union bound over the middle primes. -/
theorem touch_union (P₀ S : Finset ℕ) (Y : ℝ) (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival Y q, ℓ ∣ ord2 p), f p ≤
      ∑ q ∈ S, ∑ ℓ ∈ Ival Y q, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), f p := by
  have h1 : ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival Y q, ℓ ∣ ord2 p), f p ≤
      ∑ q ∈ S, ∑ p ∈ P₀.filter (Touches (Ival Y q)), f p := by
    calc ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival Y q, ℓ ∣ ord2 p), f p
        ≤ ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival Y q, ℓ ∣ ord2 p),
            ∑ q ∈ S, (if Touches (Ival Y q) p then f p else 0) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨q, hq, hT⟩ := (Finset.mem_filter.1 hp).2
          have hTq : Touches (Ival Y q) p := hT
          calc f p = if Touches (Ival Y q) p then f p else 0 := by rw [if_pos hTq]
            _ ≤ ∑ q' ∈ S, (if Touches (Ival Y q') p then f p else 0) :=
                Finset.single_le_sum (f := fun q' => if Touches (Ival Y q') p then f p else 0)
                  (fun q' _ => by split_ifs <;> simp [hf]) hq
      _ = ∑ q ∈ S, ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival Y q, ℓ ∣ ord2 p),
            (if Touches (Ival Y q) p then f p else 0) := Finset.sum_comm
      _ ≤ ∑ q ∈ S, ∑ p ∈ P₀.filter (Touches (Ival Y q)), f p := by
          refine Finset.sum_le_sum fun q _ => ?_
          rw [← Finset.sum_filter]
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => hf _)
          intro p hp
          simp only [Finset.mem_filter] at hp ⊢
          exact ⟨hp.1.1, hp.2⟩
  refine h1.trans (Finset.sum_le_sum fun q _ => ?_)
  exact touch_sum_le P₀ (Ival Y q) P₀ f hf (subset_refl _)

/-- **Touched-head weight.** -/
theorem touch_sum (hTW : TouchWeight) : ∀ c' b : ℝ, 0 < c' → c' < 1 / 3 → 2 < b →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η : ℝ, 0 < η → η < 1 → ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P₀ S : Finset ℕ), (∀ p ∈ P₀, E3.MS.IsHead c' H p) → (∀ q ∈ S, E3.MS.IsMid c' η b H q) →
      ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (E3.MS.Ycut H) q, ℓ ∣ ord2 p), costH b p
        ≤ C * S.card * E3.MS.Delta H := by
  obtain ⟨C_T, hT⟩ := hTW
  intro c' b hc _ hb
  set CT := max C_T 0
  have hCT : 0 ≤ CT := le_max_right _ _
  have hlb : 0 ≤ Real.log (4 * b + 5) := Real.log_nonneg (by linarith)
  set C1 := CT * (1 + Real.log (4 * b + 5)) + CT + 1
  have hC1 : 0 ≤ C1 := by positivity
  refine ⟨4 * C1, by positivity, fun η hη hη1 => ?_⟩
  set L₀ := max 3 ((2 : ℝ) ^ (1 / c'))
  refine ⟨Real.exp L₀, fun H hH P₀ S hP₀ hS => ?_⟩
  have hHpos : (0 : ℝ) < H := lt_of_lt_of_le (Real.exp_pos _) hH
  set L := Real.log H
  have hLL₀ : L₀ ≤ L := by rw [Real.le_log_iff_exp_le hHpos]; exact hH
  have hL3 : 3 ≤ L := le_trans (le_max_left _ _) hLL₀
  have hL0 : 0 < L := by linarith
  have hlogL : 1 ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hL0]; have := Real.exp_one_lt_d9; linarith
  -- the head level
  set z := E3.MS.Z1 c' H
  have hLc : 2 ≤ L ^ c' := by
    have h2 : (2 : ℝ) ^ (1 / c') ≤ L := le_trans (le_max_right _ _) hLL₀
    calc (2 : ℝ) = ((2 : ℝ) ^ (1 / c')) ^ c' := by
          rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc.ne', Real.rpow_one]
      _ ≤ L ^ c' := Real.rpow_le_rpow (by positivity) h2 hc.le
  have hz3 : 3 ≤ z := by
    simp only [z, E3.MS.Z1]
    have := Real.add_one_le_exp (L ^ c')
    linarith
  have hz0 : 0 < z := by linarith
  have hlogz : Real.log z = L ^ c' := by simp only [z, E3.MS.Z1]; rw [Real.log_exp]
  have hll : Real.log (Real.log (z ^ (4 * b + 5))) ≤ Real.log (4 * b + 5) + Real.log L := by
    rw [Real.log_rpow hz0, hlogz, Real.log_mul (by linarith) (by positivity), Real.log_rpow hL0]
    have : c' * Real.log L ≤ Real.log L := by
      have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ L)
      nlinarith
    linarith
  -- the block cutoff
  set Y := E3.MS.Ycut H
  have hYdef : Y = L ^ 20 := by
    simp only [Y, E3.MS.Ycut]; rw [show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hY2 : 2 ≤ Y := by
    rw [hYdef]
    calc (2 : ℝ) ≤ 3 ^ 20 := by norm_num
      _ ≤ L ^ 20 := pow_le_pow_left₀ (by norm_num) hL3 20
  have hlogY : 1 ≤ Real.log Y := by
    rw [hYdef, Real.log_pow]; push_cast; linarith
  have hHead : ∀ p ∈ P₀, p.Prime ∧ p ≠ 2 ∧ (ord2 p : ℝ) ≤ z := fun p hp =>
    ⟨(hP₀ p hp).1, (hP₀ p hp).2.1, (hP₀ p hp).2.2⟩
  -- per ℓ
  set Cw := CT * (1 + Real.log (Real.log (z ^ (4 * b + 5)))) + 1
  have hCw : Cw ≤ C1 * (1 + Real.log L) := by
    simp only [Cw, C1]
    have h1 : CT * (1 + Real.log (Real.log (z ^ (4 * b + 5)))) ≤ CT * (1 + Real.log (4 * b + 5) + Real.log L) :=
      mul_le_mul_of_nonneg_left (by linarith) hCT
    have h2 : 0 ≤ Real.log L := by linarith
    have h3 : 0 ≤ (CT * (1 + Real.log (4 * b + 5)) + 1) * Real.log L := by positivity
    have e : (CT * (1 + Real.log (4 * b + 5)) + CT + 1) * (1 + Real.log L) =
        CT * (1 + Real.log (4 * b + 5) + Real.log L) + 1 + CT + (CT * (1 + Real.log (4 * b + 5)) + 1) * Real.log L := by
      ring
    rw [e]; linarith
  have hper : ∀ q ∈ S, ∀ ℓ ∈ Ival Y q, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), costH b p ≤
      C1 * (1 + Real.log L) * (2 / Y) := by
    intro q _ ℓ hℓ
    obtain ⟨hℓmem, hYℓ⟩ := Finset.mem_filter.1 hℓ
    have hℓp := Nat.prime_of_mem_primeFactors hℓmem
    have h := block_cost_le b z (by linarith) hz3 P₀ hHead C_T hT ℓ hℓp
    have hℓ1 : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
    have h2 : 1 / ((ℓ : ℝ) - 1) ≤ 2 / Y := by
      rw [div_le_div_iff₀ hℓ1 (by linarith)]; linarith
    have hCw0 : 0 ≤ Cw := by
      have : 0 ≤ Real.log (Real.log (z ^ (4 * b + 5))) := by
        apply Real.log_nonneg
        rw [Real.log_rpow hz0, hlogz]
        have : 1 ≤ 4 * b + 5 := by linarith
        nlinarith
      positivity
    calc _ ≤ Cw / ((ℓ : ℝ) - 1) := h
      _ = Cw * (1 / ((ℓ : ℝ) - 1)) := by rw [mul_one_div]
      _ ≤ (C1 * (1 + Real.log L)) * (2 / Y) := mul_le_mul hCw h2 (by positivity) (by positivity)
  -- per q
  have hcardI : ∀ q ∈ S, ((Ival Y q).card : ℝ) ≤ L := by
    intro q hq
    obtain ⟨hqp, hq2, -, hqH, -⟩ := hS q hq
    have hd1 : 1 ≤ ord2 q := ord2_pos' hqp hq2
    have h := card_Ival_le Y ((H : ℝ) ^ η) (by linarith) (ord2 q) hd1 hqH.le
    have hlogH : Real.log ((H : ℝ) ^ η) ≤ L := by
      rw [Real.log_rpow hHpos]; nlinarith
    have hI : ((Ival Y q).card : ℝ) * Real.log Y ≤ L := by
      unfold Ival; exact h.trans hlogH
    have hc0 : (0 : ℝ) ≤ (Ival Y q).card := Nat.cast_nonneg _
    nlinarith
  have hq : ∀ q ∈ S, ∑ ℓ ∈ Ival Y q, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), costH b p ≤
      4 * C1 * E3.MS.Delta H := by
    intro q hqS
    calc ∑ ℓ ∈ Ival Y q, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), costH b p
        ≤ ∑ _ℓ ∈ Ival Y q, C1 * (1 + Real.log L) * (2 / Y) := Finset.sum_le_sum (hper q hqS)
      _ = (Ival Y q).card * (C1 * (1 + Real.log L) * (2 / Y)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ L * (C1 * (1 + Real.log L) * (2 / Y)) := by
          have h0 : 0 ≤ Real.log L := by linarith
          exact mul_le_mul_of_nonneg_right (hcardI q hqS) (by positivity)
      _ = 2 * C1 * (L * (1 + Real.log L) / Y) := by ring
      _ ≤ 4 * C1 * E3.MS.Delta H := by
          simp only [E3.MS.Delta]
          have : 0 ≤ L * (1 + Real.log L) / Y := by
            have : 0 ≤ Real.log L := by linarith
            positivity
          nlinarith
  calc _ ≤ ∑ q ∈ S, ∑ ℓ ∈ Ival Y q, ∑ p ∈ P₀.filter (fun p => ℓ ∣ ord2 p), costH b p :=
        touch_union P₀ S Y (costH b) (costH_nonneg b)
    _ ≤ ∑ _q ∈ S, 4 * C1 * E3.MS.Delta H := Finset.sum_le_sum hq
    _ = 4 * C1 * S.card * E3.MS.Delta H := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Hit probability against the head cost (atom lemma at `A = 4b + 5`). -/
theorem hitProb_le_costH (hA : AtomLemma) (b : ℝ) (hb : 2 < b) :
    ∃ (K₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → Even K → ∀ (p : ℕ) (t : ℕ → ℕ), p.Prime → p ≠ 2 →
      hitProb K p t ≤ C * costH b p := by
  obtain ⟨K_A, C_A, h⟩ := hitProb_le_atom hA (4 * b + 5) (by linarith)
  set CA := max C_A 0
  refine ⟨K_A, 1 + CA, by positivity, fun K hK hKe p t hp hp2 => ?_⟩
  have h1 := h K hK hKe p t hp hp2 (two_le_ord2 hp hp2)
  have hd2 : (2 : ℝ) ≤ ord2 p := by exact_mod_cast two_le_ord2 hp hp2
  have hd0 : (0 : ℝ) < ord2 p := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hCA : C_A * (ord2 p : ℝ) ^ (-(4 * b + 5)) ≤ CA * (ord2 p : ℝ) ^ (-(4 * b + 5)) :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  have hCA0 : 0 ≤ CA := le_max_right _ _
  have hneg : (ord2 p : ℝ) ^ (-(4 * b + 5)) = 1 / (ord2 p : ℝ) ^ (4 * b + 5) := by
    rw [Real.rpow_neg hd0.le, one_div]
  unfold costH
  split_ifs with hden
  · have : (ord2 p : ℝ) ^ (-(4 * b + 5)) ≤ 1 / (p : ℝ) := by
      rw [hneg]; exact one_div_le_one_div_of_le hp0 hden.le
    have := mul_le_mul_of_nonneg_left this hCA0
    nlinarith
  · push_neg at hden
    have h4 : (ord2 p : ℝ) ^ (-(4 * b + 5)) ≤ (ord2 p : ℝ) ^ (-4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have h5 : 1 / (p : ℝ) ≤ (ord2 p : ℝ) ^ (-(4 * b + 5)) := by
      rw [hneg]; exact one_div_le_one_div_of_le (by positivity) hden
    have := mul_le_mul_of_nonneg_left h4 hCA0
    nlinarith

/-- **Touched-head hit weight** (complete model), from the touching weight and the atom lemma. -/
theorem hit_touch_sum (hTW : TouchWeight) (hA : AtomLemma) : ∀ c' b : ℝ, 0 < c' → c' < 1 / 3 → 2 < b →
    ∃ (K₀ : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ K : ℕ, K₀ ≤ K → Even K →
    ∀ η : ℝ, 0 < η → η < 1 → ∃ H₀ : ℝ, ∀ H : ℕ, H₀ ≤ H →
    ∀ (P₀ S : Finset ℕ) (t : ℕ → ℕ), (∀ p ∈ P₀, E3.MS.IsHead c' H p) → (∀ q ∈ S, E3.MS.IsMid c' η b H q) →
      ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (E3.MS.Ycut H) q, ℓ ∣ ord2 p), hitProb K p t
        ≤ C * S.card * E3.MS.Delta H := by
  intro c' b hc hc3 hb
  obtain ⟨C, hC, hts⟩ := touch_sum hTW c' b hc hc3 hb
  obtain ⟨K₀, Ch, hCh, hhit⟩ := hitProb_le_costH hA b hb
  refine ⟨K₀, Ch * C, mul_nonneg hCh hC, fun K hK hKe η hη hη1 => ?_⟩
  obtain ⟨H₀, hH₀⟩ := hts η hη hη1
  refine ⟨H₀, fun H hH P₀ S t hP₀ hS => ?_⟩
  have h := hH₀ H hH P₀ S hP₀ hS
  calc ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (E3.MS.Ycut H) q, ℓ ∣ ord2 p), hitProb K p t
      ≤ ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (E3.MS.Ycut H) q, ℓ ∣ ord2 p), Ch * costH b p := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hpP := (Finset.mem_filter.1 hp).1
        exact hhit K hK hKe p t (hP₀ p hpP).1 (hP₀ p hpP).2.1
    _ = Ch * ∑ p ∈ P₀.filter (fun p => ∃ q ∈ S, ∃ ℓ ∈ Ival (E3.MS.Ycut H) q, ℓ ∣ ord2 p), costH b p := by
        rw [Finset.mul_sum]
    _ ≤ Ch * (C * S.card * E3.MS.Delta H) := mul_le_mul_of_nonneg_left h hCh
    _ = Ch * C * S.card * E3.MS.Delta H := by ring

end E3.MSP
