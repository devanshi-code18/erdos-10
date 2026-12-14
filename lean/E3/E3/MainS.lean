import E3.Tail
import E3.Bound5
import E3.Statements

/-!
# Theorem S: the deterministic inequality

For fixed parameters, every admissible `(H, Q, P, r)` satisfies
`survivors ≥ 0.6 τ (H − Q)^K (1 − M − H β^K) − H^K · n₂ · (…)`,
`τ = (log 3Q)^{-C₀}`, `M = ∑_{H^{1-ε'} < p ≤ H} 1/p`, `β` the Bourgain–Chang saving on cells,
`n₂ = A log 2 · H / log H` (a bound for the number of primes of `P` above `H`).
-/

namespace E3

open Finset

lemma boxSurvivors_eq (K H : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) :
    boxSurvivors K H P r = ((box K H).filter (avoid P r)).card := by
  unfold boxSurvivors
  refine Finset.card_bij (fun a _ => fun i => (a i : ℕ)) ?_ ?_ ?_
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range, avoid]
    exact ⟨fun i => (a i).isLt, ha⟩
  · intro a _ a' _ h
    funext i; exact Fin.ext (congrFun h i)
  · intro b hb
    simp only [mem_filter, box, Fintype.mem_piFinset, mem_range, avoid] at hb
    exact ⟨fun i => ⟨b i, hb.1 i⟩, by simpa using hb.2, rfl⟩

lemma ord2_lt {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : ord2 q < q := by
  haveI : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 this)
  have := ZMod.pow_card_sub_one_eq_one h2
  have hd : ord2 q ∣ q - 1 := orderOf_dvd_of_pow_eq_one this
  have h2le := hq.two_le
  have h3 : ord2 q ≤ q - 1 := Nat.le_of_dvd (by omega) hd
  omega

lemma ord2_pos {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) : 0 < ord2 q := by
  unfold ord2
  have hc : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have h1 : ((ZMod.unitOfCoprime 2 hc : (ZMod q)ˣ) : ZMod q) = 2 := by simp
  rw [← h1, orderOf_units]; exact orderOf_pos _

/-- The number of primes of `P` above `X > 1` is at most `A log 2 · H / log X` when
`∏_{q∈P} q ≤ 2^{AH}`. -/
lemma card_big_primes_le (P : Finset ℕ) (A H X : ℝ) (hX : 1 < X) (hP0 : ∀ q ∈ P, 0 < q)
    (hprod : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H)) :
    ((P.filter (fun q : ℕ => X < (q : ℝ))).card : ℝ) ≤ A * Real.log 2 * H / Real.log X := by
  have hlogX : 0 < Real.log X := Real.log_pos hX
  rw [le_div_iff₀ hlogX]
  set T := P.filter (fun q : ℕ => X < (q : ℝ))
  have h1 : X ^ T.card ≤ ∏ q ∈ T, (q : ℝ) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => by linarith) (fun q hq => (mem_filter.1 hq).2.le)
  have h2 : ∏ q ∈ T, (q : ℝ) ≤ ∏ q ∈ P, (q : ℝ) :=
    Finset.prod_le_prod_of_subset_of_one_le₀ (filter_subset _ _) (fun q _ => by positivity)
      (fun q hq _ => by exact_mod_cast hP0 q hq)
  have h3 : X ^ T.card ≤ (2 : ℝ) ^ (A * H) := h1.trans (h2.trans hprod)
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_rpow (by norm_num)] at h4
  linarith

set_option maxHeartbeats 1000000 in
/-- **Theorem S, deterministic form.** -/
theorem thmS_main {K : ℕ} {C₀ ε C_A A ε' : ℝ} (hK4 : 4 ≤ K) (hC₀ : 0 < C₀) (h5 : Bound5 K C₀)
    (hε : 0 < ε) (hε' : 0 < ε') (hε'1 : ε' < 1)
    (hBCp : ∀ (q H L c ξ : ℕ), q.Prime → q ≠ 2 → 0 < L → ξ ∈ Ico 1 q →
      (q : ℝ) ^ (1 / 2 : ℝ) < orderOf ((2 ^ L : ℕ) : ZMod q) →
      ‖∑ a ∈ prog H L c, eN q (ξ * 2 ^ a : ℤ)‖
        ≤ (progLen H L c : ℝ) * (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) ^ (-ε)
          + (progLen H L c : ℝ) ^ (1 - ε) + (q : ℝ) ^ (1 / 2 : ℝ))
    (hAt : ∀ (H q : ℕ) (r : ℕ → ℕ), q.Prime → q ≠ 2 → 2 ≤ ord2 q → ord2 q ≤ H →
        (((box K H).filter (hit q r)).card : ℝ)
          ≤ (2 * H : ℝ) ^ K * (1 / q + C_A * (ord2 q : ℝ) ^ (-(4 : ℝ))))
    (H Q : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) (hH : 2 ≤ H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hP : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (hprod : (∏ q ∈ P, (q : ℝ)) ≤ 2 ^ (A * H))
    (hcase : ∀ q ∈ P, ord2 q ∣ Q ∨ (H : ℝ) ^ (1 - ε') ≤ ord2 q)
    (hTlow : (H : ℝ) ^ (1 / 2 : ℝ) < (H : ℝ) ^ (1 - ε') / Q)
    (hnlow : 1 ≤ ((H / Q : ℕ) : ℝ))
    (hHe : 2 ≤ (H : ℝ) ^ (1 - ε'))
    (hpos : 0 ≤ 1 - (∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - ε') < (p : ℝ)),
        (1 : ℝ) / p) - H * (((H : ℝ) ^ (1 - ε') / Q) ^ (-ε) + ((H / Q : ℕ) : ℝ) ^ (-ε)
        + (H : ℝ) ^ (1 / 2 : ℝ) / ((H / Q : ℕ) : ℝ)) ^ K) :
    0.6 * Real.log (3 * Q) ^ (-C₀) * ((H : ℝ) - Q) ^ K *
        (1 - (∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - ε') < (p : ℝ)), (1 : ℝ) / p)
          - H * (((H : ℝ) ^ (1 - ε') / Q) ^ (-ε) + ((H / Q : ℕ) : ℝ) ^ (-ε)
            + (H : ℝ) ^ (1 / 2 : ℝ) / ((H / Q : ℕ) : ℝ)) ^ K)
      - (H : ℝ) ^ K * (A * Real.log 2 * H / Real.log H) *
          (1 / H + 2 ^ K * (1 / H + max C_A 0 * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ))))
      ≤ boxSurvivors K H P r := by
  classical
  -- notation
  set Msum := ∑ p ∈ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - ε') < (p : ℝ)), (1 : ℝ) / p
    with hMsum
  set Tlow : ℝ := (H : ℝ) ^ (1 - ε') / Q with hTlowdef
  set nlow : ℝ := ((H / Q : ℕ) : ℝ) with hnlowdef
  set β : ℝ := Tlow ^ (-ε) + nlow ^ (-ε) + (H : ℝ) ^ (1 / 2 : ℝ) / nlow with hβdef
  set Ph := P.filter (fun q => ord2 q ∣ Q) with hPhdef
  set Pt := P.filter (fun q => ¬ ord2 q ∣ Q) with hPtdef
  set L := lcmOrd Ph with hLdef
  have hHR : (2 : ℝ) ≤ H := by exact_mod_cast hH
  have hQR : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hLpos : 0 < L := by
    rw [hLdef, lcmOrd, Nat.pos_iff_ne_zero, Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨q, hq, h0⟩
    have := ord2_pos (hP q (mem_filter.1 hq).1).1 (hP q (mem_filter.1 hq).1).2
    omega
  have hLdvd : ∀ q ∈ Ph, ord2 q ∣ L := fun q hq => Finset.dvd_lcm hq
  have hLQ : L ∣ Q := Finset.lcm_dvd (fun q hq => (mem_filter.1 hq).2)
  have hLleQ : L ≤ Q := Nat.le_of_dvd hQ hLQ
  -- Step 0: survivors as a filter over the box
  rw [boxSurvivors_eq]
  set Gbox := (box K H).filter (avoid Ph r) with hGbox
  have hsplitP : (box K H).filter (avoid P r) = Gbox.filter (fun a => ∀ q ∈ Pt, ¬ hit q r a) := by
    rw [hGbox, Finset.filter_filter]
    refine filter_congr (fun a _ => ?_)
    simp only [avoid, hit, hPhdef, hPtdef, mem_filter]
    constructor
    · intro h; exact ⟨fun q hq => h q hq.1, fun q hq => h q hq.1⟩
    · rintro ⟨h1, h2⟩ q hq
      by_cases hd : ord2 q ∣ Q
      · exact h1 q ⟨hq, hd⟩
      · exact h2 q ⟨hq, hd⟩
  rw [hsplitP]
  -- Step 1: union bound
  have hunion := card_filter_forall_ge Gbox Pt (fun q a => hit q r a)
  -- Step 2: split the tail at H
  set T1 := Pt.filter (fun q => q ≤ H) with hT1
  set T2 := Pt.filter (fun q => ¬ q ≤ H) with hT2
  have hsumsplit : ∑ q ∈ Pt, ((Gbox.filter (hit q r)).card : ℝ)
      = ∑ q ∈ T1, ((Gbox.filter (hit q r)).card : ℝ) + ∑ q ∈ T2, ((Gbox.filter (hit q r)).card : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not Pt (fun q => q ≤ H) _).symm
  -- facts about tail primes
  have htail : ∀ q ∈ Pt, q.Prime ∧ q ≠ 2 ∧ (H : ℝ) ^ (1 - ε') ≤ ord2 q := by
    intro q hq
    rw [hPtdef, mem_filter] at hq
    exact ⟨(hP q hq.1).1, (hP q hq.1).2, (hcase q hq.1).resolve_left hq.2⟩
  -- Step 3: T1, relative bound on head-avoiding cells
  have hβ0 : 0 ≤ β := by positivity
  have hT1bound : ∀ q ∈ T1, ((Gbox.filter (hit q r)).card : ℝ) ≤ (Gbox.card : ℝ) * (1 / q + β ^ K) := by
    intro q hq1
    have hqT := (mem_filter.1 hq1)
    obtain ⟨hqp, hq2, hqord⟩ := htail q hqT.1
    have hqH : q ≤ H := hqT.2
    -- the progression bound for every cell
    have hTq : (q : ℝ) ^ (1 / 2 : ℝ) < orderOf ((2 ^ L : ℕ) : ZMod q) := by
      have h1 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqH) (by norm_num)
      have h2 : Tlow ≤ (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) := by
        refine le_trans ?_ (ord_two_pow_ge q L hLpos)
        have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLpos
        have hLQR : (L : ℝ) ≤ Q := by exact_mod_cast hLleQ
        calc Tlow = (H : ℝ) ^ (1 - ε') / Q := rfl
          _ ≤ (ord2 q : ℝ) / Q := div_le_div_of_nonneg_right hqord hQR.le
          _ ≤ (ord2 q : ℝ) / L := div_le_div_of_nonneg_left (by positivity) (by positivity) hLQR
      linarith
    have hcellβ : ∀ c ∈ resTuples K L, ∀ ξ ∈ Ico 1 q, ∀ i,
        ‖∑ a ∈ prog H L (c i), eN q (ξ * 2 ^ a : ℤ)‖ ≤ β * progLen H L (c i) := by
      intro c hc ξ hξ i
      have hb := hBCp q H L (c i) ξ hqp hq2 hLpos hξ hTq
      set n : ℝ := (progLen H L (c i) : ℝ)
      set T : ℝ := (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ)
      have hci : c i < L := by
        simp only [resTuples, Fintype.mem_piFinset, mem_range] at hc; exact hc i
      have hn : nlow ≤ n := by
        have h1 : H / Q ≤ H / L := Nat.div_le_div_left hLleQ hLpos
        have h2 := progLen_ge H L (c i) hci
        simp only [nlow, n]; exact_mod_cast h1.trans h2
      have hn1 : 1 ≤ n := le_trans hnlow hn
      have hT : Tlow ≤ T := by
        have h2 : Tlow ≤ (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) := by
          refine le_trans ?_ (ord_two_pow_ge q L hLpos)
          have hLQR : (L : ℝ) ≤ Q := by exact_mod_cast hLleQ
          calc Tlow = (H : ℝ) ^ (1 - ε') / Q := rfl
            _ ≤ (ord2 q : ℝ) / Q := div_le_div_of_nonneg_right hqord hQR.le
            _ ≤ (ord2 q : ℝ) / L := div_le_div_of_nonneg_left (by positivity)
                (by exact_mod_cast hLpos) hLQR
        exact h2
      have hTlowpos : 0 < Tlow := by
        have : (0 : ℝ) < (H : ℝ) ^ (1 / 2 : ℝ) := by positivity
        linarith
      have hqh : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (H : ℝ) ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hqH) (by norm_num)
      have e1 : n * T ^ (-ε) ≤ n * Tlow ^ (-ε) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hTlowpos hT (by linarith)) (by positivity)
      have e2 : n ^ (1 - ε) ≤ n * nlow ^ (-ε) := by
        rw [show (1 : ℝ) - ε = 1 + (-ε) by ring, Real.rpow_add (by linarith), Real.rpow_one]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by linarith) hn (by linarith)) (by positivity)
      have e3 : (q : ℝ) ^ (1 / 2 : ℝ) ≤ n * ((H : ℝ) ^ (1 / 2 : ℝ) / nlow) := by
        rw [mul_div_assoc', le_div_iff₀ (by linarith)]
        have : (q : ℝ) ^ (1 / 2 : ℝ) * nlow ≤ (H : ℝ) ^ (1 / 2 : ℝ) * n :=
          mul_le_mul hqh hn (by linarith) (by positivity)
        linarith
      calc _ ≤ n * T ^ (-ε) + n ^ (1 - ε) + (q : ℝ) ^ (1 / 2 : ℝ) := hb
        _ ≤ n * Tlow ^ (-ε) + n * nlow ^ (-ε) + n * ((H : ℝ) ^ (1 / 2 : ℝ) / nlow) := by linarith
        _ = β * n := by rw [hβdef]; ring
    -- sum over the head-avoiding cells
    have h1 := card_head_filter K H L hLpos Ph r hLdvd (hit q r)
    have h2 := card_head_filter K H L hLpos Ph r hLdvd (fun _ => True)
    simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial)] at h2
    have hfil : Gbox.filter (hit q r) = (box K H).filter (fun a => avoid Ph r a ∧ hit q r a) := by
      rw [hGbox, Finset.filter_filter]
    rw [hfil, h1, show (Gbox.card : ℝ) = ((box K H).filter (avoid Ph r)).card from rfl, h2]
    push_cast
    rw [Finset.sum_mul]
    exact sum_le_sum (fun c hc => card_cell_hit_le K H L hLpos c q hqp.ne_zero r β hβ0
      (fun ξ hξ i => hcellβ c (mem_filter.1 hc).1 ξ hξ i))
  -- Step 4: T2, absolute bounds
  set Cp := max C_A 0
  have hT2bound : ∀ q ∈ T2, ((Gbox.filter (hit q r)).card : ℝ)
      ≤ (H : ℝ) ^ K * (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)))) := by
    intro q hq2'
    have hqT := mem_filter.1 hq2'
    obtain ⟨hqp, hq2, hqord⟩ := htail q hqT.1
    have hqH : H < q := by have := hqT.2; omega
    have hsub : ((Gbox.filter (hit q r)).card : ℝ) ≤ ((box K H).filter (hit q r)).card := by
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _))
    refine hsub.trans ?_
    have hHpos : (0 : ℝ) < H := by linarith
    have hpart : 0 ≤ (H : ℝ) ^ K * (2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)))) := by
      positivity
    by_cases hd : H ≤ ord2 q
    · obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
      have := card_box_hit_le_of_ord_ge k H q
        ((Nat.coprime_primes Nat.prime_two hqp).2 (Ne.symm hq2)) r hd
      have h1 : (((box (k + 1) H).filter (hit q r)).card : ℝ) ≤ (H : ℝ) ^ (k + 1) * (1 / H) := by
        rw [pow_succ, mul_assoc, mul_one_div_cancel hHpos.ne', mul_one]; exact_mod_cast this
      nlinarith
    · push_neg at hd
      have hd2 : 2 ≤ ord2 q := by
        have : (2 : ℝ) ≤ ord2 q := le_trans hHe hqord
        exact_mod_cast this
      have h1 := hAt H q r hqp hq2 hd2 hd.le
      have hq1 : 1 / (q : ℝ) ≤ 1 / H := one_div_le_one_div_of_le hHpos (by exact_mod_cast hqH.le)
      have hdpos : (0 : ℝ) < (ord2 q : ℝ) := by linarith
      have hC : C_A * (ord2 q : ℝ) ^ (-(4 : ℝ)) ≤ Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)) := by
        have hm : (ord2 q : ℝ) ^ (-(4 : ℝ)) ≤ ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) hqord (by norm_num)
        calc C_A * (ord2 q : ℝ) ^ (-(4 : ℝ)) ≤ Cp * (ord2 q : ℝ) ^ (-(4 : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)) :=
              mul_le_mul_of_nonneg_left hm (le_max_right _ _)
      have h2 : (2 * H : ℝ) ^ K * (1 / q + C_A * (ord2 q : ℝ) ^ (-(4 : ℝ)))
          ≤ (H : ℝ) ^ K * (2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)))) := by
        rw [mul_pow]
        have : (1 / q + C_A * (ord2 q : ℝ) ^ (-(4 : ℝ))) ≤ 1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)) := by
          linarith
        have h0 : (0 : ℝ) ≤ 2 ^ K * (H : ℝ) ^ K := by positivity
        nlinarith
      have h3 : (0 : ℝ) ≤ (H : ℝ) ^ K * (1 / H) := by positivity
      nlinarith
  -- Step 5: sums
  have hT1sum : ∑ q ∈ T1, (1 / (q : ℝ) + β ^ K) ≤ Msum + H * β ^ K := by
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    have hsub : T1 ⊆ (range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - ε') < (p : ℝ)) := by
      intro q hq
      have hqT := mem_filter.1 hq
      obtain ⟨hqp, hq2, hqord⟩ := htail q hqT.1
      simp only [mem_filter, mem_range]
      refine ⟨by have := hqT.2; omega, hqp, lt_of_le_of_lt hqord ?_⟩
      exact_mod_cast ord2_lt hqp hq2
    have h1 : ∑ q ∈ T1, 1 / (q : ℝ) ≤ Msum :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have h2 : (T1.card : ℝ) ≤ H := by
      have : T1.card ≤ H := by
        calc T1.card ≤ ((range (H + 1)).filter (fun p : ℕ => p.Prime ∧ (H : ℝ) ^ (1 - ε') < (p : ℝ))).card :=
              card_le_card hsub
          _ ≤ ((range (H + 1)).filter (fun p => p ≠ 0)).card := by
              apply card_le_card; intro p hp
              simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1.ne_zero⟩
          _ = H := by
              rw [show (range (H + 1)).filter (fun p => p ≠ 0) = (range (H + 1)).erase 0 by
                ext p; simp [and_comm]]
              simp
      exact_mod_cast this
    have : (T1.card : ℝ) * β ^ K ≤ H * β ^ K := mul_le_mul_of_nonneg_right h2 (by positivity)
    linarith
  have hT2card : (T2.card : ℝ) ≤ A * Real.log 2 * H / Real.log H := by
    have h := card_big_primes_le P A H H (by linarith) (fun q hq => (hP q hq).1.pos) hprod
    refine le_trans ?_ h
    have hsub2 : T2 ⊆ P.filter (fun q : ℕ => (H : ℝ) < (q : ℝ)) := by
      intro q hq
      have hq1 : q ∈ Pt := (mem_filter.1 hq).1
      have hq2 : ¬ q ≤ H := (mem_filter.1 hq).2
      refine mem_filter.2 ⟨(mem_filter.1 hq1).1, ?_⟩
      have : H < q := by omega
      exact_mod_cast this
    exact_mod_cast card_le_card hsub2
  -- Step 6: combine
  have hG : 0.6 * Real.log (3 * Q) ^ (-C₀) * ((H : ℝ) - Q) ^ K ≤ Gbox.card := by
    have hprop := head_proportion h5 hC₀ hK4 Q hQ Ph (fun q hq => ⟨(hP q (mem_filter.1 hq).1).1,
      (hP q (mem_filter.1 hq).1).2, (mem_filter.1 hq).2⟩) r
    have hcount := card_head_ge K H L hLpos Ph r hLdvd
    rw [← completeAvoid_eq] at hcount
    have hτ0 : 0 ≤ Real.log (3 * Q) ^ (-C₀) := by
      apply Real.rpow_nonneg; apply Real.log_nonneg
      have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
      linarith
    have hHL : (H : ℝ) - Q ≤ L * ((H / L : ℕ) : ℝ) := by
      have h1 : H < L * (H / L) + L := by
        have := Nat.lt_div_mul_add (a := H) hLpos; rw [mul_comm] at this; exact this
      have h2 : (H : ℝ) < L * ((H / L : ℕ) : ℝ) + L := by exact_mod_cast h1
      have h3 : (L : ℝ) ≤ Q := by exact_mod_cast hLleQ
      linarith
    have hHQ : (0 : ℝ) ≤ (H : ℝ) - Q := by
      have : (Q : ℝ) ≤ H := by exact_mod_cast hQH
      linarith
    calc 0.6 * Real.log (3 * Q) ^ (-C₀) * ((H : ℝ) - Q) ^ K
        ≤ 0.6 * Real.log (3 * Q) ^ (-C₀) * ((L : ℝ) * ((H / L : ℕ) : ℝ)) ^ K := by
          apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hHQ hHL K) (by positivity)
      _ = (0.6 * Real.log (3 * Q) ^ (-C₀) * (L : ℝ) ^ K) * ((H / L : ℕ) : ℝ) ^ K := by
          rw [mul_pow]; ring
      _ ≤ (completeAvoid K L Ph r : ℝ) * ((H / L : ℕ) : ℝ) ^ K :=
          mul_le_mul_of_nonneg_right hprop (by positivity)
      _ ≤ Gbox.card := by exact_mod_cast hcount
  have hS1 : ∑ q ∈ T1, ((Gbox.filter (hit q r)).card : ℝ) ≤ (Gbox.card : ℝ) * (Msum + H * β ^ K) := by
    calc _ ≤ ∑ q ∈ T1, (Gbox.card : ℝ) * (1 / q + β ^ K) := sum_le_sum hT1bound
      _ = (Gbox.card : ℝ) * ∑ q ∈ T1, (1 / (q : ℝ) + β ^ K) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hT1sum (by positivity)
  have hS2 : ∑ q ∈ T2, ((Gbox.filter (hit q r)).card : ℝ)
      ≤ (H : ℝ) ^ K * (A * Real.log 2 * H / Real.log H) *
          (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)))) := by
    calc _ ≤ ∑ q ∈ T2, (H : ℝ) ^ K * (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ)))) :=
          sum_le_sum hT2bound
      _ = (T2.card : ℝ) * ((H : ℝ) ^ K * (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ))))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (A * Real.log 2 * H / Real.log H) * ((H : ℝ) ^ K * (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ))))) :=
          mul_le_mul_of_nonneg_right hT2card (by positivity)
      _ = _ := by ring
  have hfinal : (Gbox.card : ℝ) * (1 - Msum - H * β ^ K)
      - (H : ℝ) ^ K * (A * Real.log 2 * H / Real.log H) *
          (1 / H + 2 ^ K * (1 / H + Cp * ((H : ℝ) ^ (1 - ε')) ^ (-(4 : ℝ))))
      ≤ ((Gbox.filter (fun a => ∀ q ∈ Pt, ¬ hit q r a)).card : ℝ) := by
    have := hunion
    rw [hsumsplit] at this
    nlinarith [hS1, hS2]
  have hmono : 0.6 * Real.log (3 * Q) ^ (-C₀) * ((H : ℝ) - Q) ^ K * (1 - Msum - H * β ^ K)
      ≤ (Gbox.card : ℝ) * (1 - Msum - H * β ^ K) := mul_le_mul_of_nonneg_right hG hpos
  linarith

end E3
