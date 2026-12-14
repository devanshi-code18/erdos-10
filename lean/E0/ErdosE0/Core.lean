import ErdosE0.Layers

/-!
# Theorem 9.4: the distorted law and the reduction to leak bounds

The kernel: block `0` is conditioned on `G₀` (no forbidden congruence at the primes with `Q`-smooth
order); block `j ≥ 1` uses the paper's distortion rule with `δ_j = q_j^{-1/4}` for the bad event
"some dense prime of layer `j` is hit". `core_avoid`: if the layer leaks plus the sparse
probabilities sum to `< 1`, some point of the sample space avoids every forbidden congruence.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable (P Pc : Finset ℕ) (Q K : ℕ) (r : ℕ → ℕ) [NeZero (bigM P)]

/-- Dense prime: `p < d(p)^10`. -/
def Dense (p : ℕ) : Prop := (p : ℝ) < (ordTwo p : ℝ) ^ 10

noncomputable def smoothSet : Finset ℕ := Pc.filter (fun p => Smooth Q (ordTwo p))
noncomputable def layer (j : ℕ) : Finset ℕ :=
  Pc.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p) ∧ topBlock P Q p = j)
noncomputable def sparseSet : Finset ℕ := Pc.filter (fun p => ¬ Dense p ∧ ¬ Smooth Q (ordTwo p))

/-- The good set of block `0`. -/
noncomputable def G0 : Finset (Fin K → ZMod (bigM P)) :=
  (S P Q K 0).filter (fun v => ∀ p ∈ smoothSet Pc Q, ¬ Ev r p
    (Fin.snoc (Fin.elim0 : Fin 0 → Fin K → ZMod (bigM P)) v : Fin 1 → Fin K → ZMod (bigM P)))

/-- The bad event of layer `j`. -/
def bad (j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) (v : Fin K → ZMod (bigM P)) : Prop :=
  ∃ p ∈ layer P Pc Q j, Ev r p (Fin.snoc h v : Fin (j + 1) → Fin K → ZMod (bigM P))

/-- `δ_j = q_j^{-1/4}`. -/
noncomputable def δ (j : ℕ) : ℝ := if 1 ≤ j ∧ j ≤ nb P Q then (qOf P Q j : ℝ) ^ (-(1 / 4 : ℝ)) else 1 / 2

/-- The kernel of the distorted law. -/
noncomputable def κ (j : ℕ) (h : Fin j → Fin K → ZMod (bigM P)) (v : Fin K → ZMod (bigM P)) : ℝ :=
  if j = 0 then (if v ∈ G0 P Pc Q K r then ((S P Q K 0).card : ℝ) / (G0 P Pc Q K r).card else 0)
  else layerKernel (S P Q K) j (bad P Pc Q K r j) (δ P Q j) h v

variable {P Pc Q K r}

theorem δ_pos_lt (hQ : 16 ≤ Q) (j : ℕ) : 0 < δ P Q j ∧ δ P Q j ≤ 1 / 2 := by
  unfold δ
  split_ifs with h
  · have hq := qOf_mem (P := P) (Q := Q) h.1 h.2
    have hQq : (16 : ℝ) < qOf P Q j := by exact_mod_cast lt_of_le_of_lt hQ (mem_large.1 hq).2.2.2
    refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
    rw [Real.rpow_neg (by linarith), show (1 / 2 : ℝ) = (16 ^ (1 / 4 : ℝ))⁻¹ by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num]
    exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hQq.le (by norm_num))
  · norm_num

theorem isKernel (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty) : IsKernel (S P Q K) (κ P Pc Q K r) where
  nonneg := by
    intro j h _ v _
    unfold κ
    split_ifs
    · positivity
    · exact le_rfl
    · obtain ⟨h0, h1⟩ := δ_pos_lt (P := P) hQ j
      exact layerKernel_nonneg _ j _ h0 (by linarith) h v
  avg := by
    intro j h _
    unfold κ
    split_ifs with hj
    · subst hj
      rw [← Finset.sum_filter_add_sum_filter_not (S P Q K 0) (· ∈ G0 P Pc Q K r)]
      rw [Finset.sum_congr rfl (g := fun _ => ((S P Q K 0).card : ℝ) / (G0 P Pc Q K r).card)
          (fun v hv => if_pos (Finset.mem_filter.1 hv).2),
        Finset.sum_congr rfl (g := fun _ => (0 : ℝ)) (fun v hv => if_neg (Finset.mem_filter.1 hv).2),
        Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hfe : (S P Q K 0).filter (· ∈ G0 P Pc Q K r) = G0 P Pc Q K r := by
        ext v; simp only [Finset.mem_filter]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨(Finset.mem_filter.1 h).1, h⟩
      rw [hfe]
      have : (0 : ℝ) < (G0 P Pc Q K r).card := by exact_mod_cast hG.card_pos
      field_simp
    · obtain ⟨h0, h1⟩ := δ_pos_lt (P := P) hQ j
      haveI : NeZero (bigM P) := inferInstance
      exact layerKernel_avg _ j _ h0 (by linarith) (S_nonempty j) h

end Erdos10.E0.Avoid

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

variable {P Pc : Finset ℕ} {Q K : ℕ} {r : ℕ → ℕ} [NeZero (bigM P)]

/-- Lift with a decided inequality. -/
noncomputable def liftD {V : Type*} {m n : ℕ} (g : (Fin m → V) → ℝ) : (Fin n → V) → ℝ :=
  if h : m ≤ n then lift h g else fun _ => 0

/-- Indicator of the bad event of layer `j`, on histories of length `j + 1`. -/
noncomputable def badInd (P Pc : Finset ℕ) (Q K : ℕ) (r : ℕ → ℕ) [NeZero (bigM P)] (j : ℕ) :
    (Fin (j + 1) → Fin K → ZMod (bigM P)) → ℝ :=
  fun ω => if bad P Pc Q K r j (Fin.init ω) (ω (Fin.last j)) then 1 else 0

theorem restrict_one {V : Type*} {n : ℕ} (h : 1 ≤ n) (ω : Fin n → V) :
    (fun i : Fin 1 => ω (Fin.castLE h i)) =
      (Fin.snoc (Fin.elim0 : Fin 0 → V) (ω ⟨0, by omega⟩) : Fin 1 → V) := by
  funext i
  have hi : i = Fin.last 0 := Subsingleton.elim _ _
  subst hi
  rw [Fin.snoc_last]
  rfl

theorem restrict_succ {V : Type*} {n j : ℕ} (h : j + 1 ≤ n) (ω : Fin n → V) :
    (fun i : Fin (j + 1) => ω (Fin.castLE h i)) =
      (Fin.snoc (fun i : Fin j => ω (Fin.castLE (by omega) i)) (ω ⟨j, by omega⟩) :
        Fin (j + 1) → V) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · rw [Fin.snoc_last]; rfl
  · rw [Fin.snoc_castSucc]; rfl

/-- **Reduction**: leaks `< 1` give a good point. -/
theorem core_avoid (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    (hlt : ∑ j ∈ Finset.Icc 1 (nb P Q),
        Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (liftD (badInd P Pc Q K r j)) +
      ∑ p ∈ sparseSet Pc Q, Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (fun ω => if Ev r p ω then 1 else 0)
        < 1) :
    ∃ ω ∈ Ω (S P Q K) (nb P Q + 1), ∀ p ∈ Pc, ¬ Ev r p ω := by
  set N := nb P Q + 1
  have hκ := isKernel (r := r) (Pc := Pc) hQ hG
  have hS : ∀ j, (S P Q K j).Nonempty := fun j => S_nonempty j
  set g0 : (Fin 1 → Fin K → ZMod (bigM P)) → ℝ := fun ω => if ω 0 ∈ G0 P Pc Q K r then 0 else 1
  have h1N : 1 ≤ N := by omega
  -- block 0 never leaves G₀
  have hI0 : Enu (S P Q K) (κ P Pc Q K r) N (lift h1N g0) = 0 := by
    rw [Enu_lift hκ hS g0 N h1N]
    unfold Enu
    apply Finset.sum_eq_zero
    intro ω _
    rw [← Fin.snoc_init_self ω]
    simp only [g0]
    split_ifs with hmem
    · rw [mul_zero]
    · rw [nu_snoc]
      have : κ P Pc Q K r 0 (Fin.init ω) (ω (Fin.last 0)) = 0 := by
        unfold κ
        rw [if_pos rfl, if_neg]
        have h0 : (Fin.snoc (Fin.init ω) (ω (Fin.last 0)) : Fin 1 → _) 0 = ω (Fin.last 0) := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        rw [h0] at hmem; exact hmem
      rw [this]; simp
  -- pointwise domination of the complement
  have hpt : ∀ ω ∈ Ω (S P Q K) N, (if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) ≤
      lift h1N g0 ω + (∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω +
        ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0)) := by
    intro ω hω
    have hnn1 : 0 ≤ lift h1N g0 ω := by simp only [lift, g0]; split_ifs <;> norm_num
    have hnn2 : 0 ≤ ∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω :=
      Finset.sum_nonneg fun j _ => by
        unfold liftD badInd; split_ifs <;> simp [lift] <;> split_ifs <;> norm_num
    have hnn3 : 0 ≤ ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
    split_ifs with hgood
    · linarith
    push_neg at hgood
    obtain ⟨p, hpPc, hEv⟩ := hgood
    have hpP := hPc hpPc
    haveI : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hp2 := (hP p hpP).2
    by_cases hsm : Smooth Q (ordTwo p)
    · -- block 0 is bad
      have ht0 : topBlock P Q p = 0 := (topBlock_eq_zero_iff hP hpP).2 hsm
      have hEv1 := (Ev_castLE hP hp2 hpP r N h1N (fun j hj1 _ => misses_above hP hpP (by omega)) ω hω).1 hEv
      rw [restrict_one h1N ω] at hEv1
      have : lift h1N g0 ω = 1 := by
        simp only [lift, g0]
        rw [if_neg]
        intro hmem
        have hmem' : ω ⟨0, by omega⟩ ∈ G0 P Pc Q K r := by
          have e : (fun i : Fin 1 => ω (Fin.castLE h1N i)) 0 = ω ⟨0, by omega⟩ := rfl
          rw [← e]; exact hmem
        exact (Finset.mem_filter.1 hmem').2 p (Finset.mem_filter.2 ⟨hpPc, hsm⟩) hEv1
      linarith
    · by_cases hd : Dense p
      · set j := topBlock P Q p
        have hj1 : 1 ≤ j := by
          have := (topBlock_eq_zero_iff (Q := Q) hP hpP).not.2 hsm; omega
        have hjn : j ≤ nb P Q := topBlock_le_nb hP hpP
        have hjN : j + 1 ≤ N := by omega
        have hEvj := (Ev_castLE hP hp2 hpP r N hjN (fun i hi1 _ => misses_above hP hpP (by omega)) ω hω).1 hEv
        rw [restrict_succ hjN ω] at hEvj
        have hbad : liftD (badInd P Pc Q K r j) ω = 1 := by
          unfold liftD
          rw [dif_pos hjN]
          simp only [lift, badInd]
          rw [if_pos]
          refine ⟨p, Finset.mem_filter.2 ⟨hpPc, hd, hsm, rfl⟩, ?_⟩
          have e1 : Fin.init (fun i : Fin (j + 1) => ω (Fin.castLE hjN i)) =
              fun i : Fin j => ω (Fin.castLE (by omega) i) := by funext i; rfl
          rw [e1]
          exact hEvj
        have : liftD (badInd P Pc Q K r j) ω ≤ ∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω :=
          Finset.single_le_sum (f := fun j => liftD (badInd P Pc Q K r j) ω)
            (fun j _ => by unfold liftD badInd; split_ifs <;> simp [lift] <;> split_ifs <;> norm_num)
            (Finset.mem_Icc.2 ⟨hj1, hjn⟩)
        linarith
      · have : (if Ev r p ω then (1 : ℝ) else 0) ≤ ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun p => if Ev r p ω then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨hpPc, hd, hsm⟩)
        rw [if_pos hEv] at this
        linarith
  -- integrate
  have hcomp : Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) < 1 := by
    refine lt_of_le_of_lt (Enu_mono hκ N hpt) ?_
    rw [Enu_add, hI0, zero_add, Enu_add, Enu_sum, Enu_sum]
    exact hlt
  have htot : Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (1 : ℝ) else 0) +
      Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) = 1 := by
    rw [← Enu_add]
    calc Enu (S P Q K) (κ P Pc Q K r) N (fun ω => (if ∀ p ∈ Pc, ¬ Ev r p ω then (1 : ℝ) else 0) +
          (if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1))
        = Enu (S P Q K) (κ P Pc Q K r) N (fun _ => (1 : ℝ)) := by
          apply Enu_congr; intro ω _; split_ifs <;> norm_num
      _ = 1 := Enu_const hκ hS N 1
  exact exists_of_Enu_pos (fun ω => ∀ p ∈ Pc, ¬ Ev r p ω) (by linarith)

/-- **Reduction, quantitative**: `ν(G) ≥ 1 − (leaks)`. -/
theorem core_nuG (hP : OddPrimes P) (hPc : Pc ⊆ P) (hQ : 16 ≤ Q) (hG : (G0 P Pc Q K r).Nonempty)
    :
    1 - (∑ j ∈ Finset.Icc 1 (nb P Q),
        Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (liftD (badInd P Pc Q K r j)) +
      ∑ p ∈ sparseSet Pc Q, Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (fun ω => if Ev r p ω then 1 else 0)) ≤
      Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (1 : ℝ) else 0) := by
  set N := nb P Q + 1
  have hκ := isKernel (r := r) (Pc := Pc) hQ hG
  have hS : ∀ j, (S P Q K j).Nonempty := fun j => S_nonempty j
  set g0 : (Fin 1 → Fin K → ZMod (bigM P)) → ℝ := fun ω => if ω 0 ∈ G0 P Pc Q K r then 0 else 1
  have h1N : 1 ≤ N := by omega
  -- block 0 never leaves G₀
  have hI0 : Enu (S P Q K) (κ P Pc Q K r) N (lift h1N g0) = 0 := by
    rw [Enu_lift hκ hS g0 N h1N]
    unfold Enu
    apply Finset.sum_eq_zero
    intro ω _
    rw [← Fin.snoc_init_self ω]
    simp only [g0]
    split_ifs with hmem
    · rw [mul_zero]
    · rw [nu_snoc]
      have : κ P Pc Q K r 0 (Fin.init ω) (ω (Fin.last 0)) = 0 := by
        unfold κ
        rw [if_pos rfl, if_neg]
        have h0 : (Fin.snoc (Fin.init ω) (ω (Fin.last 0)) : Fin 1 → _) 0 = ω (Fin.last 0) := by
          rw [show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]
        rw [h0] at hmem; exact hmem
      rw [this]; simp
  -- pointwise domination of the complement
  have hpt : ∀ ω ∈ Ω (S P Q K) N, (if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) ≤
      lift h1N g0 ω + (∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω +
        ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0)) := by
    intro ω hω
    have hnn1 : 0 ≤ lift h1N g0 ω := by simp only [lift, g0]; split_ifs <;> norm_num
    have hnn2 : 0 ≤ ∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω :=
      Finset.sum_nonneg fun j _ => by
        unfold liftD badInd; split_ifs <;> simp [lift] <;> split_ifs <;> norm_num
    have hnn3 : 0 ≤ ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0) :=
      Finset.sum_nonneg fun p _ => by split_ifs <;> norm_num
    split_ifs with hgood
    · linarith
    push_neg at hgood
    obtain ⟨p, hpPc, hEv⟩ := hgood
    have hpP := hPc hpPc
    haveI : Fact p.Prime := ⟨(hP p hpP).1⟩
    have hp2 := (hP p hpP).2
    by_cases hsm : Smooth Q (ordTwo p)
    · -- block 0 is bad
      have ht0 : topBlock P Q p = 0 := (topBlock_eq_zero_iff hP hpP).2 hsm
      have hEv1 := (Ev_castLE hP hp2 hpP r N h1N (fun j hj1 _ => misses_above hP hpP (by omega)) ω hω).1 hEv
      rw [restrict_one h1N ω] at hEv1
      have : lift h1N g0 ω = 1 := by
        simp only [lift, g0]
        rw [if_neg]
        intro hmem
        have hmem' : ω ⟨0, by omega⟩ ∈ G0 P Pc Q K r := by
          have e : (fun i : Fin 1 => ω (Fin.castLE h1N i)) 0 = ω ⟨0, by omega⟩ := rfl
          rw [← e]; exact hmem
        exact (Finset.mem_filter.1 hmem').2 p (Finset.mem_filter.2 ⟨hpPc, hsm⟩) hEv1
      linarith
    · by_cases hd : Dense p
      · set j := topBlock P Q p
        have hj1 : 1 ≤ j := by
          have := (topBlock_eq_zero_iff (Q := Q) hP hpP).not.2 hsm; omega
        have hjn : j ≤ nb P Q := topBlock_le_nb hP hpP
        have hjN : j + 1 ≤ N := by omega
        have hEvj := (Ev_castLE hP hp2 hpP r N hjN (fun i hi1 _ => misses_above hP hpP (by omega)) ω hω).1 hEv
        rw [restrict_succ hjN ω] at hEvj
        have hbad : liftD (badInd P Pc Q K r j) ω = 1 := by
          unfold liftD
          rw [dif_pos hjN]
          simp only [lift, badInd]
          rw [if_pos]
          refine ⟨p, Finset.mem_filter.2 ⟨hpPc, hd, hsm, rfl⟩, ?_⟩
          have e1 : Fin.init (fun i : Fin (j + 1) => ω (Fin.castLE hjN i)) =
              fun i : Fin j => ω (Fin.castLE (by omega) i) := by funext i; rfl
          rw [e1]
          exact hEvj
        have : liftD (badInd P Pc Q K r j) ω ≤ ∑ j ∈ Finset.Icc 1 (nb P Q), liftD (badInd P Pc Q K r j) ω :=
          Finset.single_le_sum (f := fun j => liftD (badInd P Pc Q K r j) ω)
            (fun j _ => by unfold liftD badInd; split_ifs <;> simp [lift] <;> split_ifs <;> norm_num)
            (Finset.mem_Icc.2 ⟨hj1, hjn⟩)
        linarith
      · have : (if Ev r p ω then (1 : ℝ) else 0) ≤ ∑ p ∈ sparseSet Pc Q, (if Ev r p ω then (1 : ℝ) else 0) :=
          Finset.single_le_sum (f := fun p => if Ev r p ω then (1 : ℝ) else 0)
            (fun p _ => by split_ifs <;> norm_num) (Finset.mem_filter.2 ⟨hpPc, hd, hsm⟩)
        rw [if_pos hEv] at this
        linarith
  -- integrate
  have hcomp : Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) ≤
      ∑ j ∈ Finset.Icc 1 (nb P Q),
        Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (liftD (badInd P Pc Q K r j)) +
      ∑ p ∈ sparseSet Pc Q, Enu (S P Q K) (κ P Pc Q K r) (nb P Q + 1) (fun ω => if Ev r p ω then 1 else 0) := by
    refine le_trans (Enu_mono hκ N hpt) ?_
    rw [Enu_add, hI0, zero_add, Enu_add, Enu_sum, Enu_sum]
  have htot : Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (1 : ℝ) else 0) +
      Enu (S P Q K) (κ P Pc Q K r) N (fun ω => if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1) = 1 := by
    rw [← Enu_add]
    calc Enu (S P Q K) (κ P Pc Q K r) N (fun ω => (if ∀ p ∈ Pc, ¬ Ev r p ω then (1 : ℝ) else 0) +
          (if ∀ p ∈ Pc, ¬ Ev r p ω then (0 : ℝ) else 1))
        = Enu (S P Q K) (κ P Pc Q K r) N (fun _ => (1 : ℝ)) := by
          apply Enu_congr; intro ω _; split_ifs <;> norm_num
      _ = 1 := Enu_const hκ hS N 1
  linarith

end Erdos10.E0.Avoid
