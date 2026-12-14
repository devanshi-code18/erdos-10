import E5.CarryMarkovWords

/-!
# Stationarity of the input and pair-plus-carry chains, and their mean rewards

From the sparse predecessor equations of a `BinarySource`:
* `inChain_stationary`, `jChain_stationary`;
* `statMean_surp`: the stationary mean surprisal is `entropy / G`;
* `statMean_out`: the stationary mean output bit is `outputRate`;
* `in_atom`, `j_atom`: `d` zero steps reset the chain (common atom).
-/

namespace E5.Carry.Markov

open Finset Real

noncomputable section

variable {d : ℕ}

/-! ### The predecessor bijection -/

lemma two_pow_eq (hd : 0 < d) : 2 ^ d = 2 * 2 ^ (d - 1) := by
  rw [← pow_succ']; congr 1; omega

lemma pred_lt (hd : 0 < d) {t k : ℕ} (ht : t < 2 ^ d) (hk : k < 2) : predecessor d t k < 2 ^ d := by
  unfold predecessor
  rw [two_pow_eq hd] at ht ⊢
  interval_cases k <;> omega

lemma nextReg_pred (hd : 0 < d) {t k : ℕ} (ht : t < 2 ^ d) (hk : k < 2) :
    nextReg d (predecessor d t k) (t % 2) = t := by
  unfold nextReg predecessor
  have hD := two_pow_eq hd
  have h2 : 2 * (t / 2) + t % 2 = t := by omega
  interval_cases k
  · rw [show 2 * (t / 2 + 0 * 2 ^ (d - 1)) + t % 2 = t by omega]; exact Nat.mod_eq_of_lt ht
  · rw [show 2 * (t / 2 + 1 * 2 ^ (d - 1)) + t % 2 = t + 2 ^ d by omega, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt ht

lemma pred_div (hd : 0 < d) {t k : ℕ} (ht : t < 2 ^ d) : predecessor d t k / 2 ^ (d - 1) = k := by
  unfold predecessor
  have hD := two_pow_eq hd
  have hpos : 0 < 2 ^ (d - 1) := by positivity
  rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt (by omega), zero_add]

lemma nextReg_eq (hd : 0 < d) {s x : ℕ} (hs : s < 2 ^ d) (hx : x < 2) :
    nextReg d s x = 2 * (s % 2 ^ (d - 1)) + x := by
  unfold nextReg
  have hD := two_pow_eq hd
  have hm : s % 2 ^ (d - 1) < 2 ^ (d - 1) := Nat.mod_lt _ (by positivity)
  have e : 2 * s + x = (2 * (s % 2 ^ (d - 1)) + x) + 2 ^ d * (s / 2 ^ (d - 1)) := by
    have := Nat.mod_add_div s (2 ^ (d - 1)); rw [hD]; nlinarith
  rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma pred_nextReg (hd : 0 < d) {s x : ℕ} (hs : s < 2 ^ d) (hx : x < 2) :
    predecessor d (nextReg d s x) (s / 2 ^ (d - 1)) = s := by
  rw [nextReg_eq hd hs hx]
  unfold predecessor
  rw [show (2 * (s % 2 ^ (d - 1)) + x) / 2 = s % 2 ^ (d - 1) by omega]
  exact Nat.mod_add_div' s _

lemma nextReg_mod_two (hd : 0 < d) {s x : ℕ} (hs : s < 2 ^ d) (hx : x < 2) : nextReg d s x % 2 = x := by
  rw [nextReg_eq hd hs hx]; omega

lemma div_lt_two (hd : 0 < d) {s : ℕ} (hs : s < 2 ^ d) : s / 2 ^ (d - 1) < 2 := by
  rw [Nat.div_lt_iff_lt_mul (by positivity)]; have := two_pow_eq hd; omega

theorem sum_pred_bij (hd : 0 < d) (H : ℕ → ℕ → ℕ → ℝ) :
    ∑ t ∈ range (2 ^ d), ∑ k ∈ range 2, H (predecessor d t k) (t % 2) t =
      ∑ s ∈ range (2 ^ d), ∑ x ∈ range 2, H s x (nextReg d s x) := by
  rw [← Finset.sum_product' (f := fun t k => H (predecessor d t k) (t % 2) t),
    ← Finset.sum_product' (f := fun s x => H s x (nextReg d s x))]
  refine Finset.sum_nbij' (fun p => (predecessor d p.1 p.2, p.1 % 2))
    (fun q => (nextReg d q.1 q.2, q.1 / 2 ^ (d - 1))) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
    exact ⟨pred_lt hd hp.1 hp.2, Nat.mod_lt _ (by norm_num)⟩
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq ⊢
    exact ⟨nextReg_lt d _ _, div_lt_two hd hq.1⟩
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    exact Prod.ext (nextReg_pred hd hp.1 hp.2) (pred_div hd hp.1)
  · intro q hq
    simp only [Finset.mem_product, Finset.mem_range] at hq
    exact Prod.ext (pred_nextReg hd hq.1 hq.2) (nextReg_mod_two hd hq.1 hq.2)
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    simp only
    rw [nextReg_pred hd hp.1 hp.2]

theorem sum_pred_bij2 (hd : 0 < d) (H : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ range (2 ^ d), ∑ j ∈ range (2 ^ d), ∑ k ∈ range 2, ∑ l ∈ range 2,
        H (predecessor d i k) (i % 2) i (predecessor d j l) (j % 2) j =
      ∑ s ∈ range (2 ^ d), ∑ s' ∈ range (2 ^ d), ∑ x ∈ range 2, ∑ y ∈ range 2,
        H s x (nextReg d s x) s' y (nextReg d s' y) := by
  have e1 : ∀ i, ∑ j ∈ range (2 ^ d), ∑ k ∈ range 2, ∑ l ∈ range 2,
      H (predecessor d i k) (i % 2) i (predecessor d j l) (j % 2) j =
      ∑ k ∈ range 2, ∑ j ∈ range (2 ^ d), ∑ l ∈ range 2,
      H (predecessor d i k) (i % 2) i (predecessor d j l) (j % 2) j := fun i => Finset.sum_comm
  simp_rw [e1]
  rw [sum_pred_bij hd (fun s x t => ∑ j ∈ range (2 ^ d), ∑ l ∈ range 2,
    H s x t (predecessor d j l) (j % 2) j)]
  refine Finset.sum_congr rfl fun s _ => ?_
  have e2 : ∀ x, ∑ j ∈ range (2 ^ d), ∑ l ∈ range 2,
      H s x (nextReg d s x) (predecessor d j l) (j % 2) j =
      ∑ s' ∈ range (2 ^ d), ∑ y ∈ range 2, H s x (nextReg d s x) s' y (nextReg d s' y) :=
    fun x => sum_pred_bij hd (fun s' y t' => H s x (nextReg d s x) s' y t')
  simp_rw [e2]
  exact Finset.sum_comm

/-! ### Sums over finite index types -/

lemma sum_fin_range (A : ℕ) (G : ℕ → ℝ) : ∑ i : Fin A, G i = ∑ i ∈ range A, G i :=
  Fin.sum_univ_eq_sum_range G A

lemma sum_fin3 (A B C : ℕ) (G : ℕ → ℕ → ℕ → ℝ) :
    ∑ q : Fin A × Fin B × Fin C, G q.1 q.2.1 q.2.2 =
      ∑ i ∈ range A, ∑ j ∈ range B, ∑ c ∈ range C, G i j c := by
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [← sum_fin_range A (fun i => ∑ j ∈ range B, ∑ c ∈ range C, G i j c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_fin_range B (fun j => ∑ c ∈ range C, G i j c)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact sum_fin_range C (fun c => G i j c)

lemma sum_fin2 (G : ℕ → ℕ → ℝ) :
    ∑ ℓ : Fin 2 × Fin 2, G ℓ.1 ℓ.2 = ∑ x ∈ range 2, ∑ y ∈ range 2, G x y := by
  rw [Fintype.sum_prod_type, ← sum_fin_range 2 (fun x => ∑ y ∈ range 2, G x y)]
  refine Finset.sum_congr rfl fun x _ => ?_
  exact sum_fin_range 2 (fun y => G x y)

/-! ### The input chain -/

/-- the stationary law of registers -/
def piIn (S : BinarySource d) (s : Fin (2 ^ d)) : ℝ := S.stateMass s

/-- extension of a function on registers -/
def ext1 (f : Fin (2 ^ d) → ℝ) (n : ℕ) : ℝ := if h : n < 2 ^ d then f ⟨n, h⟩ else 0

lemma ext1_val (f : Fin (2 ^ d) → ℝ) (s : Fin (2 ^ d)) : ext1 f s = f s := by
  unfold ext1; rw [dif_pos s.2]

theorem inChain_stationary (S : BinarySource d) : (inChain S).Stationary (piIn S) := by
  refine ⟨fun s => S.state_nonneg s (Finset.mem_range.2 s.2), ?_, ?_⟩
  · unfold piIn; rw [sum_fin_range (2 ^ d) S.stateMass]; exact S.state_total
  · intro f
    have hd := S.depth_pos
    have L : ∑ s, piIn S s * ∑ x, (inChain S).p s x * f ((inChain S).next s x) =
        ∑ s ∈ range (2 ^ d), ∑ x ∈ range 2,
          S.stateMass s * emit S.probOne s x * ext1 f (nextReg d s x) := by
      rw [← sum_fin_range (2 ^ d) (fun s => ∑ x ∈ range 2,
        S.stateMass s * emit S.probOne s x * ext1 f (nextReg d s x))]
      refine Finset.sum_congr rfl fun s _ => ?_
      try dsimp only
      rw [← sum_fin_range 2 (fun x => S.stateMass s * emit S.probOne s x * ext1 f (nextReg d s x)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have : f ((inChain S).next s x) = ext1 f (nextReg d s x) := (ext1_val f _).symm
      rw [this]; unfold piIn; simp only [inChain]; ring
    have R : ∑ s, piIn S s * f s = ∑ t ∈ range (2 ^ d), ∑ k ∈ range 2,
        S.stateMass (predecessor d t k) * emit S.probOne (predecessor d t k) (t % 2) * ext1 f t := by
      rw [← sum_fin_range (2 ^ d) (fun t => ∑ k ∈ range 2,
        S.stateMass (predecessor d t k) * emit S.probOne (predecessor d t k) (t % 2) * ext1 f t)]
      refine Finset.sum_congr rfl fun t _ => ?_
      try dsimp only
      rw [← Finset.sum_mul, S.state_step t (Finset.mem_range.2 t.2), ext1_val]; rfl
    rw [L, R]
    exact (sum_pred_bij hd (fun s x t => S.stateMass s * emit S.probOne s x * ext1 f t)).symm

/-! ### The pair-plus-carry chain -/

/-- the stationary joint law -/
def piJ (S : BinarySource d) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) : ℝ :=
  S.jointMass q.1 q.2.1 q.2.2

/-- extension of a function on joint states -/
def ext3 (f : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2 → ℝ) (i j c : ℕ) : ℝ :=
  if h : i < 2 ^ d ∧ j < 2 ^ d ∧ c < 2 then f (⟨i, h.1⟩, ⟨j, h.2.1⟩, ⟨c, h.2.2⟩) else 0

lemma ext3_val (f : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2 → ℝ) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ext3 f q.1 q.2.1 q.2.2 = f q := by
  unfold ext3; rw [dif_pos ⟨q.1.2, q.2.1.2, q.2.2.2⟩]

/-- the carry sum over the indicator -/
lemma sum_carry_ite (u : ℕ) (hu : u < 2) (X : ℕ → ℝ) :
    ∑ c ∈ range 2, (if u = c then X c else 0) = X u := by
  rw [Finset.sum_ite_eq, if_pos (Finset.mem_range.2 hu)]

theorem joint_main (S : BinarySource d) (F : ℕ → ℕ → ℕ → ℝ) :
    ∑ i ∈ range (2 ^ d), ∑ j ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c *
        ∑ x ∈ range 2, ∑ y ∈ range 2,
          emit S.probOne i x * emit S.probOne j y * F (nextReg d i x) (nextReg d j y) ((x + y + c) / 2) =
      ∑ i ∈ range (2 ^ d), ∑ j ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c * F i j c := by
  have hd := S.depth_pos
  -- expand the right side with the predecessor equations
  have R1 : ∀ i ∈ range (2 ^ d), ∀ j ∈ range (2 ^ d),
      ∑ c ∈ range 2, S.jointMass i j c * F i j c =
        ∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
          S.jointMass (predecessor d i k) (predecessor d j l) b *
            emit S.probOne (predecessor d i k) (i % 2) * emit S.probOne (predecessor d j l) (j % 2) *
            F i j ((i % 2 + j % 2 + b) / 2) := by
    intro i hi j hj
    have e1 : ∀ c ∈ range 2, S.jointMass i j c * F i j c =
        ∑ k ∈ range 2, ∑ l ∈ range 2, ∑ b ∈ range 2,
          if incomingCarry i j b = c then
            S.jointMass (predecessor d i k) (predecessor d j l) b *
              emit S.probOne (predecessor d i k) (i % 2) * emit S.probOne (predecessor d j l) (j % 2) *
              F i j c else 0 := by
      intro c hc
      rw [← S.joint_step i hi j hj c hc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> ring
    rw [Finset.sum_congr rfl e1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hu : incomingCarry i j b < 2 := by
      unfold incomingCarry; have := Finset.mem_range.1 ‹b ∈ range 2›; omega
    rw [sum_carry_ite _ hu (fun c => S.jointMass (predecessor d i k) (predecessor d j l) b *
      emit S.probOne (predecessor d i k) (i % 2) * emit S.probOne (predecessor d j l) (j % 2) * F i j c)]
    rfl
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => R1 i hi j hj]
  rw [sum_pred_bij2 hd (fun s x t s' y t' => ∑ b ∈ range 2,
    S.jointMass s s' b * emit S.probOne s x * emit S.probOne s' y * F t t' ((x + y + b) / 2))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

theorem jChain_stationary (S : BinarySource d) : (jChain S).Stationary (piJ S) := by
  have hd := S.depth_pos
  refine ⟨fun q => S.joint_nonneg _ (Finset.mem_range.2 q.1.2) _ (Finset.mem_range.2 q.2.1.2) _
    (Finset.mem_range.2 q.2.2.2), ?_, ?_⟩
  · unfold piJ
    rw [sum_fin3 (2 ^ d) (2 ^ d) 2 S.jointMass]
    have h2 : ∀ i ∈ range (2 ^ d), ∀ j ∈ range (2 ^ d),
        ∑ c ∈ range 2, S.jointMass i j c = S.stateMass i * S.stateMass j := by
      intro i hi j hj
      rw [Finset.sum_range_succ, Finset.sum_range_one]; exact S.joint_marginal i hi j hj
    rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h2 i hi j hj]
    simp_rw [← Finset.mul_sum, S.state_total, mul_one]
    exact S.state_total
  · intro f
    have L : ∑ q, piJ S q * ∑ ℓ, (jChain S).p q ℓ * f ((jChain S).next q ℓ) =
        ∑ i ∈ range (2 ^ d), ∑ j ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c *
          ∑ x ∈ range 2, ∑ y ∈ range 2,
            emit S.probOne i x * emit S.probOne j y *
              ext3 f (nextReg d i x) (nextReg d j y) ((x + y + c) / 2) := by
      rw [← sum_fin3 (2 ^ d) (2 ^ d) 2 (fun i j c => S.jointMass i j c *
          ∑ x ∈ range 2, ∑ y ∈ range 2,
            emit S.probOne i x * emit S.probOne j y *
              ext3 f (nextReg d i x) (nextReg d j y) ((x + y + c) / 2))]
      refine Finset.sum_congr rfl fun q _ => ?_
      try dsimp only
      unfold piJ
      congr 1
      rw [← sum_fin2 (fun x y => emit S.probOne q.1 x * emit S.probOne q.2.1 y *
        ext3 f (nextReg d q.1 x) (nextReg d q.2.1 y) ((x + y + q.2.2) / 2))]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      have := ext3_val f ((jChain S).next q ℓ)
      rw [← this]; rfl
    have R : ∑ q, piJ S q * f q =
        ∑ i ∈ range (2 ^ d), ∑ j ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c * ext3 f i j c := by
      rw [← sum_fin3 (2 ^ d) (2 ^ d) 2 (fun i j c => S.jointMass i j c * ext3 f i j c)]
      refine Finset.sum_congr rfl fun q _ => ?_
      try dsimp only
      rw [ext3_val]; rfl
    rw [L, R]
    exact joint_main S (ext3 f)

/-! ### Mean rewards -/

lemma emit_zero (a : ℕ → ℝ) (s : ℕ) : emit a s 0 = 1 - a s := by simp [emit]
lemma emit_one (a : ℕ → ℝ) (s : ℕ) : emit a s 1 = a s := by simp [emit]

theorem statMean_surp (S : BinarySource d) :
    (inChain S).statMean (surpReward S) (piIn S) = S.entropy / surpScale S := by
  unfold LChain.statMean BinarySource.entropy
  rw [Finset.sum_div, ← sum_fin_range (2 ^ d)
    (fun s => S.stateMass s * Real.binEntropy (S.probOne s) / surpScale S)]
  refine Finset.sum_congr rfl fun s _ => ?_
  try dsimp only
  unfold piIn surpReward
  rw [Fin.sum_univ_two]
  simp only [inChain, Fin.val_zero, Fin.val_one, emit_zero, emit_one]
  rw [Real.binEntropy, Real.log_inv, Real.log_inv]
  ring

lemma sum_emit_val (a : ℕ → ℝ) (s : ℕ) : ∑ x : Fin 2, emit a s x * (x : ℝ) = a s := by
  rw [Fin.sum_univ_two]; simp [emit]

theorem inputRate_eq (S : BinarySource d) :
    S.inputRate = ∑ s : Fin (2 ^ d), piIn S s * S.probOne s := by
  have hd := S.depth_pos
  have h := (inChain_stationary S).2.2 (fun t => ((t.val % 2 : ℕ) : ℝ))
  unfold BinarySource.inputRate
  rw [← sum_fin_range (2 ^ d) (fun s => S.stateMass s * ((s % 2 : ℕ) : ℝ))]
  change ∑ s : Fin (2 ^ d), piIn S s * ((s.val % 2 : ℕ) : ℝ) = _
  rw [← h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [← sum_emit_val S.probOne s]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [inChain]
  rw [nextReg_mod_two hd s.2 x.2]

lemma sum_piJ_left (S : BinarySource d) (G : ℕ → ℝ) :
    ∑ q, piJ S q * G q.1 = ∑ i : Fin (2 ^ d), piIn S i * G i := by
  unfold piJ
  rw [sum_fin3 (2 ^ d) (2 ^ d) 2 (fun i j c => S.jointMass i j c * G i)]
  have hR : ∑ i : Fin (2 ^ d), piIn S i * G i = ∑ i ∈ range (2 ^ d), S.stateMass i * G i :=
    sum_fin_range (2 ^ d) (fun i => S.stateMass i * G i)
  rw [hR]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∀ j ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c * G i = S.stateMass i * S.stateMass j * G i := by
    intro j hj
    rw [← Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_one, S.joint_marginal i hi j hj]
  rw [Finset.sum_congr rfl this]
  have e : ∑ j ∈ range (2 ^ d), S.stateMass i * S.stateMass j * G i =
      S.stateMass i * G i * ∑ j ∈ range (2 ^ d), S.stateMass j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e, S.state_total, mul_one]

lemma sum_piJ_right (S : BinarySource d) (G : ℕ → ℝ) :
    ∑ q, piJ S q * G q.2.1 = ∑ j : Fin (2 ^ d), piIn S j * G j := by
  unfold piJ
  rw [sum_fin3 (2 ^ d) (2 ^ d) 2 (fun i j c => S.jointMass i j c * G j)]
  have hR : ∑ j : Fin (2 ^ d), piIn S j * G j = ∑ j ∈ range (2 ^ d), S.stateMass j * G j :=
    sum_fin_range (2 ^ d) (fun j => S.stateMass j * G j)
  rw [hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : ∀ i ∈ range (2 ^ d), ∑ c ∈ range 2, S.jointMass i j c * G j = S.stateMass i * S.stateMass j * G j := by
    intro i hi
    rw [← Finset.sum_mul, Finset.sum_range_succ, Finset.sum_range_one, S.joint_marginal i hi j hj]
  rw [Finset.sum_congr rfl this]
  have e : ∑ i ∈ range (2 ^ d), S.stateMass i * S.stateMass j * G j =
      S.stateMass j * G j * ∑ i ∈ range (2 ^ d), S.stateMass i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, S.state_total, mul_one]

lemma sum_piJ_carry (S : BinarySource d) : ∑ q, piJ S q * ((q.2.2 : ℕ) : ℝ) = S.carryRate := by
  unfold piJ BinarySource.carryRate
  rw [sum_fin3 (2 ^ d) (2 ^ d) 2 (fun i j c => S.jointMass i j c * ((c : ℕ) : ℝ))]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_range_succ, Finset.sum_range_one]; push_cast; ring

lemma outReward_eq (S : BinarySource d) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) (ℓ : Fin 2 × Fin 2) :
    outReward q ℓ = (ℓ.1 : ℝ) + ℓ.2 + ((q.2.2 : ℕ) : ℝ) - 2 * ((((jChain S).next q ℓ).2.2 : ℕ) : ℝ) := by
  unfold outReward
  have h := Nat.mod_add_div ((ℓ.1 : ℕ) + ℓ.2 + q.2.2) 2
  have e : ((((jChain S).next q ℓ).2.2 : ℕ)) = ((ℓ.1 : ℕ) + ℓ.2 + q.2.2) / 2 := rfl
  rw [e]
  have h' : ((((ℓ.1 : ℕ) + ℓ.2 + q.2.2) % 2 : ℕ) : ℝ) + 2 * ((((ℓ.1 : ℕ) + ℓ.2 + q.2.2) / 2 : ℕ) : ℝ) =
      (ℓ.1 : ℝ) + ℓ.2 + ((q.2.2 : ℕ) : ℝ) := by exact_mod_cast h
  linarith

lemma sum_jp_fst (S : BinarySource d) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ∑ ℓ, (jChain S).p q ℓ * (ℓ.1 : ℝ) = S.probOne q.1 := by
  simp only [jChain]
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin 2, ∑ y : Fin 2, emit S.probOne q.1 x * emit S.probOne q.2.1 y * (x : ℝ) =
      emit S.probOne q.1 x * (x : ℝ) := by
    intro x; rw [← Finset.sum_mul, ← Finset.mul_sum, sum_emit, mul_one]
  rw [Finset.sum_congr rfl fun x _ => this x, sum_emit_val]

lemma sum_jp_snd (S : BinarySource d) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ∑ ℓ, (jChain S).p q ℓ * (ℓ.2 : ℝ) = S.probOne q.2.1 := by
  simp only [jChain]
  rw [Fintype.sum_prod_type]
  have : ∀ x : Fin 2, ∑ y : Fin 2, emit S.probOne q.1 x * emit S.probOne q.2.1 y * (y : ℝ) =
      emit S.probOne q.1 x * S.probOne q.2.1 := by
    intro x
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_emit_val]
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.sum_mul, sum_emit, one_mul]

theorem statMean_out (S : BinarySource d) :
    (jChain S).statMean outReward (piJ S) = S.outputRate := by
  have hst := jChain_stationary S
  unfold LChain.statMean
  have e : ∀ q, ∑ ℓ, (jChain S).p q ℓ * outReward q ℓ =
      S.probOne q.1 + S.probOne q.2.1 + ((q.2.2 : ℕ) : ℝ) -
        2 * ∑ ℓ, (jChain S).p q ℓ * ((((jChain S).next q ℓ).2.2 : ℕ) : ℝ) := by
    intro q
    simp_rw [outReward_eq S q, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [sum_jp_fst, sum_jp_snd, ← Finset.sum_mul, (jChain S).row_sum, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun ℓ _ => by ring
  simp_rw [e, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hc := hst.2.2 (fun q => ((q.2.2 : ℕ) : ℝ))
  have e2 : ∑ q, piJ S q * (2 * ∑ ℓ, (jChain S).p q ℓ * ((((jChain S).next q ℓ).2.2 : ℕ) : ℝ)) =
      2 * ∑ q, piJ S q * ((q.2.2 : ℕ) : ℝ) := by
    rw [← hc, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
  rw [e2, sum_piJ_left S S.probOne, sum_piJ_right S S.probOne, sum_piJ_carry, ← inputRate_eq]
  unfold BinarySource.outputRate; ring

/-! ### Common atoms -/

lemma in_iter_val (S : BinarySource d) (n : ℕ) (s : Fin (2 ^ d)) :
    ((fun s => (inChain S).next s 0)^[n] s).val = (2 ^ n * s.val) % 2 ^ d := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt s.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show nextReg d ((fun s => (inChain S).next s 0)^[n] s).val ((0 : Fin 2) : ℕ) = _
    unfold nextReg
    rw [Fin.val_zero, add_zero, ih, Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']

theorem in_atom (S : BinarySource d) (s : Fin (2 ^ d)) :
    (fun s => (inChain S).next s 0)^[d] s = ⟨0, by positivity⟩ := by
  apply Fin.ext
  rw [in_iter_val]
  simp [Nat.mul_mod_right]

lemma j_iter1 (S : BinarySource d) (n : ℕ) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ((fun q => (jChain S).next q (0, 0))^[n] q).1.val = (2 ^ n * q.1.val) % 2 ^ d := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt q.1.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show nextReg d ((fun q => (jChain S).next q (0, 0))^[n] q).1.val ((0 : Fin 2) : ℕ) = _
    unfold nextReg
    rw [Fin.val_zero, add_zero, ih, Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']

lemma j_iter2 (S : BinarySource d) (n : ℕ) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ((fun q => (jChain S).next q (0, 0))^[n] q).2.1.val = (2 ^ n * q.2.1.val) % 2 ^ d := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt q.2.1.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    show nextReg d ((fun q => (jChain S).next q (0, 0))^[n] q).2.1.val ((0 : Fin 2) : ℕ) = _
    unfold nextReg
    rw [Fin.val_zero, add_zero, ih, Nat.mul_mod_mod, ← mul_assoc, ← pow_succ']

lemma j_iter3 (S : BinarySource d) (m : ℕ) (hm : 1 ≤ m) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    ((fun q => (jChain S).next q (0, 0))^[m] q).2.2.val = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  show (((0 : Fin 2) : ℕ) + ((0 : Fin 2) : ℕ) + ((fun q => (jChain S).next q (0, 0))^[n] q).2.2.val) / 2 = 0
  have := ((fun q => (jChain S).next q (0, 0))^[n] q).2.2.2
  rw [Fin.val_zero]
  omega

theorem j_atom (S : BinarySource d) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2) :
    (fun q => (jChain S).next q (0, 0))^[d] q = (⟨0, by positivity⟩, ⟨0, by positivity⟩, 0) := by
  ext
  · rw [j_iter1]; simp [Nat.mul_mod_right]
  · rw [j_iter2]; simp [Nat.mul_mod_right]
  · rw [j_iter3 S d S.depth_pos]; rfl

lemma emit_ge_exp (S : BinarySource d) (s : Fin (2 ^ d)) (x : Fin 2) :
    Real.exp (-surpScale S) ≤ emit S.probOne s x := by
  have h := surpScale_ge S s x
  have hp := emit_pos S s.2 x
  rw [← Real.exp_log hp]
  apply Real.exp_le_exp.2
  linarith

end

end E5.Carry.Markov
