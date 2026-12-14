import E3.Head

/-!
# Bound (5) at larger budgets, and the head proportion

* `bound5_mono`: (5) at budget `K` implies (5) at every budget `K' ≥ K` with the same `C₀`
  (condition on the extra exponents, which only translate the forbidden residues).
* `count_mod3_le`: `#{c ∈ {0,1}^K : ∑ 2^{c_i} ≡ r (mod 3)} ≤ (2^K + 2)/3`.
-/

namespace E3

open Finset

lemma residue_shift (p s t r : ℕ) (hp : p ≠ 0) :
    (s + t) % p = r % p ↔ s % p = (((r : ZMod p) - t).val) % p := by
  haveI : NeZero p := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff', ZMod.natCast_val,
    ZMod.cast_id', id, Nat.cast_add]
  constructor <;> intro h <;> linear_combination h

/-- Splitting the budget `K + m` as `K` free exponents and `m` conditioned ones. -/
lemma completeAvoid_add (K m L : ℕ) (P : Finset ℕ) (r : ℕ → ℕ) (hP : ∀ p ∈ P, p ≠ 0) :
    completeAvoid (K + m) L P r = ∑ y : Fin m → Fin L,
      completeAvoid K L P (fun p => (((r p : ZMod p) - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p)).val)) := by
  unfold completeAvoid
  set e : (Fin K → Fin L) × (Fin m → Fin L) ≃ (Fin (K + m) → Fin L) :=
    (Equiv.sumArrowEquivProdArrow (Fin K) (Fin m) (Fin L)).symm.trans
      (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)) with he
  have happ : ∀ x y, (∑ i, 2 ^ ((e (x, y)) i : ℕ)) = (∑ i, 2 ^ (x i : ℕ)) + ∑ j, 2 ^ (y j : ℕ) := by
    intro x y
    rw [Fin.sum_univ_add]
    congr 1 <;> refine sum_congr rfl (fun i _ => ?_) <;> simp [he, Equiv.arrowCongr_apply]
  rw [← Finset.card_map e.symm.toEmbedding, Finset.map_filter]
  simp only [Finset.map_univ_equiv]
  rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product_right]
  refine sum_congr rfl (fun y _ => ?_)
  rw [Finset.card_filter]
  refine sum_congr rfl (fun x _ => ?_)
  have hx : e.symm.symm (x, y) = e (x, y) := rfl
  simp only [Function.comp, Equiv.symm_symm]
  congr 1
  apply propext
  rw [happ]
  exact forall₂_congr (fun p hp => not_congr (residue_shift p _ _ _ (hP p hp)))

/-- **(5) at larger budgets** with the same constant. -/
lemma bound5_mono {K K' : ℕ} {C₀ : ℝ} (h : Bound5 K C₀) (hK : K ≤ K') : Bound5 K' C₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hK
  intro Z hZ P r hP
  rw [completeAvoid_add K m (lcmOrd P) P r (fun p hp => (hP p hp).1.ne_zero), Nat.cast_sum]
  have hterm : ∀ y : Fin m → Fin (lcmOrd P), Real.log (3 * Z) ^ (-C₀) * (lcmOrd P : ℝ) ^ K
      ≤ (completeAvoid K (lcmOrd P) P (fun p => (((r p : ZMod p)
          - ((∑ j, 2 ^ (y j : ℕ) : ℕ) : ZMod p)).val)) : ℝ) := fun y => h Z hZ P _ hP
  calc Real.log (3 * Z) ^ (-C₀) * (lcmOrd P : ℝ) ^ (K + m)
      = ∑ _y : Fin m → Fin (lcmOrd P), Real.log (3 * Z) ^ (-C₀) * (lcmOrd P : ℝ) ^ K := by
        rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring
    _ ≤ _ := sum_le_sum (fun y _ => hterm y)

/-! ## Sums of `K` terms from `{1, 2}` modulo 3 -/

/-- `N K r = #{c ∈ {0,1}^K : ∑ 2^{c_i} ≡ r (mod 3)}`. -/
def N3 (K r : ℕ) : ℕ := (Finset.univ.filter (fun c : Fin K → Fin 2 => (∑ i, 2 ^ (c i : ℕ)) % 3 = r)).card

lemma N3_succ (K r : ℕ) (hr : r < 3) : N3 (K + 1) r = N3 K ((r + 2) % 3) + N3 K ((r + 1) % 3) := by
  unfold N3
  rw [← Finset.card_map (Fin.consEquiv (fun _ : Fin (K + 1) => Fin 2)).symm.toEmbedding,
    Finset.map_filter, Finset.map_univ_equiv, ← Finset.univ_product_univ, Finset.card_filter,
    Finset.sum_product, Fin.sum_univ_two, Finset.card_filter, Finset.card_filter]
  congr 1 <;> refine sum_congr rfl (fun c _ => ?_) <;>
    simp only [Function.comp, Equiv.symm_symm, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ] <;> congr 1 <;> apply propext <;> simp only [Fin.val_zero, Fin.val_one] <;> omega

lemma N3_total (K : ℕ) : N3 K 0 + N3 K 1 + N3 K 2 = 2 ^ K := by
  unfold N3
  rw [← Finset.card_union_of_disjoint, ← Finset.card_union_of_disjoint]
  · have : (Finset.univ.filter (fun c : Fin K → Fin 2 => (∑ i, 2 ^ (c i : ℕ)) % 3 = 0) ∪
        Finset.univ.filter (fun c : Fin K → Fin 2 => (∑ i, 2 ^ (c i : ℕ)) % 3 = 1)) ∪
        Finset.univ.filter (fun c : Fin K → Fin 2 => (∑ i, 2 ^ (c i : ℕ)) % 3 = 2) = Finset.univ := by
      ext c; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; omega
    rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  · rw [Finset.disjoint_left]; intro c h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega

lemma N3_bounds (K : ℕ) : ∀ r < 3, 3 * N3 K r ≤ 2 ^ K + 2 ∧ 2 ^ K ≤ 3 * N3 K r + 2 := by
  induction K with
  | zero =>
    intro r hr
    unfold N3
    interval_cases r <;> simp [Finset.card_filter, Finset.univ_unique]
  | succ K ih =>
    intro r hr
    have ht := N3_total K
    have h0 := ih 0 (by norm_num); have h1 := ih 1 (by norm_num); have h2 := ih 2 (by norm_num)
    rw [N3_succ K r hr]
    interval_cases r <;> simp <;> constructor <;> rw [pow_succ] <;> omega

/-! ## The head proportion -/

lemma ord2_ne_one {q : ℕ} (hq : q.Prime) : ¬ ord2 q ∣ 1 := by
  intro h
  rw [Nat.dvd_one] at h
  unfold ord2 at h
  rw [orderOf_eq_one_iff] at h
  have : ((1 : ℕ) : ZMod q) = 0 := by
    have h2 : ((2 : ℕ) : ZMod q) = 1 := by exact_mod_cast h
    have : ((1 : ℕ) : ZMod q) = (2 : ZMod q) - 1 := by push_cast; ring
    rw [this, h, sub_self]
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hq.one_lt.ne' (Nat.dvd_one.1 this)

lemma eq_three_of_ord2_dvd_two {q : ℕ} (hq : q.Prime) (h : ord2 q ∣ 2) : q = 3 := by
  unfold ord2 at h
  rw [orderOf_dvd_iff_pow_eq_one] at h
  have : ((3 : ℕ) : ZMod q) = 0 := by
    have : ((3 : ℕ) : ZMod q) = (2 : ZMod q) ^ 2 - 1 := by push_cast; ring
    rw [this, h, sub_self]
  rw [ZMod.natCast_eq_zero_iff] at this
  exact (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 this

lemma ord2_three : ord2 3 = 2 := by
  unfold ord2
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by decide, fun m hm hm0 => ?_⟩
  interval_cases m; decide

lemma log_three_pow_le_one {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {x : ℝ} (hx : 3 ≤ x) :
    Real.log x ^ (-C₀) ≤ 1 := by
  have h1 : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9; linarith
  exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)

/-- **Head proportion.** For `K ≥ 4` and every `Q ≥ 1`, if the head primes have orders dividing
`Q`, then `completeAvoid ≥ 0.6·(log 3Q)^{-C₀}·L^K` (from (5) when `Q ≥ 3`; directly when
`Q ≤ 2`, where the head is empty or `{3}`). -/
lemma head_proportion {K : ℕ} {C₀ : ℝ} (h5 : Bound5 K C₀) (hC₀ : 0 < C₀) (hK : 4 ≤ K) (Q : ℕ)
    (hQ : 0 < Q) (Ph : Finset ℕ) (hPh : ∀ q ∈ Ph, q.Prime ∧ q ≠ 2 ∧ ord2 q ∣ Q) (r : ℕ → ℕ) :
    0.6 * Real.log (3 * Q) ^ (-C₀) * (lcmOrd Ph : ℝ) ^ K ≤ completeAvoid K (lcmOrd Ph) Ph r := by
  have hτ1 : Real.log (3 * Q) ^ (-C₀) ≤ 1 :=
    log_three_pow_le_one hC₀.le (by
      have h1 : (1 : ℝ) ≤ Q := (by exact_mod_cast hQ)
      linarith)
  have hτ0 : 0 ≤ Real.log (3 * Q) ^ (-C₀) := by
    apply Real.rpow_nonneg; apply Real.log_nonneg
    have : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
    linarith
  -- the empty head
  have hempty : ∀ P : Finset ℕ, P = ∅ →
      0.6 * Real.log (3 * Q) ^ (-C₀) * (lcmOrd P : ℝ) ^ K ≤ completeAvoid K (lcmOrd P) P r := by
    intro P hP; subst hP
    have hl : lcmOrd (∅ : Finset ℕ) = 1 := by simp [lcmOrd]
    rw [hl]
    have : completeAvoid K 1 ∅ r = 1 := by
      unfold completeAvoid; simp
    rw [this]; simp only [Nat.cast_one, one_pow, mul_one]; linarith
  by_cases hQ3 : 3 ≤ Q
  · have := h5 Q (by exact_mod_cast hQ3) Ph r (fun p hp => ⟨(hPh p hp).1, (hPh p hp).2.1, by
      exact_mod_cast Nat.le_of_dvd hQ (hPh p hp).2.2⟩)
    have hL : (0 : ℝ) ≤ (lcmOrd Ph : ℝ) ^ K := by positivity
    nlinarith
  · interval_cases Q
    · -- Q = 1: no head primes
      apply hempty
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      exact ord2_ne_one (hPh q hq).1 (hPh q hq).2.2
    · -- Q = 2: the head is empty or `{3}`
      have hsub : Ph ⊆ {3} := by
        intro q hq
        rw [Finset.mem_singleton]
        exact eq_three_of_ord2_dvd_two (hPh q hq).1 (hPh q hq).2.2
      rcases Finset.subset_singleton_iff.1 hsub with h | h
      · exact hempty Ph h
      · subst h
        have hl : lcmOrd ({3} : Finset ℕ) = 2 := by simp [lcmOrd, ord2_three]
        rw [hl]
        have hc : completeAvoid K 2 {3} r = 2 ^ K - N3 K (r 3 % 3) := by
          unfold completeAvoid N3
          rw [show (Finset.univ.filter (fun c : Fin K → Fin 2 => ∀ p ∈ ({3} : Finset ℕ),
              (∑ i, 2 ^ (c i : ℕ)) % p ≠ r p % p)) = Finset.univ.filter
              (fun c : Fin K → Fin 2 => ¬ ((∑ i, 2 ^ (c i : ℕ)) % 3 = r 3 % 3)) by
                ext c; simp]
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin K → Fin 2)))
            (fun c => (∑ i, 2 ^ (c i : ℕ)) % 3 = r 3 % 3)
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at this
          omega
        have hb := (N3_bounds K (r 3 % 3) (Nat.mod_lt _ (by norm_num))).1
        have hNle : N3 K (r 3 % 3) ≤ 2 ^ K := by
          unfold N3
          calc _ ≤ (Finset.univ : Finset (Fin K → Fin 2)).card := Finset.card_filter_le _ _
            _ = 2 ^ K := by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        rw [hc, Nat.cast_sub hNle]
        have h16 : (16 : ℝ) ≤ 2 ^ K := by
          have : (2 : ℝ) ^ 4 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hK
          norm_num at this; linarith
        have hbR : 3 * (N3 K (r 3 % 3) : ℝ) ≤ 2 ^ K + 2 := by exact_mod_cast hb
        have hm : 0.6 * Real.log (3 * ((2 : ℕ) : ℝ)) ^ (-C₀) * (2 : ℝ) ^ K ≤ 0.6 * (2 : ℝ) ^ K := by
          have := mul_le_mul_of_nonneg_right hτ1 (show (0 : ℝ) ≤ 0.6 * (2 : ℝ) ^ K by positivity)
          linarith
        push_cast at hm ⊢
        linarith

end E3
