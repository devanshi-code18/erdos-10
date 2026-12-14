import E6.Delta10.HeadCore
import E6.Cantelli
import E6.Delta10.Carry

/-!
# The head shards

`headShard_bound`: for `1 ≤ lo ≤ hi`,
`∑_{lo ≤ e ≤ hi} deltaTerm K e ≤ headShard K lo hi / 10^22`,
where `headShard` (in `D10Core`) evaluates `P(e) T_e^{2K}` by the recursion
`P(d) T_d^{2K} = d E_K(d) - ∑_{d' ∣ d, d' < d} P(d') T_{d'}^{2K} (T_d/T_{d'})^{2K}` and rounds up.
-/

open Finset

namespace Erdos10.Delta10

open Erdos10.Variance

/-! ## Small executable predicates -/

lemma sqfreeC_go {n : ℕ} (hn : 1 ≤ n) : ∀ fuel d, 2 ≤ d → n + 1 ≤ d + fuel →
    (sqfreeC.go n fuel d = true ↔ ∀ k, d ≤ k → ¬ k * k ∣ n) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d hd hf
    simp only [sqfreeC.go, true_iff]
    intro k hk hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    nlinarith
  | succ fuel ih =>
    intro d hd hf
    rw [sqfreeC.go]
    split_ifs with h1 h2
    · simp only [true_iff]
      intro k hk hdvd
      have := Nat.le_of_dvd (by omega) hdvd
      nlinarith
    · simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
      exact ⟨d, le_rfl, Nat.dvd_of_mod_eq_zero h2⟩
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · intro h k hk
        rcases Nat.eq_or_lt_of_le hk with rfl | hk'
        · exact fun hdvd => h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact h k hk'
      · intro h k hk; exact h k (by omega)

theorem sqfreeC_iff {n : ℕ} (hn : 1 ≤ n) : sqfreeC n = true ↔ Squarefree n := by
  unfold sqfreeC
  rw [sqfreeC_go hn n 2 le_rfl (by omega)]
  constructor
  · intro h x hx
    rw [Nat.isUnit_iff]
    by_contra hx1
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · interval_cases x
      · simp at hx; omega
      · exact hx1 rfl
    · exact h x hx2 hx
  · intro h k hk hdvd
    have := Nat.isUnit_iff.mp (h k hdvd)
    omega

theorem totC_eq (n : ℕ) : totC n = Nat.totient n := by
  unfold totC
  rw [sumRange_eq, Nat.totient_eq_card_coprime, card_filter]
  refine sum_congr rfl (fun m _ => ?_)
  simp only [Nat.Coprime, Nat.gcd_comm m n]

theorem goodC_iff (e : ℕ) : goodC e = true ↔ Odd e ∧ Squarefree e ∧ 1 < e := by
  unfold goodC
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Nat.odd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, (sqfreeC_iff (by omega)).mp h3, h2⟩
  · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h1, h2⟩, (sqfreeC_iff (by omega)).mpr h3⟩

lemma sumProperDiv_go (e : ℕ) (f : ℕ → ℤ) : ∀ n acc, sumProperDiv.go e f n acc =
    acc + ∑ d ∈ range n, if d + 1 < e ∧ e % (d + 1) = 0 then f (d + 1) else 0 := by
  intro n
  induction n with
  | zero => intro acc; simp [sumProperDiv.go]
  | succ n ih =>
    intro acc
    rw [sumProperDiv.go, ih, sum_range_succ]
    split_ifs <;> ring

theorem sumProperDiv_eq (e : ℕ) (f : ℕ → ℤ) : sumProperDiv e f = ∑ d ∈ e.properDivisors, f d := by
  unfold sumProperDiv
  rw [sumProperDiv_go, zero_add, Nat.properDivisors, sum_filter]
  rcases Nat.eq_zero_or_pos e with rfl | he
  · simp
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
  rw [sum_range_succ, if_neg (by omega), add_zero, Finset.sum_Ico_eq_sum_range,
    show m + 1 - 1 = m by omega]
  refine sum_congr rfl (fun d hd => ?_)
  rw [add_comm 1 d]
  have := mem_range.mp hd
  by_cases h : (d + 1) ∣ (m + 1)
  · rw [if_pos ⟨by omega, Nat.mod_eq_zero_of_dvd h⟩, if_pos h]
  · rw [if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h'.2)), if_neg h]

/-! ## The `P`-recursion -/

lemma ordTwo_one : ordTwo 1 = 1 := by
  rw [ordTwo, show (2 : ZMod 1) = 1 from Subsingleton.elim _ _, orderOf_one]

lemma Pprim_one (K : ℕ) : Pprim K 1 = 1 := by
  have : phi 1 0 = 1 := by rw [phi, ordTwo_one]; simp [ee]
  simp [Pprim, this]

lemma ordTwo_dvd {d d' : ℕ} (h : d' ∣ d) : ordTwo d' ∣ ordTwo d := by
  unfold ordTwo
  have := orderOf_map_dvd (ZMod.castHom h (ZMod d')).toMonoidHom (2 : ZMod d)
  have e : (ZMod.castHom h (ZMod d')).toMonoidHom (2 : ZMod d) = 2 :=
    map_ofNat (ZMod.castHom h (ZMod d')) 2
  rwa [e] at this

lemma ordC'_eq {d : ℕ} (hd : Odd d) : pnTable.ordC' d = ordTwo d := by
  unfold pnTable.ordC'
  split_ifs with h
  · rw [h, ordTwo_one]
  · exact ordC_eq hd (by obtain ⟨k, rfl⟩ := hd; omega)

lemma Pprim_nonneg (K d : ℕ) : 0 ≤ Pprim K d := sum_nonneg (fun _ _ => by positivity)

/-- The recursion for `P(d) T_d^{2K}`, `d` odd `> 1`. -/
theorem Pprim_rec {K d : ℕ} (hd : Odd d) (hd1 : 1 < d) :
    Pprim K d * (ordTwo d : ℝ) ^ (2 * K) = (d : ℝ) * ecyc K d -
      ∑ d' ∈ d.properDivisors, Pprim K d' * (ordTwo d' : ℝ) ^ (2 * K) *
        (((ordTwo d / ordTwo d') ^ (2 * K) : ℕ) : ℝ) := by
  have : NeZero d := ⟨by omega⟩
  have hT := ordTwo_pos hd
  have h1 := sum_phi_pow_eq_sum_Pprim hd K
  rw [sum_phi_pow_eq hd K, ← ecyc_eq hd hd1, ← Nat.cons_self_properDivisors (by omega),
    sum_cons] at h1
  have hTR : (0 : ℝ) < (ordTwo d : ℝ) ^ (2 * K) := by positivity
  have hsum : ∑ d' ∈ d.properDivisors, Pprim K d' * (ordTwo d' : ℝ) ^ (2 * K) *
      (((ordTwo d / ordTwo d') ^ (2 * K) : ℕ) : ℝ)
      = (∑ d' ∈ d.properDivisors, Pprim K d') * (ordTwo d : ℝ) ^ (2 * K) := by
    rw [sum_mul]
    refine sum_congr rfl (fun d' hd' => ?_)
    have hdvd := ordTwo_dvd (Nat.mem_properDivisors.mp hd').1
    have : (ordTwo d : ℝ) = ordTwo d' * ((ordTwo d / ordTwo d' : ℕ) : ℝ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
    rw [this]; push_cast; ring
  rw [hsum]
  have : (d : ℝ) * ecyc K d = (Pprim K d + ∑ d' ∈ d.properDivisors, Pprim K d') *
      (ordTwo d : ℝ) ^ (2 * K) := by
    rw [← h1]; field_simp
  rw [this]; ring

/-- The intended table entries. -/
noncomputable def target (K lo hi d : ℕ) : ℝ :=
  if d = 1 then 1
  else if goodC d && (decide (3 * d ≤ hi) || decide (lo ≤ d)) then Pprim K d * (ordTwo d : ℝ) ^ (2 * K)
  else 0

lemma target_good {K lo hi d : ℕ} (hd : Odd d) (hwin : d = 1 ∨
    (goodC d && (decide (3 * d ≤ hi) || decide (lo ≤ d))) = true) :
    target K lo hi d = Pprim K d * (ordTwo d : ℝ) ^ (2 * K) := by
  unfold target
  rcases hwin with rfl | h
  · simp [Pprim_one, ordTwo_one]
  · rw [if_neg (by simp only [Bool.and_eq_true, goodC_iff] at h; omega), if_pos h]

/-- Proper divisors of a good `d ≤ hi` are `1` or good with `3 d' ≤ hi`. -/
lemma properDiv_win {lo hi d d' : ℕ} (hgood : goodC d = true) (hdhi : d ≤ hi)
    (hd' : d' ∈ d.properDivisors) :
    Odd d' ∧ (d' = 1 ∨ (goodC d' && (decide (3 * d' ≤ hi) || decide (lo ≤ d'))) = true) := by
  rw [goodC_iff] at hgood
  obtain ⟨hodd, hsq, h1⟩ := hgood
  obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd'
  have hodd' : Odd d' := Odd.of_dvd_nat hodd hdvd
  refine ⟨hodd', ?_⟩
  by_cases h1' : d' = 1
  · exact Or.inl h1'
  · right
    obtain ⟨k, hk⟩ := hdvd
    have hk3 : 3 ≤ k := by
      have hkodd : Odd k := Odd.of_dvd_nat hodd ⟨d', by rw [hk]; ring⟩
      have : k ≠ 1 := by rintro rfl; omega
      obtain ⟨j, rfl⟩ := hkodd
      have : j ≠ 0 := by rintro rfl; simp at this
      omega
    have hd'0 : 0 < d' := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, goodC_iff]
    refine ⟨⟨hodd', Squarefree.squarefree_of_dvd ⟨k, hk⟩ hsq, by omega⟩, Or.inl ?_⟩
    nlinarith

/-- The table holds the intended values. -/
theorem pnTable_spec (K lo hi : ℕ) : ∀ d ≤ hi, ((pnTable K lo hi).getD d 0 : ℝ) = target K lo hi d := by
  -- invariant of the loop
  have key : ∀ n (a : Array ℤ), n ≤ hi → a.size = hi + 1 →
      (∀ d' ≤ hi - n, (a.getD d' 0 : ℝ) = target K lo hi d') →
      ∀ d ≤ hi, ((pnTable.go K lo hi n a).getD d 0 : ℝ) = target K lo hi d := by
    intro n
    induction n with
    | zero => intro a _ _ h d hd; exact h d (by omega)
    | succ n ih =>
      intro a hn ha h
      rw [pnTable.go]
      apply ih _ (by omega) (by simp [ha])
      intro d' hd'
      set d := hi + 1 - (n + 1) with hddef
      rw [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
      by_cases hdd : d = d'
      · subst hdd
        rw [if_pos rfl, if_pos (by rw [ha]; omega)]
        simp only [Option.getD_some]
        -- the new entry
        split_ifs with h1 h2
        · rw [target, if_pos h1]; simp
        · have hgood : goodC d = true := by simp only [Bool.and_eq_true] at h2; exact h2.1
          have hodd : Odd d := ((goodC_iff d).mp hgood).1
          have hd1 : 1 < d := ((goodC_iff d).mp hgood).2.2
          rw [target_good hodd (Or.inr h2), Pprim_rec hodd hd1, sumProperDiv_eq, Int.cast_sub,
            Int.cast_sum]
          congr 1
          · push_cast; ring
          · refine sum_congr rfl (fun d' hd' => ?_)
            have hlt := (Nat.mem_properDivisors.mp hd').2
            obtain ⟨hodd', hwin'⟩ := properDiv_win (lo := lo) (hi := hi) hgood (by omega) hd'
            rw [Int.cast_mul, h d' (by omega), target_good hodd' hwin', ordC_eq hodd hd1, ordC'_eq hodd',
              Int.cast_natCast]
        · rw [target, if_neg h1, if_neg h2]; simp
      · rw [if_neg hdd, ← Array.getD_eq_getD_getElem?]
        exact h d' (by omega)
  intro d hd
  unfold pnTable
  refine key hi _ le_rfl (by simp) ?_ d hd
  intro d' hd'
  have : d' = 0 := by omega
  subst this
  simp [target, goodC]

lemma target_nonneg (K lo hi d : ℕ) : 0 ≤ target K lo hi d := by
  unfold target
  split_ifs
  · norm_num
  · exact mul_nonneg (Pprim_nonneg K d) (by positivity)
  · exact le_refl 0

/-! ## The shard bound -/

lemma le_ceilDiv (n y : ℕ) (hy : 0 < y) : (n : ℝ) / y ≤ ((n + y - 1) / y : ℕ) := by
  rw [div_le_iff₀ (by exact_mod_cast hy)]
  have h1 := Nat.div_add_mod (n + y - 1) y
  have h2 := Nat.mod_lt (n + y - 1) hy
  have : n ≤ (n + y - 1) / y * y := by
    have : y * ((n + y - 1) / y) = (n + y - 1) / y * y := mul_comm _ _
    omega
  exact_mod_cast this

theorem headShard_bound (K lo hi : ℕ) (hlo : 1 ≤ lo) :
    ∑ e ∈ Icc lo hi, deltaTerm K e ≤ (headShard K lo hi : ℝ) / 10 ^ 22 := by
  unfold headShard
  simp only []
  rw [sumRange_eq]
  set a := pnTable K lo hi with ha
  have hIcc : Icc lo hi = (range (hi + 1)).filter (fun e => lo ≤ e) := by
    ext e; simp only [mem_Icc, mem_filter, mem_range]; omega
  rw [hIcc, sum_filter, Nat.cast_sum, sum_div]
  refine sum_le_sum (fun e he => ?_)
  have hehi : e ≤ hi := Nat.lt_succ_iff.mp (mem_range.mp he)
  by_cases hlo' : lo ≤ e
  · rw [if_pos hlo']
    by_cases hg : goodC e = true
    · rw [if_pos ⟨hlo', hg⟩]
      obtain ⟨hodd, hsq, he1⟩ := (goodC_iff e).mp hg
      have hT := ordTwo_pos hodd
      have hphi : 0 < Nat.totient e := Nat.totient_pos.mpr (by omega)
      have htab := pnTable_spec K lo hi e hehi
      rw [← ha, target_good hodd (Or.inr (by simp [hg, hlo']))] at htab
      have hdelta : deltaTerm K e = (a.getD e 0 : ℝ) / ((ordTwo e : ℝ) ^ (2 * K) * (Nat.totient e : ℝ) ^ 2) := by
        unfold deltaTerm
        rw [if_pos ⟨hodd, hsq, he1⟩, cc_eq_totient hsq, htab]
        unfold Pprim
        have : (ordTwo e : ℝ) ^ (2 * K) ≠ 0 := by positivity
        field_simp
      have hnn : (0 : ℝ) ≤ (a.getD e 0 : ℝ) := by
        rw [htab]; exact mul_nonneg (Pprim_nonneg K e) (by positivity)
      have hnn' : 0 ≤ 10 ^ 22 * a.getD e 0 := by
        have : (0 : ℤ) ≤ a.getD e 0 := by exact_mod_cast hnn
        positivity
      unfold ceilDiv
      rw [ordC_eq hodd he1, totC_eq]
      set y := ordTwo e ^ (2 * K) * Nat.totient e ^ 2 with hy
      have hy0 : 0 < y := by positivity
      have key := le_ceilDiv (10 ^ 22 * a.getD e 0).toNat y hy0
      rw [hdelta]
      have hcast : (((10 ^ 22 * a.getD e 0).toNat : ℕ) : ℝ) = 10 ^ 22 * (a.getD e 0 : ℝ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn']
        push_cast; ring
      rw [hcast] at key
      have hyR : (y : ℝ) = (ordTwo e : ℝ) ^ (2 * K) * (Nat.totient e : ℝ) ^ 2 := by rw [hy]; push_cast; ring
      rw [hyR] at key
      rw [le_div_iff₀ (by norm_num)]
      calc (a.getD e 0 : ℝ) / ((ordTwo e : ℝ) ^ (2 * K) * (Nat.totient e : ℝ) ^ 2) * 10 ^ 22
          = 10 ^ 22 * (a.getD e 0 : ℝ) / ((ordTwo e : ℝ) ^ (2 * K) * (Nat.totient e : ℝ) ^ 2) := by ring
        _ ≤ _ := key
    · rw [if_neg (fun h => hg h.2)]
      unfold deltaTerm
      rw [if_neg (fun h => hg ((goodC_iff e).mpr h))]
      simp
  · rw [if_neg hlo', if_neg (fun h => hlo' h.1)]
    simp

end Erdos10.Delta10
