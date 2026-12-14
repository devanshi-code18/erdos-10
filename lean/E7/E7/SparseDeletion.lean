import E7.Weight

/-!
# E7 / Prop 10.26 (`prop:barriers-deletion`): sparse deletion

Paper v23, Proposition 10.26: for `i ≥ 1` let `L_i = 2^i`, `n_i = 2^{L_i} − 1`, and delete from
the primes every `n_i − s` with `s ≥ 0` and `wt(s) ≤ i`. Then
- stage `i` deletes at most `Σ_{r≤i} C(L_i, r) ≤ (L_i+1)^i` primes, each `≥ 2^{L_i−i} − 1`
  (`stage_card`, `choose_sum_le`, `stage_ge`);
- at most `X^{o(1)}` primes up to `X` are deleted (`deleted_count_le_rpow`: for every `ε > 0`,
  eventually `#{deleted p ≤ X} ≤ X^ε`);
- `n_i` fails at budget `i` for the remaining set (`fails_at_budget`);
- each deleted prime changes at most `(⌊log₂X⌋+2)^h = O_h((log X)^h)` covered inputs at
  budget `h` (`covered_change_le`); additive exponential sums over the primes change by at most
  `X^{o(1)}·log X = X^{o(1)}` (`expsum_change_le`), and Bombieri–Vinogradov-type sums
  `Σ_{q≤Q} max_a |Σ_{p≡a (q)} log p|` by at most `Q·X^{o(1)}·log X`, i.e. `X^{1/2+o(1)}` for
  `Q ≤ X^{1/2}` (`bv_change_le`).
Tier T1: kernel proof, no inputs.
-/

open Finset BigOperators Filter

namespace E7.SparseDeletion

open E7.Weight

/-- `n_i = 2^{2^i} − 1` -/
def nn (i : ℕ) : ℕ := 2 ^ (2 ^ i) - 1

/-- the primes deleted at stage `i`: the primes `n_i − s`, `0 ≤ s ≤ n_i`, `wt(s) ≤ i` -/
def stage (i : ℕ) : Finset ℕ :=
  (((range (nn i + 1)).filter (fun s => wt s ≤ i)).image (fun s => nn i - s)).filter Nat.Prime

/-- all deleted primes -/
def Deleted : Set ℕ := {p | ∃ i ≥ 1, p ∈ stage i}

lemma nn_succ (i : ℕ) : nn i + 1 = 2 ^ (2 ^ i) := by
  unfold nn; have := Nat.one_le_two_pow (n := 2 ^ i); omega

/-- stage `i` deletes at most `Σ_{r≤i} C(L_i, r)` primes -/
theorem stage_card (i : ℕ) : (stage i).card ≤ ∑ r ∈ range (i + 1), (2 ^ i).choose r := by
  unfold stage
  calc _ ≤ (((range (nn i + 1)).filter (fun s => wt s ≤ i)).image (fun s => nn i - s)).card :=
        card_filter_le _ _
    _ ≤ ((range (nn i + 1)).filter (fun s => wt s ≤ i)).card := card_image_le
    _ = _ := by rw [nn_succ]; exact card_low_weight _ _

/-- `Σ_{r≤i} C(L, r) ≤ (L+1)^i` -/
theorem choose_sum_le (L i : ℕ) : ∑ r ∈ range (i + 1), L.choose r ≤ (L + 1) ^ i := by
  rw [add_pow]
  apply Finset.sum_le_sum
  intro r hr
  simp only [one_pow, mul_one]
  calc L.choose r ≤ L ^ r := Nat.choose_le_pow L r
    _ ≤ L ^ r * i.choose r :=
        Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hr)))

/-- every prime deleted at stage `i` is at least `2^{L_i − i} − 1` -/
theorem stage_ge {i p : ℕ} (hp : p ∈ stage i) : 2 ^ (2 ^ i - i) ≤ p + 1 := by
  unfold stage at hp
  simp only [mem_filter, mem_image, mem_range] at hp
  obtain ⟨⟨s, ⟨hs, hw⟩, rfl⟩, -⟩ := hp
  have hs' : s < 2 ^ (2 ^ i) := by rw [← nn_succ]; exact hs
  obtain ⟨-, hc⟩ := wt_compl (2 ^ i) s hs'
  have h := two_pow_wt_le (2 ^ (2 ^ i) - 1 - s)
  rw [hc] at h
  have : nn i - s = 2 ^ (2 ^ i) - 1 - s := by unfold nn; omega
  rw [this]
  calc 2 ^ (2 ^ i - i) ≤ 2 ^ (2 ^ i - wt s) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ ≤ _ := h

/-- **`n_i` fails at budget `i` for the remaining set**: every representation
`n_i = p + (at most i powers of 2)` with `p` prime uses a deleted prime. -/
theorem fails_at_budget {i : ℕ} (hi : 1 ≤ i) (p : ℕ) (hp : p.Prime) (c : List ℕ)
    (hc : c.length ≤ i) (he : nn i = p + (c.map (fun j => 2 ^ j)).sum) : p ∈ Deleted := by
  refine ⟨i, hi, ?_⟩
  unfold stage
  simp only [mem_filter, mem_image, mem_range]
  refine ⟨⟨(c.map (fun j => 2 ^ j)).sum, ⟨by omega, (wt_sum_pow_le c).trans hc⟩, by omega⟩, hp⟩

/-- equivalently: no prime outside `Deleted` represents `n_i` at budget `i` -/
theorem no_rep_remaining {i : ℕ} (hi : 1 ≤ i) :
    ¬∃ p : ℕ, p.Prime ∧ p ∉ Deleted ∧
      ∃ c : List ℕ, c.length ≤ i ∧ nn i = p + (c.map (fun j => 2 ^ j)).sum := by
  rintro ⟨p, hp, hd, c, hc, he⟩
  exact hd (fails_at_budget hi p hp c hc he)

/-! ### `X^{o(1)}` deletions up to `X` -/

open Classical in
/-- the number of deleted primes up to `X` -/
noncomputable def delCount (X : ℕ) : ℕ := ((range (X + 1)).filter (· ∈ Deleted)).card

/-- the largest active stage up to `X` -/
def Imax (X : ℕ) : ℕ := Nat.log 2 (Nat.log 2 (X + 1)) + 1

lemma stage_active {i p X : ℕ} (hi : 1 ≤ i) (hp : p ∈ stage i) (hpX : p ≤ X) : i ≤ Imax X := by
  have h1 := stage_ge hp
  have h2 : 2 ^ (2 ^ i - i) ≤ X + 1 := by omega
  have h3 : 2 ^ i - i ≤ Nat.log 2 (X + 1) := Nat.le_log_of_pow_le (by norm_num) h2
  have h4 : i ≤ 2 ^ (i - 1) := by
    have := Nat.lt_two_pow_self (n := i - 1)
    omega
  have h5 : 2 ^ (i - 1) ≤ 2 ^ i - i := by
    have : 2 ^ i = 2 * 2 ^ (i - 1) := by rw [← pow_succ']; congr 1; omega
    omega
  have h6 : i - 1 ≤ Nat.log 2 (Nat.log 2 (X + 1)) :=
    Nat.le_log_of_pow_le (by norm_num) (h5.trans h3)
  unfold Imax; omega

theorem delCount_le (X : ℕ) : delCount X ≤ ∑ i ∈ Icc 1 (Imax X), (2 ^ i + 1) ^ i := by
  classical
  unfold delCount
  calc ((range (X + 1)).filter (· ∈ Deleted)).card ≤ ((Icc 1 (Imax X)).biUnion stage).card := by
        apply card_le_card
        intro p hp
        simp only [mem_filter, mem_range] at hp
        obtain ⟨hpX, i, hi, hpi⟩ := hp
        exact mem_biUnion.mpr ⟨i, mem_Icc.mpr ⟨hi, stage_active hi hpi (by omega)⟩, hpi⟩
    _ ≤ ∑ i ∈ Icc 1 (Imax X), (stage i).card := card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum (fun i _ => (stage_card i).trans (choose_sum_le _ _))

/-- explicit form: `delCount X ≤ (2t+1)^{I+1}` with `t = ⌊log₂(X+1)⌋`, `I = ⌊log₂ t⌋ + 1` -/
theorem delCount_le_explicit (X : ℕ) (hX : 1 ≤ X) :
    delCount X ≤ (2 * Nat.log 2 (X + 1) + 1) ^ (Imax X + 1) := by
  set t := Nat.log 2 (X + 1)
  set I := Imax X
  have ht : 1 ≤ t := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have h2I : 2 ^ I ≤ 2 * t := by
    have := Nat.pow_log_le_self 2 (show t ≠ 0 by omega)
    show 2 ^ (Nat.log 2 t + 1) ≤ 2 * t
    rw [pow_succ]; omega
  have hI : I ≤ 2 * t + 1 := by
    have := Nat.lt_two_pow_self (n := I); omega
  calc delCount X ≤ ∑ i ∈ Icc 1 I, (2 ^ i + 1) ^ i := delCount_le X
    _ ≤ ∑ i ∈ Icc 1 I, (2 * t + 1) ^ I := by
        apply Finset.sum_le_sum
        intro i hi
        obtain ⟨hi1, hi2⟩ := mem_Icc.mp hi
        have : 2 ^ i ≤ 2 * t := (Nat.pow_le_pow_right (by norm_num) hi2).trans h2I
        calc (2 ^ i + 1) ^ i ≤ (2 * t + 1) ^ i := Nat.pow_le_pow_left (by omega) _
          _ ≤ (2 * t + 1) ^ I := Nat.pow_le_pow_right (by omega) hi2
    _ = I * (2 * t + 1) ^ I := by simp
    _ ≤ (2 * t + 1) * (2 * t + 1) ^ I := Nat.mul_le_mul_right _ hI
    _ = (2 * t + 1) ^ (I + 1) := by ring

/-- the real-variable estimate behind `X^{o(1)}` -/
lemma key_growth (ε : ℝ) (hε : 0 < ε) :
    ∃ T : ℕ, ∀ t : ℕ, T ≤ t → ((Nat.log 2 t : ℝ) + 2) * Real.log (3 * t) ≤ ε * (t - 1) * Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- log y ≤ 3 y^{1/3}
  have hlog : ∀ y : ℝ, 0 ≤ y → Real.log y ≤ 3 * y ^ ((1:ℝ) / 3) := by
    intro y hy
    have := Real.log_le_rpow_div hy (show (0:ℝ) < 1 / 3 by norm_num)
    linarith [show y ^ ((1:ℝ) / 3) / (1 / 3) = 3 * y ^ ((1:ℝ) / 3) by ring]
  set C : ℝ := (3 / Real.log 2 + 2) * 3 * 3 ^ ((1:ℝ) / 3)
  have hC : 0 < C := by positivity
  -- choose T with T^{1/3} ≥ 2C/(ε log 2) and T ≥ 2
  obtain ⟨T, hT⟩ := exists_nat_gt ((2 * C / (ε * Real.log 2)) ^ (3:ℝ) + 2)
  refine ⟨T, fun t htT => ?_⟩
  have ht : (T : ℝ) ≤ t := by exact_mod_cast htT
  have ht2 : (2:ℝ) ≤ t := by
    have : (0:ℝ) ≤ (2 * C / (ε * Real.log 2)) ^ (3:ℝ) := by positivity
    linarith
  have ht0 : (0:ℝ) < t := by linarith
  have ht13 : (1:ℝ) ≤ (t:ℝ) ^ ((1:ℝ) / 3) := Real.one_le_rpow (by linarith) (by norm_num)
  -- Nat.log 2 t ≤ log t / log 2
  have hnl : (Nat.log 2 t : ℝ) * Real.log 2 ≤ Real.log t := by
    have h := Nat.pow_log_le_self 2 (show t ≠ 0 by
      intro h; rw [h] at ht2; norm_num at ht2)
    have h' : ((2:ℝ) ^ (Nat.log 2 t)) ≤ t := by exact_mod_cast h
    have := Real.log_le_log (by positivity) h'
    rwa [Real.log_pow] at this
  have hA : (Nat.log 2 t : ℝ) + 2 ≤ (3 / Real.log 2 + 2) * (t:ℝ) ^ ((1:ℝ) / 3) := by
    have h1 : (Nat.log 2 t : ℝ) ≤ 3 * (t:ℝ) ^ ((1:ℝ) / 3) / Real.log 2 := by
      rw [le_div_iff₀ hl2]; linarith [hlog t ht0.le]
    have h2 : 3 * (t:ℝ) ^ ((1:ℝ) / 3) / Real.log 2 = 3 / Real.log 2 * (t:ℝ) ^ ((1:ℝ) / 3) := by ring
    nlinarith
  have hB : Real.log (3 * t) ≤ 3 * 3 ^ ((1:ℝ) / 3) * (t:ℝ) ^ ((1:ℝ) / 3) := by
    have := hlog (3 * t) (by positivity)
    rwa [Real.mul_rpow (by norm_num) ht0.le, ← mul_assoc] at this
  have hB0 : 0 ≤ Real.log (3 * t) := Real.log_nonneg (by linarith)
  have hprod : ((Nat.log 2 t : ℝ) + 2) * Real.log (3 * t) ≤ C * ((t:ℝ) ^ ((1:ℝ) / 3)) ^ 2 := by
    calc ((Nat.log 2 t : ℝ) + 2) * Real.log (3 * t) ≤
        ((3 / Real.log 2 + 2) * (t:ℝ) ^ ((1:ℝ) / 3)) * (3 * 3 ^ ((1:ℝ) / 3) * (t:ℝ) ^ ((1:ℝ) / 3)) := by
          apply mul_le_mul hA hB hB0 (by positivity)
      _ = C * ((t:ℝ) ^ ((1:ℝ) / 3)) ^ 2 := by ring
  -- t^{1/3} ≥ 2C/(ε log 2)
  have hT13 : 2 * C / (ε * Real.log 2) ≤ (t:ℝ) ^ ((1:ℝ) / 3) := by
    have h0 : (0:ℝ) ≤ 2 * C / (ε * Real.log 2) := by positivity
    have h1 : (2 * C / (ε * Real.log 2)) ^ (3:ℝ) ≤ t := by linarith
    have := Real.rpow_le_rpow (by positivity) h1 (show (0:ℝ) ≤ 1 / 3 by norm_num)
    rwa [← Real.rpow_mul h0, show (3:ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one] at this
  -- t = (t^{1/3})^3
  have hcube : ((t:ℝ) ^ ((1:ℝ) / 3)) ^ 3 = t := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]; norm_num
  set u := (t:ℝ) ^ ((1:ℝ) / 3)
  have hu : 2 * C ≤ ε * Real.log 2 * u := by
    rw [div_le_iff₀ (by positivity)] at hT13; linarith
  -- C u² ≤ ε (t − 1) log 2  since t − 1 ≥ t/2 = u³/2
  have : C * u ^ 2 ≤ ε * (t - 1) * Real.log 2 := by
    have htt : (t:ℝ) / 2 ≤ t - 1 := by linarith
    have hpos : 0 ≤ ε * Real.log 2 := by positivity
    calc C * u ^ 2 ≤ (ε * Real.log 2 * u / 2) * u ^ 2 := by
          apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε * Real.log 2 * (u ^ 3 / 2) := by ring
      _ = ε * Real.log 2 * ((t:ℝ) / 2) := by rw [hcube]
      _ ≤ ε * Real.log 2 * (t - 1) := mul_le_mul_of_nonneg_left htt hpos
      _ = ε * (t - 1) * Real.log 2 := by ring
  linarith

/-- **At most `X^{o(1)}` primes up to `X` are deleted.** -/
theorem deleted_count_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, (delCount X : ℝ) ≤ (X : ℝ) ^ ε := by
  obtain ⟨T, hT⟩ := key_growth ε hε
  rw [eventually_atTop]
  refine ⟨2 ^ (T + 2), fun X hX => ?_⟩
  set t := Nat.log 2 (X + 1)
  have hX1 : 1 ≤ X := le_trans Nat.one_le_two_pow hX
  have htT : T + 2 ≤ t := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hb := delCount_le_explicit X hX1
  have hI : Imax X + 1 = Nat.log 2 t + 2 := rfl
  rw [hI] at hb
  have hXr : (0:ℝ) < X := by exact_mod_cast hX1
  -- log(delCount) ≤ (log₂ t + 2) log(2t+1) ≤ (log₂ t + 2) log(3t)
  have hpos : (0:ℝ) < 2 * t + 1 := by positivity
  have hb' : (delCount X : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) ^ (Nat.log 2 t + 2) := by exact_mod_cast hb
  have ht1 : (1:ℝ) ≤ t := by exact_mod_cast (show 1 ≤ t by omega)
  have h3t : ((2 * t + 1 : ℕ) : ℝ) ≤ 3 * t := by push_cast; linarith
  have hX1r : (1:ℝ) ≤ X := by exact_mod_cast hX1
  have hstep1 : (delCount X : ℝ) ≤ Real.exp ((Nat.log 2 t + 2) * Real.log (3 * t)) := by
    calc (delCount X : ℝ) ≤ ((2 * t + 1 : ℕ) : ℝ) ^ (Nat.log 2 t + 2) := hb'
      _ ≤ (3 * (t:ℝ)) ^ (Nat.log 2 t + 2) := pow_le_pow_left₀ (by positivity) h3t _
      _ = Real.exp ((Nat.log 2 t + 2) * Real.log (3 * t)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith)]
          push_cast; ring_nf
  -- (t − 1) log 2 ≤ log X
  have hlogX : ((t:ℝ) - 1) * Real.log 2 ≤ Real.log X := by
    have h := Nat.pow_log_le_self 2 (show X + 1 ≠ 0 by omega)
    have h' : (2:ℝ) ^ t ≤ 2 * X := by
      have : ((2 ^ t : ℕ) : ℝ) ≤ ((X + 1 : ℕ) : ℝ) := by exact_mod_cast h
      push_cast at this; linarith
    have hl := Real.log_le_log (by positivity) h'
    rw [Real.log_pow, Real.log_mul (by norm_num) hXr.ne'] at hl
    nlinarith
  have hk := hT t (by omega)
  calc (delCount X : ℝ) ≤ Real.exp ((Nat.log 2 t + 2) * Real.log (3 * t)) := hstep1
    _ ≤ Real.exp (ε * Real.log X) := by
        apply Real.exp_le_exp.mpr
        have : ε * ((t:ℝ) - 1) * Real.log 2 ≤ ε * Real.log X := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlogX hε.le
        linarith
    _ = (X : ℝ) ^ ε := by rw [Real.rpow_def_of_pos hXr, mul_comm]

/-! ### perturbation bounds -/

open Classical in
/-- **covered inputs**: a fixed `p` covers at most `(⌊log₂X⌋+2)^h` inputs `n ≤ X` at budget `h`
(`n = p + (at most h powers of 2)`); so deleting `p` changes at most `O_h((log X)^h)` of them. -/
theorem covered_change_le (p h X : ℕ) :
    ((range (X + 1)).filter (fun n => ∃ c : List ℕ, c.length ≤ h ∧
      n = p + (c.map (fun j => 2 ^ j)).sum)).card ≤ (Nat.log 2 X + 2) ^ h := by
  classical
  set B := Nat.log 2 X + 1
  -- encode: v j = 0 means "no power", v j = c + 1 means `2^c`
  let f : (Fin h → Fin (B + 1)) → ℕ := fun v =>
    p + ∑ j, (if (v j : ℕ) = 0 then 0 else 2 ^ ((v j : ℕ) - 1))
  calc _ ≤ ((Finset.univ : Finset (Fin h → Fin (B + 1))).image f).card := by
        apply card_le_card
        intro n hn
        simp only [mem_filter, mem_range] at hn
        obtain ⟨hnX, c, hc, he⟩ := hn
        have hcj : ∀ j ∈ c, j ≤ Nat.log 2 X := by
          intro j hj
          have : 2 ^ j ≤ (c.map (fun j => 2 ^ j)).sum :=
            List.le_sum_of_mem (List.mem_map.mpr ⟨j, hj, rfl⟩)
          exact Nat.le_log_of_pow_le (by norm_num) (by omega)
        refine mem_image.mpr ⟨fun j => if hj : (j : ℕ) < c.length then
            ⟨c.get ⟨j, hj⟩ + 1, by have := hcj _ (List.get_mem c ⟨j, hj⟩); omega⟩ else 0, mem_univ _, ?_⟩
        simp only [f]
        rw [he]
        congr 1
        -- Σ over Fin h of the encoded powers = the list sum
        have : ∀ (c : List ℕ) (h : ℕ), c.length ≤ h →
            ∑ j : Fin h, (if hj : (j : ℕ) < c.length then 2 ^ (c.get ⟨j, hj⟩) else 0) =
              (c.map (fun j => 2 ^ j)).sum := by
          intro c h hch
          rw [Fin.sum_univ_eq_sum_range (fun j => if hj : j < c.length then 2 ^ (c.get ⟨j, hj⟩) else 0)]
          rw [← Finset.sum_range_add_sum_Ico _ hch]
          rw [Finset.sum_eq_zero (s := Ico c.length h) (fun j hj => by
            simp only [mem_Ico] at hj; simp [show ¬j < c.length by omega])]
          rw [add_zero, Finset.sum_range (fun j => if hj : j < c.length then 2 ^ (c.get ⟨j, hj⟩) else 0)]
          simp only [Fin.is_lt, dite_true]
          rw [← List.sum_ofFn]
          congr 1
          apply List.ext_get
          · simp
          · intro n h1 h2; simp
        rw [← this c h hc]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : (j : ℕ) < c.length
        · simp [hj]
        · simp [hj]
    _ ≤ (Finset.univ : Finset (Fin h → Fin (B + 1))).card := card_image_le
    _ = (Nat.log 2 X + 2) ^ h := by simp [B]

open Classical Complex in
/-- **additive exponential sums**: removing the deleted primes up to `X` changes
`Σ_{p≤X} log p · e(pα)` by at most `delCount X · log X`, hence (with
`deleted_count_le_rpow`) by at most `X^{ε}·log X` for every `ε > 0` eventually. -/
theorem expsum_change_le (X : ℕ) (hX : 1 ≤ X) (α : ℝ) :
    ‖∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime),
        (Real.log p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p * α))‖ ≤
      delCount X * Real.log X := by
  classical
  calc _ ≤ ∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime),
        ‖(Real.log p : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (p * α))‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime), Real.log X := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [mem_filter, mem_range] at hp
        rw [norm_mul, Complex.norm_exp]
        have h1 : (2 * Real.pi * Complex.I * ((p:ℂ) * α)).re = 0 := by simp
        rw [h1, Real.exp_zero, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg (by exact_mod_cast hp.2.2.one_lt.le))]
        exact Real.log_le_log (by exact_mod_cast hp.2.2.pos) (by exact_mod_cast (show p ≤ X by omega))
    _ = ((range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime)).card * Real.log X := by simp
    _ ≤ delCount X * Real.log X := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hX))
        unfold delCount
        exact_mod_cast card_le_card (fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)

open Classical in
/-- **Bombieri–Vinogradov-type sums**: for every modulus `q` and class `a`, removing the deleted
primes changes `Σ_{p≤X, p≡a (q)} log p` by at most `delCount X · log X`; so
`Σ_{q≤Q} max_a |…|` changes by at most `Q · delCount X · log X` (`≤ X^{1/2+ε} log X` for
`Q ≤ X^{1/2}`, eventually). -/
theorem bv_change_le (X : ℕ) (hX : 1 ≤ X) (q a : ℕ) :
    ∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime ∧ p % q = a % q), Real.log p ≤
      delCount X * Real.log X := by
  classical
  calc _ ≤ ∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime ∧ p % q = a % q), Real.log X := by
        apply Finset.sum_le_sum
        intro p hp
        simp only [mem_filter, mem_range] at hp
        exact Real.log_le_log (by exact_mod_cast hp.2.2.1.pos) (by exact_mod_cast (show p ≤ X by omega))
    _ = ((range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime ∧ p % q = a % q)).card * Real.log X := by
        simp
    _ ≤ delCount X * Real.log X := by
        apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hX))
        unfold delCount
        exact_mod_cast card_le_card (fun p hp => by simp only [mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩)

open Classical in
/-- the total over moduli `q ≤ Q`, for an arbitrary choice of class `a_q` for each `q`
(so in particular for the maximizing classes) -/
theorem bv_total_change_le (X Q : ℕ) (hX : 1 ≤ X) (a : ℕ → ℕ) :
    ∑ q ∈ Icc 1 Q, ∑ p ∈ (range (X + 1)).filter (fun p => p ∈ Deleted ∧ p.Prime ∧ p % q = a q % q),
      Real.log p ≤ Q * (delCount X * Real.log X) := by
  calc _ ≤ ∑ q ∈ Icc 1 Q, (delCount X * Real.log X) :=
        Finset.sum_le_sum (fun q _ => bv_change_le X hX q (a q))
    _ = Q * (delCount X * Real.log X) := by simp

end E7.SparseDeletion
