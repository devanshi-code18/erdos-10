import E7.Capacity
import E7.FermatCerts

/-!
# E7 / Theorem 10.3, numeric core: per-prime capacity bounds

* `fermat_ordT`: a prime `q ∣ F_s = 2^{2^s}+1` has `ord_q 2 = 2^{s+1}`.
* `count3_le`: `#{a ∈ [d]³ : Σ 2^{a_i} ≡ r} ≤ Σ_c N₂(r − 2^c)` with `N₂(e) = #{(x,y) ∈ [d]² : 2^x + 2^y ≡ e}`.
* `M3_le_pair`: if `N₂(e) ≤ B` for all `e ≠ 0`, then `M₃(q) ≤ (1 + B)/d²`.
* `pairOK`: a Boolean checker for `N₂(e) ≤ B` (`e − 2^a ∈ G ⇒ (e − 2^a)^d = 1`), with `N2_le_of_pairOK`.
* `M_le_of_counts`: an exact bound from fiber counts.
-/

open Finset BigOperators

namespace E7.FermatM3

open E7.Capacity E7.Korobov

/-- a prime factor of `F_s` has `ord_q 2 = 2^{s+1}` -/
theorem fermat_ordT (q s : ℕ) (hq : q.Prime) (hdvd : q ∣ 2 ^ (2 ^ s) + 1) : ordT q = 2 ^ (s + 1) := by
  haveI := Fact.mk hq
  have hq2 : q ≠ 2 := by
    rintro rfl
    have : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
    omega
  have hneg : (2 : ZMod q) ^ (2 ^ s) = -1 := by
    have : ((2 ^ (2 ^ s) + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at this; linear_combination this
  unfold ordT
  apply orderOf_eq_prime_pow
  · rw [hneg]; intro h
    have : (2 : ZMod q) = 0 := by linear_combination -h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by exact_mod_cast this
    rw [ZMod.natCast_eq_zero_iff] at h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h2)
  · rw [pow_succ, pow_mul, hneg]; norm_num

lemma fermat_ne_two (q s : ℕ) (hdvd : q ∣ 2 ^ (2 ^ s) + 1) : q ≠ 2 := by
  rintro rfl
  have : 2 ∣ 2 ^ (2 ^ s) := dvd_pow_self 2 (by positivity)
  omega

/-- `N₂(e)` -/
noncomputable def N2 (q d : ℕ) (e : ZMod q) : ℕ :=
  (univ.filter (fun p : Fin d × Fin d => (2 : ZMod q) ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ) = e)).card

/-- `count₃(r) ≤ Σ_c N₂(r − 2^c)` -/
lemma count3_le (q : ℕ) (r : ZMod q) :
    (univ.filter (fun a : Fin 3 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card ≤
      ∑ c : Fin (ordT q), N2 q (ordT q) (r - 2 ^ (c : ℕ)) := by
  rw [card_eq_sum_card_fiberwise (f := fun a : Fin 3 → Fin (ordT q) => a 2) (t := univ) (fun _ _ => mem_univ _)]
  apply sum_le_sum; intro c _
  unfold N2
  apply card_le_card_of_injOn (fun a => (a 0, a 1))
  · intro a ha
    rw [mem_coe, mem_filter] at ha
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    have h1 := (mem_filter.mp ha.1).2
    rw [Fin.sum_univ_three] at h1
    push_cast at h1
    rw [← ha.2]
    linear_combination h1
  · intro a ha b hb hab
    rw [mem_coe, mem_filter] at ha hb
    simp only [Prod.mk.injEq] at hab
    funext i
    fin_cases i
    · exact hab.1
    · exact hab.2
    · exact ha.2.trans hb.2.symm

lemma two_pow_inj (q : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) {x y : ℕ} (hx : x < ordT q) (hy : y < ordT q)
    (h : (2 : ZMod q) ^ x = 2 ^ y) : x = y := by
  apply pow_inj ((Fact.out : q.Prime).odd_of_ne_two hq2) hx hy
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [h, sub_self]

/-- the generic pair bound: `M₃(q) ≤ (1 + B)/d²` when `N₂(e) ≤ B` for every `e ≠ 0` -/
theorem M3_le_pair (q B : ℕ) [Fact q.Prime] (hq2 : q ≠ 2)
    (hB : ∀ e : ZMod q, e ≠ 0 → N2 q (ordT q) e ≤ B) :
    M q 3 ≤ (1 + B) / (ordT q : ℝ) ^ 2 := by
  have hodd := (Fact.out : q.Prime).odd_of_ne_two hq2
  have hd : 0 < ordT q := ordT_pos hodd
  have hdr : (0 : ℝ) < ordT q := by exact_mod_cast hd
  unfold M
  apply sup'_le; intro r _
  unfold conv
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hc := count3_le q r
  have hsum : ∑ c : Fin (ordT q), N2 q (ordT q) (r - 2 ^ (c : ℕ)) ≤ ordT q + ordT q * B := by
    have hN0 : N2 q (ordT q) 0 ≤ ordT q := by
      unfold N2
      calc _ ≤ (univ.filter (fun p : Fin (ordT q) × Fin (ordT q) => (2 : ZMod q) ^ (p.1 : ℕ) + 2 ^ (p.2 : ℕ) = 0)).card := le_rfl
        _ ≤ (univ : Finset (Fin (ordT q))).card := by
            apply card_le_card_of_injOn (fun p => p.1)
            · intro p _; exact mem_coe.mpr (mem_univ _)
            · intro p hp p' hp' h
              rw [mem_coe, mem_filter] at hp hp'
              have e1 : (2 : ZMod q) ^ (p.2 : ℕ) = 2 ^ (p'.2 : ℕ) := by
                have := hp.2.trans hp'.2.symm; simp only at h; rw [h] at this; linear_combination this
              exact Prod.ext h (Fin.ext (two_pow_inj q hq2 p.2.isLt p'.2.isLt e1))
        _ = ordT q := by simp
    by_cases hex : ∃ c₀ : Fin (ordT q), r = 2 ^ (c₀ : ℕ)
    · obtain ⟨c₀, hc₀⟩ := hex
      rw [← add_sum_erase _ _ (mem_univ c₀)]
      have h1 : N2 q (ordT q) (r - 2 ^ (c₀ : ℕ)) ≤ ordT q := by rw [hc₀, sub_self]; exact hN0
      have h2 : ∑ c ∈ univ.erase c₀, N2 q (ordT q) (r - 2 ^ (c : ℕ)) ≤ ∑ c ∈ univ.erase c₀, B := by
        apply sum_le_sum; intro c hc
        apply hB
        intro h0
        have : (2 : ZMod q) ^ (c : ℕ) = 2 ^ (c₀ : ℕ) := by rw [← hc₀]; linear_combination -h0
        exact (ne_of_mem_erase hc) (Fin.ext (two_pow_inj q hq2 c.isLt c₀.isLt this))
      have h3 : ∑ c ∈ univ.erase c₀, B ≤ ordT q * B := by
        rw [sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ ((card_erase_le).trans (by simp))
      omega
    · push_neg at hex
      have : ∑ c : Fin (ordT q), N2 q (ordT q) (r - 2 ^ (c : ℕ)) ≤ ∑ _c : Fin (ordT q), B :=
        sum_le_sum (fun c _ => hB _ (fun h0 => hex c (by linear_combination h0)))
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
  have : ((univ.filter (fun a : Fin 3 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card : ℝ) ≤
      ordT q + ordT q * B := by exact_mod_cast hc.trans hsum
  calc ((univ.filter (fun a : Fin 3 → Fin (ordT q) => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card : ℝ) *
        (ordT q : ℝ) ^ 2 ≤ (ordT q + ordT q * B) * (ordT q : ℝ) ^ 2 := mul_le_mul_of_nonneg_right this (by positivity)
    _ = (1 + B) * (ordT q : ℝ) ^ 3 := by ring

theorem card_fin_eq_countP (d : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter (fun a : Fin d => P a)).card = (List.range d).countP (fun i => decide (P i)) := by
  have h1 : (univ.filter (fun a : Fin d => P a)).card = ((range d).filter P).card := by
    apply card_bij (fun (a : Fin d) _ => (a : ℕ))
    · intro a ha; rw [mem_filter] at ha ⊢; exact ⟨mem_range.mpr a.isLt, ha.2⟩
    · intro a _ b _ h; exact Fin.ext h
    · intro b hb; rw [mem_filter, mem_range] at hb
      exact ⟨⟨b, hb.1⟩, by rw [mem_filter]; exact ⟨mem_univ _, hb.2⟩, rfl⟩
  rw [h1, card_def, filter_val, ← Multiset.countP_eq_card_filter]
  simp [range, Multiset.range, Multiset.coe_countP]

/-- repeated squaring modulo `q` -/
def sqIt (q : ℕ) : ℕ → ℕ → ℕ
  | 0, y => y
  | n + 1, y => sqIt q n (y * y % q)

lemma sqIt_cast (q : ℕ) : ∀ n y, ((sqIt q n y : ℕ) : ZMod q) = (y : ZMod q) ^ (2 ^ n)
  | 0, y => by simp [sqIt]
  | n + 1, y => by
    rw [sqIt, sqIt_cast q n, ZMod.natCast_mod, pow_succ, pow_mul]; push_cast; ring

lemma sqIt_lt (q : ℕ) (hq : 0 < q) : ∀ n y, y < q → sqIt q n y < q
  | 0, y, h => h
  | n + 1, y, _ => sqIt_lt q hq n _ (Nat.mod_lt _ hq)

/-- the powers `2^i mod q`, `i < d` -/
def pwL (q d : ℕ) : List ℕ := (List.range d).map (fun i => 2 ^ i % q)

/-- the pair checker -/
def pairOK (q d n B : ℕ) : Bool :=
  (pwL q d).all fun u => (pwL q d).all fun v =>
    (u + v) % q == 0 || decide ((pwL q d).countP (fun w => sqIt q n ((u + v + q - w) % q) == 1) ≤ B)

theorem N2_le_of_pairOK (q n B : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hd : ordT q = 2 ^ n)
    (hok : pairOK q (ordT q) n B = true) : ∀ e : ZMod q, e ≠ 0 → N2 q (ordT q) e ≤ B := by
  intro e he
  have hqpos : 0 < q := (Fact.out : q.Prime).pos
  have hq1 : 1 < q := (Fact.out : q.Prime).one_lt
  by_cases h0 : N2 q (ordT q) e = 0
  · omega
  obtain ⟨⟨x, y⟩, hxy⟩ := card_pos.mp (Nat.pos_of_ne_zero h0)
  rw [mem_filter] at hxy
  have hxy' : (2 : ZMod q) ^ (x : ℕ) + 2 ^ (y : ℕ) = e := hxy.2
  unfold pairOK at hok
  rw [List.all_eq_true] at hok
  have hu : 2 ^ (x : ℕ) % q ∈ pwL q (ordT q) := List.mem_map.mpr ⟨x, List.mem_range.mpr x.isLt, rfl⟩
  have hv : 2 ^ (y : ℕ) % q ∈ pwL q (ordT q) := List.mem_map.mpr ⟨y, List.mem_range.mpr y.isLt, rfl⟩
  have hc := hok _ hu
  rw [List.all_eq_true] at hc
  have hc2 := hc _ hv
  set u := 2 ^ (x : ℕ) % q
  set v := 2 ^ (y : ℕ) % q
  have hucast : (u : ZMod q) = 2 ^ (x : ℕ) := by simp [u, ZMod.natCast_mod]
  have hvcast : (v : ZMod q) = 2 ^ (y : ℕ) := by simp [v, ZMod.natCast_mod]
  have hult : u < q := Nat.mod_lt _ hqpos
  clear_value u v
  have hnz : ¬ ((u + v) % q == 0) = true := by
    intro h
    simp only [beq_iff_eq] at h
    apply he
    rw [← hxy', ← hucast, ← hvcast, ← Nat.cast_add, ← ZMod.natCast_mod, h, Nat.cast_zero]
  simp only [Bool.or_eq_true, hnz, false_or, decide_eq_true_eq] at hc2
  simp only [Bool.false_eq_true, false_or] at hc2
  have hstep : N2 q (ordT q) e ≤ (univ.filter (fun a : Fin (ordT q) => (e - 2 ^ (a : ℕ)) ^ (ordT q) = 1)).card := by
    unfold N2
    apply card_le_card_of_injOn (fun p => p.1)
    · intro p hp
      rw [mem_coe, mem_filter] at hp
      rw [mem_coe, mem_filter]
      refine ⟨mem_univ _, ?_⟩
      have : e - 2 ^ (p.1 : ℕ) = 2 ^ (p.2 : ℕ) := by rw [← hp.2]; ring
      rw [this, ← pow_mul, mul_comm, pow_mul, two_pow_ordT, one_pow]
    · intro p hp p' hp' h
      rw [mem_coe, mem_filter] at hp hp'
      have e1 : (2 : ZMod q) ^ (p.2 : ℕ) = 2 ^ (p'.2 : ℕ) := by
        have := hp.2.trans hp'.2.symm; simp only at h; rw [h] at this; linear_combination this
      exact Prod.ext h (Fin.ext (two_pow_inj q hq2 p.2.isLt p'.2.isLt e1))
  refine hstep.trans (le_trans (le_of_eq ?_) hc2)
  rw [card_fin_eq_countP (ordT q) (fun a => (e - 2 ^ a) ^ ordT q = 1), pwL, List.countP_map]
  apply List.countP_congr
  intro a ha
  simp only [Function.comp, decide_eq_true_eq, beq_iff_eq]
  have hw : 2 ^ a % q < q := Nat.mod_lt _ hqpos
  have hsub : ((u + v + q - 2 ^ a % q : ℕ) : ZMod q) = (u : ZMod q) + v + q - ((2 ^ a % q : ℕ) : ZMod q) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcast : (((u + v + q - 2 ^ a % q) % q : ℕ) : ZMod q) = e - 2 ^ a := by
    rw [ZMod.natCast_mod, hsub, ZMod.natCast_self, ZMod.natCast_mod, hucast, hvcast, ← hxy']; push_cast; ring
  have hval : ((sqIt q n ((u + v + q - 2 ^ a % q) % q) : ℕ) : ZMod q) = (e - 2 ^ a) ^ ordT q := by
    rw [sqIt_cast, hcast, hd]
  have hlt : sqIt q n ((u + v + q - 2 ^ a % q) % q) < q := sqIt_lt q hqpos n _ (Nat.mod_lt _ hqpos)
  constructor
  · intro h
    rw [← hval] at h
    have h1 : ((sqIt q n ((u + v + q - 2 ^ a % q) % q) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [h, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq1] at h1
    exact h1
  · intro h; rw [← hval, h, Nat.cast_one]

/-- exact bound from a fiber count -/
theorem M_le_of_counts (q d B : ℕ) [NeZero q] (hd : ordT q = d)
    (h : ∀ r : ZMod q, (univ.filter (fun a : Fin 3 → Fin d => (((∑ i, 2 ^ (a i : ℕ) : ℕ)) : ZMod q) = r)).card ≤ B) :
    M q 3 ≤ B / (d : ℝ) ^ 3 := by
  subst hd
  unfold M
  apply sup'_le; intro r _
  unfold conv
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast h r

/-- the pair bound in checker form -/
theorem M3_le_of_pairOK (q n B : ℕ) [Fact q.Prime] (hq2 : q ≠ 2) (hd : ordT q = 2 ^ n)
    (hok : pairOK q (2 ^ n) n B = true) : M q 3 ≤ (1 + B) / ((2 ^ n : ℕ) : ℝ) ^ 2 := by
  have h := M3_le_pair q B hq2 (N2_le_of_pairOK q n B hq2 hd (by rw [hd]; exact hok))
  rw [hd] at h; exact h

end E7.FermatM3
