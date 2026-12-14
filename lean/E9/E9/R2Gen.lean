
import E9.Pock

/-!
# Paper v22, Proposition 10.9 `prop:barriers-r2data`: the generic checker

`r2 q d c = #{(i, j) ∈ [0, d)² : 2^i + 2^j ≡ c (mod q)}` (same definition as `Erdos10.E2.R2.r2`).
For a prime `q` with `ord_q(2) = d` and `c ≢ 0`, write `2^i + 2^j = 2^j (1 + 2^k)` with
`k = i - j mod d`. The map `(i, j) ↦ k` is injective on the solutions, and `(1 + 2^k)^d ≡ c^d`.
Hence `r2 q d c ≤ #{k < d : 1 + 2^k ≢ 0, (1 + 2^k)^d ≡ c^d}`, the multiplicity of one value in the
list `vals q d = [(1 + 2^k)^d mod q : k < d, 1 + 2^k ≢ 0]` (`r2_le_of_classOK`). This replaces the
`d⁴` pair-sum count of the `d ≤ 24` piece by `d` modular powers and a `d²` multiplicity check.

`primPart d es = (2^d - 1) / gcd(2^d - 1, ∏_{e ∈ es} (2^e - 1))`: every prime `q` with
`ord_q(2) = d` divides it when `0 < e < d` for all `e ∈ es` (`dvd_primPart`).
-/

namespace Erdos10.E9.R2

open Mathlib.Tactic.Primality (powMod powMod_def)
open Erdos10.E9.Pock

/-- The pair sums `2^i + 2^j mod q`, `i, j < d` (as in `Erdos10.E2.R2.sums`). -/
def sums (q d : ℕ) : List ℕ :=
  (List.range d).flatMap fun i => (List.range d).map fun j => (2 ^ i + 2 ^ j) % q

/-- `r₂(c)` in exponent form (as in `Erdos10.E2.R2.r2`). -/
def r2 (q d c : ℕ) : ℕ := (sums q d).count c

/-- The coset labels `(1 + 2^k)^d mod q` of the nonzero `1 + 2^k`, `k < d`. -/
def vals (q d : ℕ) : List ℕ :=
  ((List.range d).filter fun k => (1 + 2 ^ k) % q != 0).map fun k => powMod (1 + 2 ^ k) d q

/-- Every label occurs at most `B` times. -/
def classOK (q d B : ℕ) : Bool := (vals q d).all fun v => decide ((vals q d).count v ≤ B)

theorem card_filter_list {L : List ℕ} (hL : L.Nodup) (P : ℕ → Bool) :
    (L.filter P).length = (L.toFinset.filter (fun x => P x = true)).card := by
  rw [← List.toFinset_card_of_nodup (hL.filter P), List.toFinset_filter]

theorem count_sums (q d c : ℕ) :
    r2 q d c = ((Finset.range d ×ˢ Finset.range d).filter
      fun p : ℕ × ℕ => (2 ^ p.1 + 2 ^ p.2) % q = c).card := by
  have hs : sums q d = (List.range d ×ˢ List.range d).map
      (fun p : ℕ × ℕ => (2 ^ p.1 + 2 ^ p.2) % q) := by
    simp only [sums, SProd.sprod, List.product, List.map_flatMap, List.map_map, Function.comp_def]
  have hnd : (List.range d ×ˢ List.range d).Nodup := List.Nodup.product List.nodup_range List.nodup_range
  have hfin : (List.range d ×ˢ List.range d).toFinset = Finset.range d ×ˢ Finset.range d := by
    ext ⟨a, b⟩; simp [List.mem_product]
  rw [r2, hs, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, hfin]
  congr 1

theorem count_vals (q d v : ℕ) :
    (vals q d).count v = ((Finset.range d).filter
      fun k => (1 + 2 ^ k) % q ≠ 0 ∧ powMod (1 + 2 ^ k) d q = v).card := by
  rw [vals, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter, List.filter_filter,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range]
  congr 1; ext k; simp [and_comm]

theorem r2_le_of_classOK (q d B : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = d)
    (h : classOK q d B = true) (c : ℕ) (hc : c ≠ 0) : r2 q d c ≤ B := by
  have := Fact.mk hq
  rw [count_sums]
  set S := (Finset.range d ×ˢ Finset.range d).filter
      fun p : ℕ × ℕ => (2 ^ p.1 + 2 ^ p.2) % q = c with hS
  rcases S.eq_empty_or_nonempty with hSe | ⟨p0, hp0⟩
  · rw [hSe]; simp
  have hcq : c < q := by
    rw [hS, Finset.mem_filter] at hp0; rw [← hp0.2]; exact Nat.mod_lt _ hq.pos
  have hc0 : (c : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; intro hdc; exact hc (Nat.eq_zero_of_dvd_of_lt hdc hcq)
  have h2d : (2 : ZMod q) ^ d = 1 := hord ▸ pow_orderOf_eq_one 2
  set φ : ℕ × ℕ → ℕ := fun p => (p.1 + (d - p.2)) % d with hφ
  -- the key identity
  have key : ∀ p ∈ S, (c : ZMod q) = 2 ^ p.2 * (1 + 2 ^ φ p) := by
    intro p hp
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    obtain ⟨⟨hi, hj⟩, hpc⟩ := hp
    have e1 : (2 : ZMod q) ^ φ p = 2 ^ (p.1 + (d - p.2)) := by
      rw [hφ]; dsimp only; rw [← hord, pow_mod_orderOf]
    rw [e1, ← hpc, ZMod.natCast_mod]; push_cast
    rw [mul_add, mul_one, ← pow_add, show p.2 + (p.1 + (d - p.2)) = p.1 + d by omega, pow_add, h2d,
      mul_one, add_comm]
  have hdpos : 0 < d := by
    rw [hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp0; omega
  set T := (Finset.range d).filter
      fun k => (1 + 2 ^ k) % q ≠ 0 ∧ powMod (1 + 2 ^ k) d q = powMod c d q with hT
  have hST : S.card ≤ T.card := by
    apply Finset.card_le_card_of_injOn φ
    · intro p hp
      have hk := key p hp
      simp only [Finset.mem_coe, hT, Finset.mem_filter, Finset.mem_range]
      refine ⟨Nat.mod_lt _ hdpos, ?_, ?_⟩
      · intro h0
        have : ((1 + 2 ^ φ p : ℕ) : ZMod q) = 0 := by
          rw [← ZMod.natCast_mod, h0]; simp
        push_cast at this
        rw [this, mul_zero] at hk; exact hc0 hk
      · rw [powMod_def, powMod_def, ← ZMod.natCast_eq_natCast_iff']
        push_cast
        rw [hk, mul_pow, ← pow_mul, mul_comm p.2 d, pow_mul, h2d, one_pow, one_mul]
    · intro p hp p' hp' hpp
      have hk := key p hp
      have hk' := key p' hp'
      rw [Finset.mem_coe, hS, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp hp'
      have hu : (1 + 2 ^ φ p : ZMod q) ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hk; exact hc0 hk
      have hj : p.2 = p'.2 := by
        have : (2 : ZMod q) ^ p.2 = 2 ^ p'.2 := by
          have := hk.symm.trans hk'
          rw [← hpp] at this
          exact mul_right_cancel₀ hu this
        exact pow_injOn_Iio_orderOf (by rw [hord]; exact hp.1.2) (by rw [hord]; exact hp'.1.2) this
      have hi : p.1 = p'.1 := by
        have h1 : (c : ZMod q) = 2 ^ p.1 + 2 ^ p.2 := by rw [← hp.2, ZMod.natCast_mod]; push_cast; rfl
        have h1' : (c : ZMod q) = 2 ^ p'.1 + 2 ^ p'.2 := by
          rw [← hp'.2, ZMod.natCast_mod]; push_cast; rfl
        have : (2 : ZMod q) ^ p.1 = 2 ^ p'.1 := by
          have := h1.symm.trans h1'; rw [hj] at this; exact add_right_cancel this
        exact pow_injOn_Iio_orderOf (by rw [hord]; exact hp.1.1) (by rw [hord]; exact hp'.1.1) this
      exact Prod.ext hi hj
  refine hST.trans ?_
  rcases T.eq_empty_or_nonempty with hTe | ⟨k0, hk0⟩
  · rw [hTe]; simp
  have hTc : T.card = (vals q d).count (powMod c d q) := by rw [count_vals]
  rw [hTc]
  have hmem : powMod c d q ∈ vals q d := by
    rw [hT, Finset.mem_filter, Finset.mem_range] at hk0
    rw [vals, List.mem_map]
    exact ⟨k0, by simp [hk0.1, hk0.2.1], hk0.2.2⟩
  have := List.all_eq_true.mp h _ hmem
  simpa using this

/-- `primPart d es = (2^d - 1) / gcd(2^d - 1, ∏_{e ∈ es} (2^e - 1))`. -/
def primPart (d : ℕ) (es : List ℕ) : ℕ :=
  (2 ^ d - 1) / Nat.gcd (2 ^ d - 1) ((es.map fun e => 2 ^ e - 1).prod)

theorem dvd_of_order (q d : ℕ) (hord : orderOf (2 : ZMod q) = d) : q ∣ 2 ^ d - 1 := by
  have h1 : (2 : ZMod q) ^ d = 1 := hord ▸ pow_orderOf_eq_one 2
  have : (((2 ^ d - 1 : ℕ)) : ZMod q) = 0 := by
    rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; rw [h1, sub_self]
  exact (ZMod.natCast_eq_zero_iff _ _).mp this

theorem dvd_primPart (q d : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = d) (es : List ℕ)
    (hes : ∀ e ∈ es, 0 < e ∧ e < d) : q ∣ primPart d es := by
  have hN := dvd_of_order q d hord
  have hnot : ¬ q ∣ (es.map fun e => 2 ^ e - 1).prod := by
    intro hdvd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hdvd
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    have h1 : (2 : ZMod q) ^ e = 1 := by
      have : (((2 ^ e - 1 : ℕ)) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hqx
      rw [Nat.cast_sub Nat.one_le_two_pow] at this; push_cast at this
      exact sub_eq_zero.mp this
    have := Nat.le_of_dvd (hes e he).1 (hord ▸ orderOf_dvd_of_pow_eq_one h1)
    have := (hes e he).2; omega
  set g := Nat.gcd (2 ^ d - 1) ((es.map fun e => 2 ^ e - 1).prod)
  have hg : ¬ q ∣ g := fun h => hnot (h.trans (Nat.gcd_dvd_right _ _))
  have hNg : 2 ^ d - 1 = g * primPart d es := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  rw [hNg] at hN
  exact ((Nat.Prime.dvd_mul hq).mp hN).resolve_left hg

/-- The full check for one `d`: `es` are exponents in `(0, d)`, `primPart d es = ∏ fs`, the
certificates `certs` prove every `f ∈ fs` prime, and each `f ∈ fs` is `< d²`, or `< d⁴` with
labels of multiplicity `≤ 17`, or has labels of multiplicity `≤ 11`. -/
def dCheck (d : ℕ) (es fs : List ℕ) (certs : List (ℕ × ℕ × List ℕ)) : Bool :=
  (es.all fun e => 0 < e && e < d) && primPart d es == fs.prod && checkCerts certs [] &&
    (fs.all fun f => f == 2 || (certs.map (·.1)).contains f) &&
    fs.all fun f => decide (f < d ^ 2) || (decide (f < d ^ 4) && classOK f d 17) || classOK f d 11

theorem bound_of_dCheck {d : ℕ} {es fs : List ℕ} {certs : List (ℕ × ℕ × List ℕ)}
    (h : dCheck d es fs certs = true) (q : ℕ) (hq : q.Prime) (hord : orderOf (2 : ZMod q) = d) :
    (d ^ 2 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 17) ∧ (d ^ 4 ≤ q → ∀ c, c ≠ 0 → r2 q d c ≤ 11) := by
  simp only [dCheck, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨⟨⟨hes, hprod⟩, hcerts⟩, hfs⟩, hbd⟩ := h
  have hpr := prime_of_checkCerts certs [] (by simp) hcerts
  have hfsp : ∀ f ∈ fs, f.Prime := by
    intro f hf
    rcases hfs f hf with rfl | hm
    · exact Nat.prime_two
    · exact hpr f (by simpa using hm)
  have hqd := dvd_primPart q d hq hord es hes
  rw [hprod] at hqd
  have hqf := mem_of_dvd_prod hq fs hfsp hqd
  rcases hbd q hqf with (hlt | ⟨hlt4, hok⟩) | hok
  · refine ⟨fun h => absurd h (by omega), fun h => absurd h ?_⟩
    have : d ^ 2 ≤ d ^ 4 := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · simp
      · exact Nat.pow_le_pow_right hd (by norm_num)
    omega
  · exact ⟨fun _ => r2_le_of_classOK q d 17 hq hord hok, fun h => absurd h (by omega)⟩
  · exact ⟨fun _ c hc => (r2_le_of_classOK q d 11 hq hord hok c hc).trans (by norm_num),
      fun _ => r2_le_of_classOK q d 11 hq hord hok⟩

end Erdos10.E9.R2
