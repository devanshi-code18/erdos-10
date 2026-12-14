import E3.Head

/-!
# Tail primes

* `prog_sum_le_bc`: progression sums modulo an odd prime via Bourgain–Chang (one prime,
  `δ = 1/2`) with period reduction.
* `card_box_hit_le_of_ord_ge`: a prime with `ord_q(2) ≥ H` hits at most `H^{K-1}` box tuples.
* `card_box_hit_le_atom`: a prime with `ord_q(2) = d < H` hits at most `(2H)^K (1/q + C d^{-A})`
  box tuples (atom lemma).
-/

namespace E3

open Finset

lemma primeFactorsList_length_prime {q : ℕ} (hq : q.Prime) : (Nat.primeFactorsList q).length = 1 := by
  rw [Nat.primeFactorsList_prime hq]; rfl

lemma primeFactors_prime {q : ℕ} (hq : q.Prime) : q.primeFactors = {q} := Nat.Prime.primeFactors hq

lemma coprime_two_pow {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (n : ℕ) : Nat.Coprime (2 ^ n) q := by
  apply Nat.Coprime.pow_left
  exact (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)

/-- Order of `2^L` modulo `q`: at least `ord_q(2)/L`. -/
lemma ord_two_pow_ge (q L : ℕ) (hL : 0 < L) :
    (ord2 q : ℝ) / L ≤ (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, orderOf_pow' (2 : ZMod q) (by omega)]
  unfold ord2
  set d := orderOf (2 : ZMod q)
  have hg : Nat.gcd d L ∣ d := Nat.gcd_dvd_left d L
  have hgL : Nat.gcd d L ≤ L := Nat.le_of_dvd hL (Nat.gcd_dvd_right d L)
  rcases Nat.eq_zero_or_pos (Nat.gcd d L) with h0 | hgpos
  · rw [Nat.gcd_eq_zero_iff] at h0; omega
  rw [Nat.cast_div hg (by exact_mod_cast hgpos.ne')]
  exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hgpos) (by exact_mod_cast hgL)

/-- **Progression sums modulo an odd prime** (Bourgain–Chang, one prime, `δ = 1/2`, with period
reduction): with `T = ord_q(2^L)` and `n = progLen H L c`, if `√q < T` then for `1 ≤ ξ < q`,
`|∑_{a ∈ prog} e_q(ξ2^a)| ≤ n T^{-ε} + n^{1-ε} + √q`. -/
lemma prog_sum_le_bc (hBC : BourgainChangCor45) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ ∀ (q H L c ξ : ℕ), q.Prime → q ≠ 2 → 0 < L → ξ ∈ Ico 1 q →
      (q : ℝ) ^ (1 / 2 : ℝ) < orderOf ((2 ^ L : ℕ) : ZMod q) →
      ‖∑ a ∈ prog H L c, eN q (ξ * 2 ^ a : ℤ)‖
        ≤ (progLen H L c : ℝ) * (orderOf ((2 ^ L : ℕ) : ZMod q) : ℝ) ^ (-ε)
          + (progLen H L c : ℝ) ^ (1 - ε) + (q : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨ε, hε, hε2, hred⟩ := bc_period_reduction hBC (1 / 2) (by norm_num) 2
  refine ⟨ε, hε, hε2, ?_⟩
  intro q H L c ξ hq hq2 hL hξ hT
  rw [prog_sum_eq H L c q hL ξ, geom_sum_eq_orbitSum q (2 ^ L) _ _ hq.ne_zero (coprime_two_pow hq hq2 L)]
  apply hred q (2 ^ L) hq.one_lt (by rw [primeFactorsList_length_prime hq]; norm_num)
    (coprime_two_pow hq hq2 L)
  · intro p hp
    rw [primeFactors_prime hq, Finset.mem_singleton] at hp
    subst hp; exact hT
  · refine Nat.coprime_mul_iff_left.2 ⟨Nat.coprime_mul_iff_left.2 ⟨?_, coprime_two_pow hq hq2 c⟩,
      Nat.Coprime.pow_left _ (coprime_two_pow hq hq2 L)⟩
    simp only [mem_Ico] at hξ
    exact ((Nat.Prime.coprime_iff_not_dvd hq).2
      (fun h => absurd (Nat.le_of_dvd (by omega) h) (by omega))).symm

/-! ## Big primes -/

lemma two_pow_eq_iff {q : ℕ} (hq : Nat.Coprime 2 q) {x y : ℕ} :
    ((2 : ZMod q) ^ x = 2 ^ y) ↔ x ≡ y [MOD ord2 q] := by
  unfold ord2
  set u := ZMod.unitOfCoprime 2 hq
  have hu : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by simp [u]
  rw [← hu, orderOf_units, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, Units.val_inj]
  exact pow_eq_pow_iff_modEq

/-- A prime with `ord_q(2) ≥ H` hits at most `H^{K-1}` tuples of `[0,H)^{K}` (given the other
exponents, at most one value of the first one works). -/
lemma card_box_hit_le_of_ord_ge (k H q : ℕ) (hq : Nat.Coprime 2 q) (r : ℕ → ℕ) (hord : H ≤ ord2 q) :
    ((box (k + 1) H).filter (hit q r)).card ≤ H ^ k := by
  have hcard : (box k H).card = H ^ k := by simp [box, Fintype.card_piFinset]
  rw [← hcard]
  refine Finset.card_le_card_of_injOn (fun a => Fin.tail a) ?_ ?_
  · intro a ha
    simp only [coe_filter, Set.mem_setOf_eq, box, Fintype.mem_piFinset, mem_range] at ha
    simp only [box, mem_coe, Fintype.mem_piFinset, mem_range]
    intro i; exact ha.1 i.succ
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_setOf_eq, box, Fintype.mem_piFinset, mem_range, hit] at ha hb
    simp only at hab
    have h0 : a 0 = b 0 := by
      have e1 := ha.2; have e2 := hb.2
      rw [← e2, ← ZMod.natCast_eq_natCast_iff', Fin.sum_univ_succ, Fin.sum_univ_succ] at e1
      have hs : ∀ i : Fin k, a i.succ = b i.succ := fun i => congrFun hab i
      simp only [hs] at e1
      push_cast at e1
      have hpow : (2 : ZMod q) ^ (a 0) = 2 ^ (b 0) := by linear_combination e1
      rw [two_pow_eq_iff hq] at hpow
      have ha0 := ha.1 0; have hb0 := hb.1 0
      exact Nat.ModEq.eq_of_lt_of_lt hpow (by omega) (by omega)
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, hab, h0]

open Classical in
/-- The residue tuples modulo `d = ord_q(2)` that hit `q` inject into the tuples of the subgroup
`⟨2⟩` whose sum is `r_q`. -/
lemma card_res_hit_le (K q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (r : ℕ → ℕ) :
    haveI : NeZero q := ⟨hq.ne_zero⟩
    ((resTuples K (ord2 q)).filter (hit q r)).card ≤
      (Finset.univ.filter (fun h : Fin K → Subgroup.zpowers
          (ZMod.unitOfCoprime 2 ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))) =>
        ∑ i, (((1 * (h i : (ZMod q)ˣ) : (ZMod q)ˣ)) : ZMod q) = (r q : ZMod q))).card := by
  haveI : NeZero q := ⟨hq.ne_zero⟩
  set u := ZMod.unitOfCoprime 2 ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have hu : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by simp [u]
  have hord : orderOf u = ord2 q := by unfold ord2; rw [← hu, orderOf_units]
  refine Finset.card_le_card_of_injOn
    (fun c => fun i => (⟨u ^ (c i), Subgroup.npow_mem_zpowers u (c i)⟩ : Subgroup.zpowers u)) ?_ ?_
  · intro c hc
    simp only [coe_filter, Set.mem_setOf_eq, hit] at hc
    simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, one_mul]
    have h := hc.2
    rw [← ZMod.natCast_eq_natCast_iff'] at h
    rw [← h]; push_cast
    refine sum_congr rfl (fun i _ => ?_)
    rw [hu]
  · intro c hc c' hc' hcc
    simp only [coe_filter, Set.mem_setOf_eq, resTuples, Fintype.mem_piFinset, mem_range] at hc hc'
    funext i
    have h1 := congrFun hcc i
    simp only [Subtype.mk.injEq] at h1
    exact pow_injOn_Iio_orderOf (by rw [Set.mem_Iio, hord]; exact hc.1 i)
      (by rw [Set.mem_Iio, hord]; exact hc'.1 i) h1

/-- **Big primes of order `d < H`** (atom lemma): `q` hits at most `(2H)^K (1/q + C_A d^{-A})`
tuples of `[0,H)^K`. -/
lemma card_box_hit_le_atom (hAtom : AtomLemma) (A : ℝ) (hA : 2 < A) :
    ∃ (K_A : ℕ) (C_A : ℝ), Even K_A ∧ ∀ K : ℕ, K_A ≤ K → Even K →
      ∀ (H q : ℕ) (r : ℕ → ℕ), q.Prime → q ≠ 2 → 2 ≤ ord2 q → ord2 q ≤ H →
        (((box K H).filter (hit q r)).card : ℝ)
          ≤ (2 * H : ℝ) ^ K * (1 / q + C_A * (ord2 q : ℝ) ^ (-A)) := by
  obtain ⟨K_A, C_A, hKA, hat⟩ := hAtom A hA
  refine ⟨K_A, C_A, hKA, fun K hK hKe H q r hq hq2 hd2 hdH => ?_⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  have hres := card_res_hit_le K q hq hq2 r
  set d := ord2 q with hd
  have hdpos : 0 < d := by omega
  set u := ZMod.unitOfCoprime 2 ((Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2))
  have hu : ((u : (ZMod q)ˣ) : ZMod q) = 2 := by simp [u]
  have hord : orderOf u = d := by rw [hd]; unfold ord2; rw [← hu, orderOf_units]
  have hcardG : Nat.card (Subgroup.zpowers u) = d := by rw [Nat.card_zpowers, hord]
  -- atom lemma for G = ⟨2⟩, x_i = 1
  have hAt := (hat q hq hq2 (Subgroup.zpowers u) (by rw [hcardG]; exact hd2) K hK hKe
    (fun _ => 1) (r q : ZMod q)).1
  rw [hcardG] at hAt
  -- box count via cells modulo d
  have hsplit := card_filter_box_eq_sum K H d hdpos (hit q r)
  have hcell : ∀ c ∈ resTuples K d, ((cell K H d c).filter (hit q r)).card
      = if hit q r c then (cell K H d c).card else 0 := by
    intro c hc
    have hinv : ∀ a ∈ cell K H d c, (hit q r a ↔ hit q r c) := by
      intro a ha
      rw [mem_cell hdpos hc] at ha
      have hci : ∀ i, c i < d := by
        simp only [resTuples, Fintype.mem_piFinset, mem_range] at hc; exact hc
      exact hit_congr_of_ord_dvd (dvd_refl _) a c
        (fun i => by rw [show a i % d = c i from congrFun ha.2 i, Nat.mod_eq_of_lt (hci i)]) (r q)
    split_ifs with h
    · congr 1; exact filter_true_of_mem (fun a ha => (hinv a ha).2 h)
    · rw [card_eq_zero, filter_eq_empty_iff]; intro a ha; rw [hinv a ha]; exact h
  rw [sum_congr rfl hcell, ← sum_filter] at hsplit
  have hcellle : ∀ c ∈ (resTuples K d).filter (hit q r), (cell K H d c).card ≤ (H / d + 1) ^ K := by
    intro c _
    rw [card_cell K H d hdpos]
    calc ∏ i, progLen H d (c i) ≤ ∏ _i : Fin K, (H / d + 1) :=
          prod_le_prod' (fun i _ => progLen_le H d (c i) hdpos)
      _ = (H / d + 1) ^ K := by simp
  have h1 : ((box K H).filter (hit q r)).card ≤ ((resTuples K d).filter (hit q r)).card * (H / d + 1) ^ K := by
    rw [hsplit]
    have := Finset.sum_le_card_nsmul _ _ _ hcellle
    simpa [smul_eq_mul] using this
  have h2 : ((H / d + 1 : ℕ) : ℝ) * d ≤ 2 * H := by
    have h4 : (H / d + 1) * d ≤ H + d := by
      rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self H d) d
    have h3 : (H / d + 1) * d ≤ 2 * H := by omega
    exact_mod_cast h3
  have hdR : (0 : ℝ) < d := by exact_mod_cast hdpos
  calc (((box K H).filter (hit q r)).card : ℝ)
      ≤ ((resTuples K d).filter (hit q r)).card * ((H / d + 1 : ℕ) : ℝ) ^ K := by exact_mod_cast h1
    _ ≤ ((d : ℝ) ^ K * (1 / q + C_A * (d : ℝ) ^ (-A))) * ((H / d + 1 : ℕ) : ℝ) ^ K := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        have := (div_le_iff₀ (by positivity)).1 hAt
        have hres' := (Nat.cast_le (α := ℝ)).2 hres
        convert hres'.trans this using 1
        ring
    _ = (((H / d + 1 : ℕ) : ℝ) * d) ^ K * (1 / q + C_A * (d : ℝ) ^ (-A)) := by rw [mul_pow]; ring
    _ ≤ (2 * H : ℝ) ^ K * (1 / q + C_A * (d : ℝ) ^ (-A)) := by
        have hB : 0 ≤ 1 / (q : ℝ) + C_A * (d : ℝ) ^ (-A) := by
          have := (div_le_iff₀ (by positivity)).1 hAt
          have h0 : (0 : ℝ) ≤ (Finset.univ.filter (fun h : Fin K → Subgroup.zpowers u =>
            ∑ i, (((1 * (h i : (ZMod q)ˣ) : (ZMod q)ˣ)) : ZMod q) = (r q : ZMod q))).card := by positivity
          have hdK : (0 : ℝ) < (d : ℝ) ^ K := by positivity
          nlinarith
        apply mul_le_mul_of_nonneg_right _ hB
        exact pow_le_pow_left₀ (by positivity) h2 K

end E3
