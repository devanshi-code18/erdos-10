import E3.HeadInputs

/-!
# Theorem 10.20 (3b), upper half: the two-prime bound `U(B_p B_q) ≪ 1/(pq)`

From `BourgainArbitrary` (Bourgain, J. Anal. Math. 97 (2005); as stated in Kim, arXiv:1509.03768,
Theorem 2.3) by Fourier inversion modulo `pq`, splitting the nonzero frequencies by conductor
(`p`, `q` or `pq`).

* `sum_range_two_pow_le`: for odd `m`, `(k, m) = 1`, `ord_m 2 ∣ M` and `ord_m 2 > m^{1/20}`:
  `|∑_{a<M} e_m(k 2^a)| ≤ M m^{-δ}`.
* `card_box_two_hit_le`: for distinct dense odd primes `p, q` (`p < ord_p(2)^{10}`) and
  `ord_p 2, ord_q 2 ∣ M`, at most `4 M^K/(pq)` tuples of `[0,M)^K` hit both, once `Kδ ≥ 1`.
-/

namespace E3

namespace HU

open Finset

/-! ## Subgroup sums as orbit sums -/

lemma isUnit_two_of_odd {m : ℕ} (hm : Odd m) : IsUnit (2 : ZMod m) := by
  have : Nat.Coprime 2 m := (Nat.coprime_two_left).2 hm
  have h := (ZMod.isUnit_iff_coprime 2 m).2 this
  simpa using h

lemma orderOf_unit_two {m : ℕ} (hm : Odd m) :
    orderOf (isUnit_two_of_odd hm).unit = ord2 m := by
  unfold ord2
  rw [← orderOf_units, IsUnit.unit_spec]

lemma ord2_pos_of_odd {m : ℕ} [NeZero m] (hm : Odd m) : 0 < ord2 m := by
  rw [← orderOf_unit_two hm]; exact orderOf_pos _

lemma eN_two_pow_mod (m k j : ℕ) (hm : m ≠ 0) :
    eN m ((k * (2 ^ j % m) : ℕ) : ℤ) = eN m ((k * 2 ^ j : ℕ) : ℤ) := by
  apply eN_congr m hm
  push_cast
  rfl

open Classical in
/-- The subgroup sum over `⟨2⟩ ⊆ (ℤ/m)^×` is the orbit sum over one period. -/
lemma sum_zpowers_two {m : ℕ} [NeZero m] (hm : Odd m) (k : ℕ) :
    ∑ x ∈ (univ.filter (fun x : (ZMod m)ˣ => x ∈ Subgroup.zpowers (isUnit_two_of_odd hm).unit)),
      eN m ((k * (x : ZMod m).val : ℕ) : ℤ)
      = ∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ) := by
  set u := (isUnit_two_of_odd hm).unit
  have hu : (u : ZMod m) = 2 := IsUnit.unit_spec _
  have hT := orderOf_unit_two hm
  have hset : univ.filter (fun x : (ZMod m)ˣ => x ∈ Subgroup.zpowers u) = (range (orderOf u)).image (u ^ ·) := by
    ext x
    simp only [mem_filter, mem_univ, true_and]
    exact mem_zpowers_iff_mem_range_orderOf
  rw [hset, Finset.sum_image (fun i hi j hj h => pow_injOn_Iio_orderOf (by simpa using hi) (by simpa using hj) h), hT]
  refine sum_congr rfl (fun j _ => ?_)
  rw [Units.val_pow_eq_pow_val, hu]
  apply eN_congr m (NeZero.ne m)
  push_cast
  rw [ZMod.natCast_val, ZMod.cast_id', id]

lemma two_pow_add_ord_mod (m j : ℕ) : 2 ^ (j + ord2 m) % m = 2 ^ j % m := by
  apply pow_mod_ord
  simp

/-- The orbit sum over `[0, M)` is `M / T` times the sum over one period `T = ord_m 2`. -/
lemma sum_range_eq_mul_period (m k M : ℕ) (hm : m ≠ 0) (hT : ord2 m ∣ M) :
    ∑ a ∈ range M, eN m ((k * 2 ^ a : ℕ) : ℤ)
      = (M / ord2 m : ℕ) * ∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ) := by
  set T := ord2 m
  obtain ⟨c, rfl⟩ := hT
  have hper : ∀ j, eN m ((k * 2 ^ (j + T) : ℕ) : ℤ) = eN m ((k * 2 ^ j : ℕ) : ℤ) := by
    intro j
    rw [← eN_two_pow_mod m k (j + T) hm, two_pow_add_ord_mod, eN_two_pow_mod m k j hm]
  rcases Nat.eq_zero_or_pos T with hT0 | hTpos
  · simp [hT0]
  rw [Nat.mul_div_cancel_left c hTpos]
  have hshift : ∀ c x : ℕ, eN m ((k * 2 ^ (T * c + x) : ℕ) : ℤ) = eN m ((k * 2 ^ x : ℕ) : ℤ) := by
    intro c x
    induction c with
    | zero => simp
    | succ c ihc =>
      rw [show T * (c + 1) + x = (T * c + x) + T by ring, hper, ihc]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [hshift]
    push_cast; ring

/-- **Bourgain's bound on orbit sums.** -/
lemma sum_range_two_pow_le (hB : BourgainArbitrary) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (m : ℕ) [NeZero m], Odd m → (m : ℝ) ^ (1 / 20 : ℝ) < ord2 m →
      ∀ k M : ℕ, Nat.Coprime k m → ord2 m ∣ M →
        ‖∑ a ∈ range M, eN m ((k * 2 ^ a : ℕ) : ℤ)‖ ≤ M * (m : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ, hb⟩ := hB (1 / 20) (by norm_num)
  refine ⟨δ, hδ, fun m _ hm hord k M hk hdvd => ?_⟩
  have hTpos := ord2_pos_of_odd (m := m) hm
  set u := (isUnit_two_of_odd hm).unit
  have hcard : Nat.card (Subgroup.zpowers u) = ord2 m := by
    rw [Nat.card_zpowers, orderOf_unit_two hm]
  have h1 := hb m (Subgroup.zpowers u) (by rw [hcard]; exact hord) k hk
  rw [hcard] at h1
  classical
  have h2 := sum_zpowers_two hm k
  rw [sum_range_eq_mul_period m k M (NeZero.ne m) hdvd, norm_mul, Complex.norm_natCast]
  have h3 : ‖∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ)‖ ≤ (m : ℝ) ^ (-δ) * ord2 m := by
    rw [← h2]; convert h1.le using 3
  have hTr : (0 : ℝ) < ord2 m := by exact_mod_cast hTpos
  have hdiv : ((M / ord2 m : ℕ) : ℝ) * ord2 m = M := by
    exact_mod_cast Nat.div_mul_cancel hdvd
  calc ((M / ord2 m : ℕ) : ℝ) * ‖∑ j ∈ range (ord2 m), eN m ((k * 2 ^ j : ℕ) : ℤ)‖
      ≤ ((M / ord2 m : ℕ) : ℝ) * ((m : ℝ) ^ (-δ) * ord2 m) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = M * (m : ℝ) ^ (-δ) := by rw [← hdiv]; ring

/-! ## Orders modulo `pq` -/

lemma two_pow_eq_one_iff (m M : ℕ) : (2 : ZMod m) ^ M = 1 ↔ m ∣ 2 ^ M - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
  push_cast; rfl

lemma ord2_dvd_iff (m M : ℕ) : ord2 m ∣ M ↔ m ∣ 2 ^ M - 1 := by
  unfold ord2; rw [orderOf_dvd_iff_pow_eq_one, two_pow_eq_one_iff]

lemma ord2_mul_dvd {p q M : ℕ} (hpq : Nat.Coprime p q) (hp : ord2 p ∣ M) (hq : ord2 q ∣ M) :
    ord2 (p * q) ∣ M := by
  rw [ord2_dvd_iff] at hp hq ⊢
  exact hpq.mul_dvd_of_dvd_of_dvd hp hq

lemma ord2_dvd_ord2_mul_left (p q : ℕ) : ord2 p ∣ ord2 (p * q) := by
  have h : ord2 (p * q) ∣ ord2 (p * q) := dvd_refl _
  rw [ord2_dvd_iff] at h ⊢
  exact (Dvd.intro q rfl).trans h

lemma ord2_dvd_ord2_mul_right (p q : ℕ) : ord2 q ∣ ord2 (p * q) := by
  rw [mul_comm]; exact ord2_dvd_ord2_mul_left q p

lemma eN_mul_left (p q : ℕ) (hp : p ≠ 0) (x : ℤ) : eN (p * q) (p * x) = eN q x := by
  unfold eN; congr 1; push_cast
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  field_simp

/-! ## The two-prime bound -/

/-- Dense primes: `p < ord_p(2)^{10}` gives `ord_p 2 > p^{1/10}`. -/
lemma rpow_tenth_lt_ord {p : ℕ} (hp : (p : ℝ) < (ord2 p : ℝ) ^ 10) : (p : ℝ) ^ (1 / 10 : ℝ) < ord2 p := by
  have h0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have h1 : ((p : ℝ) ^ (1 / 10 : ℝ)) ^ (10 : ℕ) = p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
  by_contra hcon
  push_neg at hcon
  have := pow_le_pow_left₀ (Nat.cast_nonneg _) hcon 10
  rw [h1] at this
  linarith

lemma rpow_twentieth_lt_ord {p : ℕ} (hp1 : 1 ≤ p) (hp : (p : ℝ) < (ord2 p : ℝ) ^ 10) :
    (p : ℝ) ^ (1 / 20 : ℝ) < ord2 p := by
  have h := rpow_tenth_lt_ord hp
  have h1 : (1 : ℝ) ≤ p := by exact_mod_cast hp1
  calc (p : ℝ) ^ (1 / 20 : ℝ) ≤ (p : ℝ) ^ (1 / 10 : ℝ) := Real.rpow_le_rpow_of_exponent_le h1 (by norm_num)
    _ < ord2 p := h

lemma rpow_twentieth_lt_ord_mul {p q : ℕ} (hp1 : 1 ≤ p) (hq1 : 1 ≤ q)
    (hp : (p : ℝ) < (ord2 p : ℝ) ^ 10) (hq : (q : ℝ) < (ord2 q : ℝ) ^ 10) (hpos : 0 < ord2 (p * q)) :
    ((p * q : ℕ) : ℝ) ^ (1 / 20 : ℝ) < ord2 (p * q) := by
  have hdp : (ord2 p : ℝ) ≤ ord2 (p * q) := by exact_mod_cast Nat.le_of_dvd hpos (ord2_dvd_ord2_mul_left p q)
  have hdq : (ord2 q : ℝ) ≤ ord2 (p * q) := by exact_mod_cast Nat.le_of_dvd hpos (ord2_dvd_ord2_mul_right p q)
  have h1 := rpow_tenth_lt_ord hp
  have h2 := rpow_tenth_lt_ord hq
  set x := (p : ℝ) ^ (1 / 20 : ℝ)
  set y := (q : ℝ) ^ (1 / 20 : ℝ)
  have hx : (p : ℝ) ^ (1 / 10 : ℝ) = x * x := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hy : (q : ℝ) ^ (1 / 10 : ℝ) = y * y := by
    rw [← Real.rpow_add (by positivity)]; norm_num
  have hxy : ((p * q : ℕ) : ℝ) ^ (1 / 20 : ℝ) = x * y := by
    push_cast; rw [Real.mul_rpow (by positivity) (by positivity)]
  rw [hxy]
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  rcases le_total x y with h | h
  · calc x * y ≤ y * y := mul_le_mul_of_nonneg_right h hy0
      _ < ord2 q := by rw [← hy]; exact h2
      _ ≤ _ := hdq
  · calc x * y ≤ x * x := mul_le_mul_of_nonneg_left h hx0
      _ < ord2 p := by rw [← hx]; exact h1
      _ ≤ _ := hdp

lemma card_dvd_Ico_le (p q : ℕ) (hp : 0 < p) :
    ((Ico 1 (p * q)).filter (fun ξ => p ∣ ξ)).card ≤ q := by
  have hinj : Set.InjOn (fun ξ => ξ / p) (((Ico 1 (p * q)).filter (fun ξ => p ∣ ξ)) : Set ℕ) := by
    intro a ha b hb h
    simp only [coe_filter, mem_Ico, Set.mem_setOf_eq] at ha hb
    simp only at h
    rw [← Nat.div_mul_cancel ha.2, ← Nat.div_mul_cancel hb.2, h]
  calc ((Ico 1 (p * q)).filter (fun ξ => p ∣ ξ)).card
      = (((Ico 1 (p * q)).filter (fun ξ => p ∣ ξ)).image (fun ξ => ξ / p)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range q).card := by
        apply card_le_card
        intro x hx
        simp only [mem_image, mem_filter, mem_Ico] at hx
        obtain ⟨ξ, ⟨⟨_, h2⟩, _⟩, rfl⟩ := hx
        simp only [mem_range]
        exact Nat.div_lt_of_lt_mul (by linarith [mul_comm p q])
    _ = q := card_range q

/-- **Two-prime bound** (from `BourgainArbitrary`). -/
theorem card_box_two_hit_le (hB : BourgainArbitrary) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ p q : ℕ, p.Prime → q.Prime → p ≠ 2 → q ≠ 2 → p ≠ q →
      (p : ℝ) < (ord2 p : ℝ) ^ 10 → (q : ℝ) < (ord2 q : ℝ) ^ 10 →
      ∀ M : ℕ, ord2 p ∣ M → ord2 q ∣ M → ∀ t : ℕ → ℕ,
        (((Fintype.piFinset (fun _ : Fin K => range M)).filter
          (fun a => (∑ i, 2 ^ a i) % p = t p % p ∧ (∑ i, 2 ^ a i) % q = t q % q)).card : ℝ)
          ≤ 4 * (M : ℝ) ^ K / (p * q) := by
  obtain ⟨δ, hδ, hb⟩ := sum_range_two_pow_le hB
  refine ⟨⌈1 / δ⌉₊, fun K hK p q hp hq hp2 hq2 hpq hpd hqd M hMp hMq t => ?_⟩
  have hKδ : 1 ≤ (K : ℝ) * δ := by
    have : 1 / δ ≤ (K : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hK)
    rw [div_le_iff₀ hδ] at this; linarith
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hpodd : Odd p := hp.odd_of_ne_two hp2
  have hqodd : Odd q := hq.odd_of_ne_two hq2
  set N := p * q
  have hN0 : N ≠ 0 := Nat.mul_ne_zero hp.ne_zero hq.ne_zero
  haveI : NeZero N := ⟨hN0⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : NeZero q := ⟨hq.ne_zero⟩
  -- the CRT target
  obtain ⟨r, hr1, hr2⟩ := Nat.chineseRemainder hcop (t p) (t q)
  have hiff : ∀ s : ℕ, (s % p = t p % p ∧ s % q = t q % q) ↔ s % N = r % N := by
    intro s
    have h := Nat.modEq_and_modEq_iff_modEq_mul (a := s) (b := r) hcop
    unfold Nat.ModEq at h hr1 hr2
    rw [hr1, hr2] at h
    exact h
  simp_rw [hiff]
  set S : Fin K → Finset ℕ := fun _ => range M
  set cnt := ((Fintype.piFinset S).filter (fun a => (∑ i, 2 ^ a i) % N = r % N)).card
  have hF := count_hits_fourier S N hN0 r
  have hsplit : range N = insert 0 (Ico 1 N) := by
    ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
  rw [hsplit, sum_insert (by simp)] at hF
  have h0 : eN N (-((0 : ℕ) * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (((0 : ℕ) : ℤ) * 2 ^ a : ℤ)
      = (M : ℂ) ^ K := by
    simp [eN_zero, S]
  rw [h0] at hF
  -- bound on each nonzero frequency
  set A : ℝ := (M * (q : ℝ) ^ (-δ)) ^ K
  set Bq : ℝ := (M * (p : ℝ) ^ (-δ)) ^ K
  set Cn : ℝ := (M * (N : ℝ) ^ (-δ)) ^ K
  have hfreq : ∀ ξ ∈ Ico 1 N, ‖eN N (-(ξ * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)‖ ≤
      (if p ∣ ξ then A else if q ∣ ξ then Bq else Cn) := by
    intro ξ hξ
    rw [mem_Ico] at hξ
    rw [norm_mul, norm_eN, one_mul, norm_prod]
    simp only [S, prod_const, card_univ, Fintype.card_fin]
    split_ifs with hpξ hqξ
    · obtain ⟨ξ', rfl⟩ := hpξ
      have hξ' : Nat.Coprime ξ' q := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
        intro hdvd
        obtain ⟨c, rfl⟩ := hdvd
        have : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · subst h; simp at hξ
          · exact h
        have : p * (q * c) ≥ p * q := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right q this)
        omega
      have heq : ∑ a ∈ range M, eN N ((p * ξ' : ℕ) * 2 ^ a : ℤ) = ∑ a ∈ range M, eN q ((ξ' * 2 ^ a : ℕ) : ℤ) := by
        refine sum_congr rfl (fun a _ => ?_)
        rw [show (((p * ξ' : ℕ) : ℤ) * 2 ^ a : ℤ) = (p : ℤ) * ((ξ' * 2 ^ a : ℕ) : ℤ) by push_cast; ring]
        exact eN_mul_left p q hp.ne_zero _
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb q hqodd (rpow_twentieth_lt_ord hq.one_le hqd) ξ' M hξ' hMq) K
    · obtain ⟨ξ', rfl⟩ := hqξ
      have hξ' : Nat.Coprime ξ' p := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]
        intro hdvd
        apply hpξ
        exact Dvd.dvd.mul_left hdvd q
      have heq : ∑ a ∈ range M, eN N ((q * ξ' : ℕ) * 2 ^ a : ℤ) = ∑ a ∈ range M, eN p ((ξ' * 2 ^ a : ℕ) : ℤ) := by
        refine sum_congr rfl (fun a _ => ?_)
        rw [show (((q * ξ' : ℕ) : ℤ) * 2 ^ a : ℤ) = (q : ℤ) * ((ξ' * 2 ^ a : ℕ) : ℤ) by push_cast; ring]
        simp only [N]; rw [mul_comm p q]
        exact eN_mul_left q p hq.ne_zero _
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb p hpodd (rpow_twentieth_lt_ord hp.one_le hpd) ξ' M hξ' hMp) K
    · have hξN : Nat.Coprime ξ N := by
        apply Nat.Coprime.mul_right
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp]; exact hpξ
        · rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]; exact hqξ
      have hNodd : Odd N := hpodd.mul hqodd
      have hMN : ord2 N ∣ M := ord2_mul_dvd hcop hMp hMq
      have hNpos : 0 < ord2 N := ord2_pos_of_odd hNodd
      have hlt := rpow_twentieth_lt_ord_mul hp.one_le hq.one_le hpd hqd hNpos
      have heq : ∑ a ∈ range M, eN N (ξ * 2 ^ a : ℤ) = ∑ a ∈ range M, eN N ((ξ * 2 ^ a : ℕ) : ℤ) := by
        refine sum_congr rfl (fun a _ => ?_); push_cast; rfl
      rw [heq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hb N hNodd hlt ξ M hξN hMN) K
  -- the three classes
  have hMK : (0 : ℝ) ≤ (M : ℝ) ^ K := by positivity
  have hsave : ∀ x : ℕ, 1 ≤ x → (x : ℝ) * (M * (x : ℝ) ^ (-δ)) ^ K ≤ (M : ℝ) ^ K := by
    intro x hx
    have hx' : (1 : ℝ) ≤ x := by exact_mod_cast hx
    rw [mul_pow, ← Real.rpow_natCast ((x : ℝ) ^ (-δ)), ← Real.rpow_mul (by positivity)]
    have : (x : ℝ) * (x : ℝ) ^ (-δ * K) ≤ 1 := by
      rw [show (x : ℝ) * (x : ℝ) ^ (-δ * K) = (x : ℝ) ^ (1 - δ * K) by
        rw [show (1 : ℝ) - δ * K = 1 + (-δ * K) by ring, Real.rpow_add (by positivity), Real.rpow_one]]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx' (by nlinarith)
    calc (x : ℝ) * ((M : ℝ) ^ K * (x : ℝ) ^ (-δ * K)) = (M : ℝ) ^ K * ((x : ℝ) * (x : ℝ) ^ (-δ * K)) := by ring
      _ ≤ (M : ℝ) ^ K * 1 := mul_le_mul_of_nonneg_left this hMK
      _ = (M : ℝ) ^ K := mul_one _
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ Bq := by positivity
  have hC0 : 0 ≤ Cn := by positivity
  have hsum : ∑ ξ ∈ Ico 1 N, (if p ∣ ξ then A else if q ∣ ξ then Bq else Cn) ≤ 3 * (M : ℝ) ^ K := by
    have h1 : ∀ ξ ∈ Ico 1 N, (if p ∣ ξ then A else if q ∣ ξ then Bq else Cn) ≤
        (if p ∣ ξ then A else 0) + (if q ∣ ξ then Bq else 0) + Cn := by
      intro ξ _
      split_ifs <;> linarith
    refine (sum_le_sum h1).trans ?_
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, sum_const,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
    have hcp := card_dvd_Ico_le p q hp.pos
    have hcq : ((Ico 1 N).filter (fun ξ => q ∣ ξ)).card ≤ p := by
      have := card_dvd_Ico_le q p hq.pos
      simp only [N]; rw [mul_comm p q]; exact this
    have hcN : (Ico 1 N).card ≤ N := by simp
    have e1 : (((Ico 1 N).filter (fun ξ => p ∣ ξ)).card : ℝ) * A ≤ (M : ℝ) ^ K :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcp) hA0).trans (hsave q hq.one_le)
    have e2 : (((Ico 1 N).filter (fun ξ => q ∣ ξ)).card : ℝ) * Bq ≤ (M : ℝ) ^ K :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcq) hB0).trans (hsave p hp.one_le)
    have e3 : ((Ico 1 N).card : ℝ) * Cn ≤ (M : ℝ) ^ K :=
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hcN) hC0).trans (hsave N (Nat.one_le_iff_ne_zero.2 hN0))
    linarith
  set R := ∑ ξ ∈ Ico 1 N, eN N (-(ξ * r : ℤ)) * ∏ i, ∑ a ∈ S i, eN N (ξ * 2 ^ a : ℤ)
  have hR : ‖R‖ ≤ 3 * (M : ℝ) ^ K := ((norm_sum_le _ _).trans (sum_le_sum hfreq)).trans hsum
  have hNr : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN0
  have hcnt : (N : ℝ) * cnt ≤ 4 * (M : ℝ) ^ K := by
    have hc : (((N : ℝ) * cnt : ℝ) : ℂ) = ((M : ℝ) ^ K : ℝ) + R := by push_cast; exact hF
    have : (N : ℝ) * cnt = (M : ℝ) ^ K + R.re := by
      have := congrArg Complex.re hc
      rw [Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at this
      exact this
    rw [this]
    have : R.re ≤ ‖R‖ := Complex.re_le_norm R
    linarith
  have hpq0 : (0 : ℝ) < (p : ℝ) * q := by
    have : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have : (0 : ℝ) < q := by exact_mod_cast hq.pos
    positivity
  rw [le_div_iff₀ hpq0]
  have : ((p : ℝ) * q) = N := by simp [N]
  rw [this]; linarith

end HU

end E3
