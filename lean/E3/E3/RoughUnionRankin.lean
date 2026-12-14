import E3.Basic

/-!
# Shifted Rankin estimate

A four-colouring of the distinct primes of `n` gives an ordered factorization of
`n` into four factors, by assigning each whole prime power to its colour. This
injects all `4^ω(n)` contributions into the fourfold product of a harmonic sum.
-/

namespace E3.RoughUnion

open Finset

private abbrev Colouring (n : ℕ) := (↥n.primeFactors) → Fin 4

private def colourFactor (n : ℕ) (c : Colouring n) (i : Fin 4) : ℕ :=
  ∏ p : ↥n.primeFactors, if c p = i then (p : ℕ) ^ n.factorization p else 1

private lemma prod_colourFactor {n : ℕ} (hn : n ≠ 0) (c : Colouring n) :
    (∏ i, colourFactor n c i) = n := by
  unfold colourFactor
  rw [prod_comm]
  simp only [Fintype.prod_ite_eq]
  rw [show (∏ p : ↥n.primeFactors, (p : ℕ) ^ n.factorization p) =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p from
      Finset.prod_coe_sort n.primeFactors (fun p : ℕ => p ^ n.factorization p)]
  exact (Nat.prod_primeFactors_pow_factorization hn).symm

private lemma colourFactor_pos {n : ℕ} (c : Colouring n) (i : Fin 4) :
    0 < colourFactor n c i := by
  unfold colourFactor
  apply Finset.prod_pos
  intro p _
  split_ifs
  · exact pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
  · exact Nat.one_pos

private lemma dvd_colourFactor_iff {n : ℕ} (hn : n ≠ 0) (c : Colouring n)
    (p : ↥n.primeFactors) (i : Fin 4) : (p : ℕ) ∣ colourFactor n c i ↔ c p = i := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  constructor
  · intro hd
    by_contra h
    refine (show ¬ (p : ℕ) ∣ colourFactor n c i from ?_) hd
    unfold colourFactor
    apply Finset.prod_induction _ (fun k => ¬ (p : ℕ) ∣ k)
    · intro a b ha hb hab
      exact (hp.dvd_mul.mp hab).elim ha hb
    · exact hp.not_dvd_one
    · intro q _
      split_ifs with hq
      · intro hdq
        have he : (p : ℕ) = (q : ℕ) :=
          (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors q.property)).mp
            (hp.dvd_of_dvd_pow hdq)
        exact h (show c p = i from (congrArg c (Subtype.ext he)).trans hq)
      · exact hp.not_dvd_one
  · intro h
    have hm : 0 < n.factorization p :=
      hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors p.property)
    have hd : (p : ℕ) ∣ (if c p = i then (p : ℕ) ^ n.factorization p else 1) := by
      rw [ite_eq_left h]
      exact dvd_pow_self _ hm.ne'
    exact hd.trans (dvd_prod_of_mem _ (mem_univ p))

/-- The fourth power of the harmonic sum bounds the sum weighted by `4^ω(n)`.
The colour assignment is recovered uniquely from the four factors. -/
lemma sum_four_pow_primeFactors_div_le (z : ℕ) :
    (∑ n ∈ Icc 1 z, (4 : ℝ) ^ n.primeFactors.card / n) ≤ (1 + Real.log z) ^ 4 := by
  classical
  let C := (Icc 1 z).sigma fun n => (univ : Finset (Colouring n))
  let f : (Σ n, Colouring n) → Fin 4 → ℕ := fun x => colourFactor x.1 x.2
  let weight : (Fin 4 → ℕ) → ℝ := fun g => ∏ i, (1 : ℝ) / g i
  have hC {x : Σ n, Colouring n} (hx : x ∈ C) : 1 ≤ x.1 ∧ x.1 ≤ z :=
    mem_Icc.mp (mem_sigma.mp hx).1
  have hprod {x : Σ n, Colouring n} (hx : x ∈ C) : (∏ i, f x i) = x.1 :=
    prod_colourFactor (by have := (hC hx).1; omega) _
  have hinj : Set.InjOn f C := by
    rintro ⟨n, c⟩ hx ⟨m, d⟩ hy h
    have hnm : n = m := (hprod hx).symm.trans ((congrArg (fun g => ∏ i, g i) h).trans (hprod hy))
    subst m
    have hn : n ≠ 0 := Nat.one_le_iff_ne_zero.mp (hC hx).1
    have hcd : c = d := by
      funext p
      have hc : (p : ℕ) ∣ colourFactor n c (c p) :=
        (dvd_colourFactor_iff hn c p (c p)).2 rfl
      rw [show colourFactor n c (c p) = colourFactor n d (c p) from congrFun h (c p)] at hc
      exact ((dvd_colourFactor_iff hn d p (c p)).1 hc).symm
    exact congrArg (Sigma.mk n) hcd
  have hmem : C.image f ⊆ Fintype.piFinset (fun _ : Fin 4 => Icc 1 z) := by
    intro g hg
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hg
    rw [Fintype.mem_piFinset]
    intro i
    have hd : f x i ∣ x.1 := by
      rw [← hprod hx]
      exact dvd_prod_of_mem _ (mem_univ i)
    exact mem_Icc.mpr ⟨colourFactor_pos x.2 i,
      (Nat.le_of_dvd (hC hx).1 hd).trans (hC hx).2⟩
  have hw {x : Σ n, Colouring n} (hx : x ∈ C) : (1 : ℝ) / x.1 = weight (f x) := by
    simp only [weight, one_div, prod_inv_distrib, ← Nat.cast_prod, hprod hx]
  have hharm : (∑ n ∈ Icc 1 z, (1 : ℝ) / n) ≤ 1 + Real.log z := by
    simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      using harmonic_le_one_add_log z
  calc
    _ = ∑ x ∈ C, (1 : ℝ) / x.1 := by
      rw [show C = (Icc 1 z).sigma (fun n => (univ : Finset (Colouring n))) from rfl, sum_sigma]
      apply sum_congr rfl
      intro n _
      simp [div_eq_mul_inv]
    _ = ∑ x ∈ C, weight (f x) := sum_congr rfl (fun _ hx => hw hx)
    _ = ∑ g ∈ C.image f, weight g := (sum_image hinj).symm
    _ ≤ ∑ g ∈ Fintype.piFinset (fun _ : Fin 4 => Icc 1 z), weight g := by
      apply sum_le_sum_of_subset_of_nonneg hmem
      intro g _ _
      exact prod_nonneg (fun _ _ => by positivity)
    _ = (∑ n ∈ Icc 1 z, (1 : ℝ) / n) ^ 4 := by
      calc
        _ = ∏ _i : Fin 4, ∑ n ∈ Icc 1 z, (1 : ℝ) / n :=
          (Finset.prod_univ_sum (fun _ : Fin 4 => Icc 1 z) (fun _ n => (1 : ℝ) / n)).symm
        _ = _ := by simp
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg (fun _ _ => by positivity)) hharm _

/-- A shifted Rankin estimate for any orders dividing `p - 1`. A real threshold
`W` is allowed; each weight is bounded above by `2^ω(p-1)`. -/
lemma shifted_rankin_of_dvd (P : Finset ℕ) (z M : ℕ) (W : ℝ) (ord : ℕ → ℕ) (w : ℕ → ℝ)
    (hP : ∀ p ∈ P, 2 ≤ p ∧ p ≤ z)
    (hord : ∀ p ∈ P, ord p ∣ p - 1)
    (hW : ∀ p ∈ P, W ≤ ((ord p / Nat.gcd (ord p) M).primeFactors.card : ℝ))
    (hw : ∀ p ∈ P, w p ≤ (2 : ℝ) ^ (p - 1).primeFactors.card) :
    (∑ p ∈ P, w p / (p : ℝ)) ≤ (2 : ℝ) ^ (-W) * (1 + Real.log z) ^ 4 := by
  have hshift : (∑ p ∈ P, (4 : ℝ) ^ (p - 1).primeFactors.card / (p - 1 : ℕ)) ≤
      (1 + Real.log z) ^ 4 := by
    have hinj : Set.InjOn (fun p : ℕ => p - 1) P := by
      intro p hp q hq he
      have hp' := (hP p hp).1
      have hq' := (hP q hq).1
      dsimp only at he
      omega
    rw [← sum_image (f := fun n : ℕ => (4 : ℝ) ^ n.primeFactors.card / n) hinj]
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)).trans
      (sum_four_pow_primeFactors_div_le z)
    intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hn
    have := hP p hp
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hpos : 0 < (2 : ℝ) ^ W := Real.rpow_pos_of_pos (by norm_num) _
  have hmass : (2 : ℝ) ^ W * (∑ p ∈ P, w p / (p : ℝ)) ≤ (1 + Real.log z) ^ 4 := by
    apply le_trans _ hshift
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    let k := (p - 1).primeFactors.card
    have h₂ := (hP p hp).1
    have hn : 0 < p - 1 := by omega
    have hd : ord p / Nat.gcd (ord p) M ∣ p - 1 :=
      (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (ord p) M)).trans (hord p hp)
    have hk : (ord p / Nat.gcd (ord p) M).primeFactors.card ≤ k :=
      card_le_card (Nat.primeFactors_mono hd hn.ne')
    have hpow : (2 : ℝ) ^ W ≤ (2 : ℝ) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) ((hW p hp).trans (by exact_mod_cast hk))
    have hnumer : (2 : ℝ) ^ W * w p ≤ (4 : ℝ) ^ k := calc
      _ ≤ (2 : ℝ) ^ W * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_left (hw p hp) hpos.le
      _ ≤ (2 : ℝ) ^ k * (2 : ℝ) ^ k := mul_le_mul_of_nonneg_right hpow (by positivity)
      _ = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    change (2 : ℝ) ^ W * (w p / (p : ℝ)) ≤ (4 : ℝ) ^ k / (p - 1 : ℕ)
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right hnumer (by positivity)).trans
      (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hn)
        (by exact_mod_cast Nat.sub_le p 1))
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  simpa [← mul_assoc, hpos.ne'] using
    mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hpos.le)

/-- For odd primes, the order of `2` divides the shifted integer `p - 1`. -/
private lemma ord2_dvd_shift {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) : ord2 p ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  unfold ord2
  apply orderOf_dvd_of_pow_eq_one
  apply ZMod.pow_card_sub_one_eq_one
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at h'
  exact hodd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 h')

/-- The shifted Rankin bound for prime weights and the relative order of `2`.
The prime `2` can never satisfy the strict high-factor condition when `W ≥ 0`. -/
lemma shifted_rankin_ord2 (P : Finset ℕ) (z M : ℕ) (W : ℝ) (w : ℕ → ℝ)
    (hW0 : 0 ≤ W) (hP : ∀ p ∈ P, p.Prime ∧ p ≤ z)
    (hW : ∀ p ∈ P, W < ((ord2 p / Nat.gcd (ord2 p) M).primeFactors.card : ℝ))
    (hw : ∀ p ∈ P, w p ≤ (2 : ℝ) ^ (p - 1).primeFactors.card) :
    (∑ p ∈ P, w p / (p : ℝ)) ≤ (2 : ℝ) ^ (-W) * (1 + Real.log z) ^ 4 := by
  have hord : ord2 2 = 0 := by
    unfold ord2
    rw [orderOf_eq_zero_iff']
    intro n hn
    rw [show (2 : ZMod 2) = 0 by decide, zero_pow hn.ne']
    decide
  refine shifted_rankin_of_dvd P z M W ord2 w (fun p hp => ⟨(hP p hp).1.two_le, (hP p hp).2⟩)
    (fun p hp => ord2_dvd_shift (hP p hp).1 ?_) (fun p hp => (hW p hp).le) hw
  intro he
  subst p
  have h := hW 2 hp
  simp [hord] at h
  linarith

/-- A product of nonnegative local factors bounded by `2` gives a weight
admissible for the Rankin estimate when the index set is the prime support. -/
lemma prod_local_factors_le_two_pow {α : Type*} (S : Finset α) (u : α → ℝ)
    (hu : ∀ a ∈ S, 0 ≤ u a ∧ u a ≤ 2) :
    (∏ a ∈ S, u a) ≤ (2 : ℝ) ^ S.card := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun a ha => (hu a ha).1) (fun a ha => (hu a ha).2)

end E3.RoughUnion
