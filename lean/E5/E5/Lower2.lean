import E5.Lower
import E5.BrunTitchmarsh

/-!
# Section 4: Proposition 4.8 (Fermat factors and quadratic residues) — arithmetic part
-/

namespace E5.Lower

open Finset

/-- `n` is represented at budget `k`: `n = p + 2^{e₁} + ⋯ + 2^{e_j}` with `p` prime and `j ≤ k`. -/
def Rep (k n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ∃ l : List ℕ, l.length ≤ k ∧ n = p + (l.map (fun e => 2 ^ e)).sum

lemma two_pow_mod32 (a : ℕ) : 2 ^ a % 32 ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ) := by
  rcases Nat.lt_or_ge a 5 with h | h
  · interval_cases a <;> decide
  · have : 2 ^ a = 32 * 2 ^ (a - 5) := by
      rw [show (32 : ℕ) = 2 ^ 5 by norm_num, ← pow_add]; congr 1; omega
    rw [this, Nat.mul_mod_right]; decide

/-- **Lemma 2.x (ii).** No sum of at most three powers of two is `≡ 30 (mod 32)`. -/
theorem three_powers_not_30 (l : List ℕ) (hl : l.length ≤ 3) : (l.map (fun e => 2 ^ e)).sum % 32 ≠ 30 := by
  have key : ∀ x ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ), ∀ y ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ),
      ∀ z ∈ ({0, 1, 2, 4, 8, 16} : Finset ℕ), (x + y + z) % 32 ≠ 30 := by decide
  match l, hl with
  | [], _ => simp
  | [a], _ =>
    have := key _ (two_pow_mod32 a) 0 (by decide) 0 (by decide)
    simpa [Nat.add_mod] using this
  | [a, b], _ =>
    have := key _ (two_pow_mod32 a) _ (two_pow_mod32 b) 0 (by decide)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at this ⊢
    rw [Nat.add_mod]; simpa using this
  | [a, b, c], _ =>
    have := key _ (two_pow_mod32 a) _ (two_pow_mod32 b) _ (two_pow_mod32 c)
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero] at this ⊢
    rw [← add_assoc, Nat.add_mod, Nat.add_mod (2 ^ a)]; simpa [Nat.add_mod] using this
  | _ :: _ :: _ :: _ :: _, h => simp at h; omega

lemma sum_even_of_pos (l : List ℕ) (h : ∀ e ∈ l, 1 ≤ e) : Even (l.map (fun e => 2 ^ e)).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.sum_cons]
    apply Even.add
    · have := h a (by simp); exact (Nat.even_pow.2 ⟨even_two, by omega⟩)
    · exact ih (fun e he => h e (by simp [he]))

/-- **Lemma 2.x (iii).** If `n ≡ 31 (mod 32)` is not represented at budget `2`, then `n + 1` is not
represented at budget `3`. -/
theorem successor_not_rep (n : ℕ) (h31 : n % 32 = 31) (h : ¬ Rep 2 n) : ¬ Rep 3 (n + 1) := by
  rintro ⟨p, hp, l, hl, he⟩
  rcases hp.eq_two_or_odd' with rfl | hodd
  · have := three_powers_not_30 l hl
    apply this; omega
  · -- the sum of powers is odd, so it contains `2^0`
    have hsodd : ¬ Even (l.map (fun e => 2 ^ e)).sum := by
      intro hev
      have : Even (n + 1 - p) := by
        rw [show n + 1 - p = (l.map (fun e => 2 ^ e)).sum by omega]; exact hev
      have hn1 : Even (n + 1) := by rw [Nat.even_add_one, Nat.not_even_iff_odd]; exact Nat.odd_iff.2 (by omega)
      obtain ⟨k, hk⟩ := hodd
      obtain ⟨u, hu⟩ := this
      obtain ⟨v, hv⟩ := hn1
      omega
    have h0 : 0 ∈ l := by
      by_contra h0
      exact hsodd (sum_even_of_pos l (fun e he => Nat.one_le_iff_ne_zero.2 (fun h => h0 (h ▸ he))))
    apply h
    refine ⟨p, hp, l.erase 0, by rw [List.length_erase_of_mem h0]; omega, ?_⟩
    have hperm := List.perm_cons_erase h0
    have := (hperm.map (fun e => 2 ^ e)).sum_eq
    simp only [List.map_cons, List.sum_cons, pow_zero] at this
    omega

/-! ## The primes `ℓ ≡ −1 (mod A)` -/

/-- `A = 8 Π_{t=1}^b (1 + 2^t)` -/
def Amod (b : ℕ) : ℕ := 8 * ∏ t ∈ Icc 1 b, (1 + 2 ^ t)

lemma dvd_Amod (b t : ℕ) (ht : t ∈ Icc 1 b) : 1 + 2 ^ t ∣ Amod b :=
  Dvd.dvd.mul_left (dvd_prod_of_mem _ ht) 8

lemma eight_dvd_Amod (b : ℕ) : 8 ∣ Amod b := dvd_mul_right 8 _

/-- the class `ℓ ≡ −1 (mod A)` -/
def GoodPrime (b ℓ : ℕ) : Prop := ℓ.Prime ∧ ℓ % Amod b = Amod b - 1 ∧ Amod b < ℓ

lemma Amod_pos (b : ℕ) : 0 < Amod b := by unfold Amod; positivity

lemma good_mod (b ℓ m : ℕ) (h : GoodPrime b ℓ) (hm : m ∣ Amod b) (hm1 : 1 ≤ m) : ℓ % m = m - 1 := by
  obtain ⟨k, hk⟩ := hm
  have h1 := h.2.1
  have hA := Amod_pos b
  have : ℓ % Amod b % m = ℓ % m := Nat.mod_mod_of_dvd ℓ ⟨k, hk⟩
  rw [h1] at this
  rw [← this, hk]
  -- `(m k − 1) % m = m − 1`
  have hk0 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact h0
  have : m * k - 1 = m * (k - 1) + (m - 1) := by
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le hk0
    rw [Nat.mul_add]; simp; omega
  rw [this, Nat.mul_add_mod]; exact Nat.mod_eq_of_lt (by omega)

lemma good_mod8 (b ℓ : ℕ) (h : GoodPrime b ℓ) : ℓ % 8 = 7 := good_mod b ℓ 8 h (eight_dvd_Amod b) (by norm_num)

lemma good_ne_two (b ℓ : ℕ) (h : GoodPrime b ℓ) : ℓ ≠ 2 := by
  intro h2; have := good_mod8 b ℓ h; rw [h2] at this; norm_num at this

/-- `2` is a square mod `ℓ` -/
lemma good_two_sq (b ℓ : ℕ) (h : GoodPrime b ℓ) : IsSquare (2 : ZMod ℓ) := by
  haveI : Fact ℓ.Prime := ⟨h.1⟩
  exact (ZMod.exists_sq_eq_two_iff (good_ne_two b ℓ h)).2 (Or.inr (good_mod8 b ℓ h))

lemma good_two_ne_zero (b ℓ : ℕ) (h : GoodPrime b ℓ) : (2 : ZMod ℓ) ≠ 0 := by
  haveI : Fact ℓ.Prime := ⟨h.1⟩
  intro h0
  have : (ℓ : ℕ) ∣ 2 := by
    have := (ZMod.natCast_eq_zero_iff 2 ℓ).1 (by exact_mod_cast h0)
    exact this
  have := Nat.le_of_dvd (by norm_num) this
  have := h.1.two_le
  have : ℓ = 2 := by omega
  exact good_ne_two b ℓ h this

/-- `d_ℓ = ord_ℓ(2)` is odd -/
lemma good_order_odd (b ℓ : ℕ) (h : GoodPrime b ℓ) : Odd (orderOf (2 : ZMod ℓ)) := by
  haveI : Fact ℓ.Prime := ⟨h.1⟩
  have h2 := good_two_ne_zero b ℓ h
  have he := (ZMod.euler_criterion ℓ h2).1 (good_two_sq b ℓ h)
  have hdvd : orderOf (2 : ZMod ℓ) ∣ ℓ / 2 := orderOf_dvd_of_pow_eq_one he
  have h8 := good_mod8 b ℓ h
  have hodd : Odd (ℓ / 2) := Nat.odd_iff.2 (by omega)
  exact hodd.of_dvd_nat hdvd

/-- `1 + 2^t` is a nonzero square mod `ℓ` for `1 ≤ t ≤ b` -/
lemma good_u_sq (b ℓ t : ℕ) (h : GoodPrime b ℓ) (ht : t ∈ Icc 1 b) :
    IsSquare (((1 + 2 ^ t : ℕ) : ℤ) : ZMod ℓ) ∧ (((1 + 2 ^ t : ℕ) : ℤ) : ZMod ℓ) ≠ 0 := by
  haveI : Fact ℓ.Prime := ⟨h.1⟩
  set u := 1 + 2 ^ t with hu
  have ht1 : 1 ≤ t := (mem_Icc.1 ht).1
  have hu3 : 3 ≤ u := by
    have : 2 ≤ 2 ^ t := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ t := Nat.pow_le_pow_right (by norm_num) ht1
    omega
  have huA : u ≤ Amod b := Nat.le_of_dvd (Amod_pos b) (dvd_Amod b t ht)
  have hne : (((u : ℕ) : ℤ) : ZMod ℓ) ≠ 0 := by
    intro h0
    have : (ℓ : ℤ) ∣ (u : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ ℓ).1 h0
    have := Nat.le_of_dvd (show 0 < u by omega) (show ℓ ∣ u by exact_mod_cast this)
    have := h.2.2
    omega
  refine ⟨?_, hne⟩
  have huodd : Odd u := by
    rw [hu]; exact (Nat.even_pow.2 ⟨even_two, by omega⟩).one_add
  have hℓodd : Odd ℓ := Nat.odd_iff.2 (by have := good_mod8 b ℓ h; omega)
  have hℓu : ℓ % u = u - 1 := good_mod b ℓ u h (dvd_Amod b t ht) (by omega)
  have hmodeq : (ℓ : ℤ) % (u : ℕ) = (-1 : ℤ) % (u : ℕ) := by
    have hd : (u : ℤ) ∣ (-1 : ℤ) - ℓ := by
      have : u ∣ ℓ + 1 := by
        have hdm := Nat.div_add_mod ℓ u
        rw [hℓu] at hdm
        exact ⟨ℓ / u + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      have : (u : ℤ) ∣ (ℓ : ℤ) + 1 := by exact_mod_cast this
      have := this.neg_right; rw [show -((ℓ : ℤ) + 1) = (-1 : ℤ) - ℓ by ring] at this; exact this
    exact (Int.modEq_iff_dvd.2 hd)
  have hmod : jacobiSym (ℓ : ℤ) u = jacobiSym (-1) u := jacobiSym.mod_left' hmodeq
  have hJ : jacobiSym (u : ℤ) ℓ = 1 := by
    rcases Nat.lt_or_ge t 2 with ht2 | ht2
    · have ht1' : t = 1 := by omega
      have hu3' : u = 3 := by rw [hu, ht1']; norm_num
      have h3 : u % 4 = 3 := by rw [hu3']
      have hl3 : ℓ % 4 = 3 := by have := good_mod8 b ℓ h; omega
      rw [jacobiSym.quadratic_reciprocity_three_mod_four h3 hl3, hmod, jacobiSym.at_neg_one huodd,
        ZMod.χ₄_nat_three_mod_four h3]; norm_num
    · have h1 : u % 4 = 1 := by
        rw [hu]
        have : 4 ∣ 2 ^ t := by
          rw [show 4 = 2 ^ 2 by norm_num]; exact Nat.pow_dvd_pow 2 ht2
        omega
      rw [jacobiSym.quadratic_reciprocity_one_mod_four h1 hℓodd, hmod, jacobiSym.at_neg_one huodd,
        ZMod.χ₄_nat_one_mod_four h1]
  have hL : legendreSym ℓ (u : ℤ) = 1 := by rw [jacobiSym.legendreSym.to_jacobiSym]; exact hJ
  exact (legendreSym.eq_one_iff ℓ hne).1 hL

end E5.Lower

namespace E5.Lower

open Finset Real

/-- reciprocals of distinct positive integers: `Σ_{k∈K} 1/k ≤ H_{|K|}` -/
lemma recip_le_harmonic (K : Finset ℕ) (h0 : ∀ k ∈ K, 1 ≤ k) :
    ∑ k ∈ K, (1 / (k : ℝ)) ≤ (harmonic K.card : ℝ) := by
  induction K using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have ha : a ∉ s := fun h => lt_irrefl a (hlt a h)
    rw [sum_insert ha, card_insert_of_notMem ha, harmonic_succ]
    push_cast
    have ih' := ih (fun k hk => h0 k (mem_insert_of_mem hk))
    have hs : s.card ≤ a - 1 := by
      have : s ⊆ Icc 1 (a - 1) := by
        intro x hx
        have := hlt x hx
        have := h0 x (mem_insert_of_mem hx)
        exact mem_Icc.2 ⟨this, by omega⟩
      have := card_le_card this
      simpa using this
    have ha1 : 1 ≤ a := h0 a (mem_insert_self a s)
    have : (1 : ℝ) / a ≤ ((s.card : ℝ) + 1)⁻¹ := by
      rw [one_div]
      apply inv_anti₀ (by positivity)
      have : ((s.card : ℕ) : ℝ) + 1 ≤ a := by
        have : s.card + 1 ≤ a := by omega
        exact_mod_cast this
      exact this
    linarith

lemma harmonic_le_log (n : ℕ) : (harmonic n : ℝ) ≤ 1 + Real.log n := harmonic_le_one_add_log n

/-- the prime factors of `F_u` have reciprocal sum `≤ (1 + log 2^{u+1}) / 2^{u+1}` -/
lemma fermat_recip (u : ℕ) :
    ∑ p ∈ (Nat.fermatNumber u).primeFactors, (1 / (p : ℝ)) ≤
      (1 + Real.log (2 ^ (u + 1))) / 2 ^ (u + 1) := by
  set d := 2 ^ (u + 1)
  set PF := (Nat.fermatNumber u).primeFactors
  have hd : 0 < d := by positivity
  have hmod : ∀ p ∈ PF, p % d = 1 := fun p hp =>
    (fermat_prime_order u p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).2
  have hp1 : ∀ p ∈ PF, d + 1 ≤ p := by
    intro p hp
    have hm := hmod p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h2 := hpr.two_le
    have hd2 : 2 ≤ d := by
      have : 1 ≤ 2 ^ u := Nat.one_le_two_pow
      simp only [d, pow_succ]; omega
    by_contra hlt
    push Not at hlt
    rcases Nat.lt_or_ge p d with hpd | hpd
    · have : p % d = p := Nat.mod_eq_of_lt hpd
      omega
    · have : p = d := by omega
      rw [this, Nat.mod_self] at hm; omega
  -- `k = (p - 1)/d`
  set f : ℕ → ℕ := fun p => (p - 1) / d
  have hfp : ∀ p ∈ PF, p = f p * d + 1 := by
    intro p hp
    have hm := hmod p hp
    have h1 := hp1 p hp
    have := Nat.div_add_mod (p - 1) d
    have hm' : (p - 1) % d = 0 := by
      have : (p - 1 + 1) % d = 1 := by rw [Nat.sub_add_cancel (by omega)]; exact hm
      rw [Nat.add_mod] at this
      rcases Nat.lt_or_ge ((p - 1) % d) (d - 1) with h | h
      · rw [Nat.mod_eq_of_lt (show (p - 1) % d + 1 % d < d by
          rw [Nat.mod_eq_of_lt (show 1 < d by omega)]; omega)] at this
        rw [Nat.mod_eq_of_lt (show 1 < d by omega)] at this; omega
      · have h' : (p - 1) % d = d - 1 := by have := Nat.mod_lt (p - 1) hd; omega
        rw [h', Nat.mod_eq_of_lt (show 1 < d by omega), Nat.sub_add_cancel (by omega), Nat.mod_self] at this
        omega
    simp only [f]; rw [hm'] at this; rw [mul_comm]; omega
  have hinj : Set.InjOn f PF := by
    intro p hp p' hp' h
    rw [hfp p hp, hfp p' hp', h]
  set K := PF.image f
  have hK1 : ∀ k ∈ K, 1 ≤ k := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hk
    have h1 := hfp p hp
    have h2 := hp1 p hp
    rcases Nat.eq_zero_or_pos (f p) with h | h
    · rw [h, zero_mul, zero_add] at h1; omega
    · exact h
  -- card bound
  have hcard : PF.card ≤ d := by
    have hprod : ∏ p ∈ PF, p ≤ Nat.fermatNumber u :=
      Nat.le_of_dvd (by have := Nat.three_le_fermatNumber u; omega) (Nat.prod_primeFactors_dvd _)
    have h2 : 2 ^ PF.card ≤ ∏ p ∈ PF, p := by
      rw [← prod_const]
      exact prod_le_prod' (fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le)
    have hF : Nat.fermatNumber u < 2 ^ (2 ^ u + 1) := by
      unfold Nat.fermatNumber; rw [pow_succ]
      have : 1 < 2 ^ (2 ^ u) := Nat.one_lt_two_pow (by positivity)
      omega
    have : PF.card < 2 ^ u + 1 := by
      have := lt_of_le_of_lt (h2.trans hprod) hF
      exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 this
    have : 2 ^ u ≤ d := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hKcard : K.card = PF.card := card_image_of_injOn hinj
  calc ∑ p ∈ PF, (1 / (p : ℝ)) ≤ ∑ p ∈ PF, (1 / (d : ℝ)) * (1 / (f p : ℝ)) := by
        apply sum_le_sum; intro p hp
        have hk : 1 ≤ f p := hK1 _ (mem_image_of_mem f hp)
        have hpk : ((f p : ℕ) : ℝ) * d ≤ p := by
          have := hfp p hp
          have : f p * d ≤ p := by omega
          exact_mod_cast this
        have hk' : (1 : ℝ) ≤ f p := by exact_mod_cast hk
        calc 1 / (p : ℝ) ≤ 1 / ((f p : ℝ) * d) := one_div_le_one_div_of_le (by positivity) hpk
          _ = 1 / (d : ℝ) * (1 / (f p : ℝ)) := by rw [one_div_mul_one_div, mul_comm]
    _ = (1 / (d : ℝ)) * ∑ k ∈ K, (1 / (k : ℝ)) := by
        rw [← mul_sum, show K = PF.image f from rfl, sum_image (f := fun k : ℕ => 1 / (k : ℝ)) hinj]
    _ ≤ (1 / (d : ℝ)) * (1 + Real.log d) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (recip_le_harmonic K hK1).trans ((harmonic_le_log _).trans ?_)
        rw [hKcard]
        have : (1 : ℝ) ≤ PF.card ∨ PF.card = 0 := by
          rcases Nat.eq_zero_or_pos PF.card with h | h
          · right; exact h
          · left; exact_mod_cast h
        rcases this with h | h
        · have := Real.log_le_log (by linarith) (show (PF.card : ℝ) ≤ d by exact_mod_cast hcard)
          linarith
        · rw [h]; simp; exact Real.log_nonneg (by exact_mod_cast hd)
    _ = (1 + Real.log (2 ^ (u + 1))) / 2 ^ (u + 1) := by simp only [d]; push_cast; ring

lemma sum_biUnion_le' {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℕ) (f : ℕ → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    have := sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h0 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := sum_nonneg fun x _ => hf x
    linarith

/-- `Σ_{u<j} (u+2)/2^{u+1} = 3 − (j+3)/2^j` -/
lemma geom_u (j : ℕ) : ∑ u ∈ range j, ((u : ℝ) + 2) / 2 ^ (u + 1) = 3 - ((j : ℝ) + 3) / 2 ^ j := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring

/-- **`W₀/φ(W₀)` is bounded**: the primes dividing `2^{2^j} − 1` have reciprocal sum `≤ 3`. -/
lemma W0_recip (j : ℕ) : ∑ p ∈ Nat.primeFactors (2 ^ (2 ^ j) - 1 : ℕ), (1 / ((p : ℕ) : ℝ)) ≤ 3 := by
  rw [← prod_fermat]
  have hsub : (∏ s ∈ range j, Nat.fermatNumber s).primeFactors ⊆
      (range j).biUnion (fun u => (Nat.fermatNumber u).primeFactors) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨u, hu, hpu⟩ := (Prime.dvd_finsetProd_iff hpr.prime _).1 hd
    exact mem_biUnion.2 ⟨u, hu, Nat.mem_primeFactors.2 ⟨hpr, hpu,
      by have := Nat.three_le_fermatNumber u; omega⟩⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  refine (sum_biUnion_le' _ _ _ (fun x => by positivity)).trans ?_
  calc ∑ u ∈ range j, ∑ p ∈ (Nat.fermatNumber u).primeFactors, (1 / (p : ℝ))
      ≤ ∑ u ∈ range j, (1 + Real.log (2 ^ (u + 1))) / 2 ^ (u + 1) := sum_le_sum fun u _ => fermat_recip u
    _ ≤ ∑ u ∈ range j, ((u : ℝ) + 2) / 2 ^ (u + 1) := by
        apply sum_le_sum; intro u _
        apply div_le_div_of_nonneg_right _ (by positivity)
        rw [Real.log_pow]; push_cast
        have := Real.log_two_lt_d9
        nlinarith [(Nat.cast_nonneg u : (0 : ℝ) ≤ u)]
    _ ≤ 3 := by rw [geom_u]; have : (0 : ℝ) ≤ ((j : ℝ) + 3) / 2 ^ j := by positivity
                linarith

/-- `n / φ(n) ≤ exp(2 Σ_{p∣n} 1/p)` -/
lemma ratio_totient_le (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) / Nat.totient n ≤ Real.exp (2 * ∑ p ∈ n.primeFactors, (1 / (p : ℝ))) := by
  have h := Nat.totient_mul_prod_primeFactors n
  have hφ : (0 : ℝ) < Nat.totient n := by exact_mod_cast Nat.totient_pos.2 (by omega)
  have hP : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hP1 : (0 : ℝ) < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) :=
    prod_pos fun p hp => by have := hP p hp; have : (2 : ℝ) ≤ p := by exact_mod_cast this
                            linarith
  have e : (n : ℝ) / Nat.totient n = ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
    rw [prod_div_distrib, div_eq_div_iff hφ.ne' hP1.ne']
    have h' : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) = ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      rw [h]
    push_cast at h'
    have h'' : ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) :=
      prod_congr rfl (fun p hp => by rw [Nat.cast_sub (by have := hP p hp; omega), Nat.cast_one])
    rw [h''] at h'
    linarith
  rw [e, mul_sum, Real.exp_sum]
  apply prod_le_prod₀ (fun p hp => by have := hP p hp; have : (2 : ℝ) ≤ p := by exact_mod_cast this
                                      exact div_nonneg (by linarith) (by linarith))
  intro p hp
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hP p hp
  have : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
    have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
    field_simp; ring
  rw [this]
  calc 1 + 1 / ((p : ℝ) - 1) ≤ 1 + 2 * (1 / (p : ℝ)) := by
        have : 1 / ((p : ℝ) - 1) ≤ 2 * (1 / (p : ℝ)) := by
          rw [div_le_iff₀ (by linarith)]; field_simp; linarith
        linarith
    _ ≤ Real.exp (2 * (1 / (p : ℝ))) := by have := Real.add_one_le_exp (2 * (1 / (p : ℝ))); linarith

/-- **`W₀/φ(W₀) ≤ e⁶`** uniformly in `j`. -/
theorem W0_ratio (j : ℕ) :
    ((2 ^ (2 ^ j) - 1 : ℕ) : ℝ) / Nat.totient (2 ^ (2 ^ j) - 1) ≤ Real.exp 6 := by
  have h1 : 1 ≤ 2 ^ (2 ^ j) - 1 := by
    have : 2 ≤ 2 ^ (2 ^ j) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (2 ^ j) := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)
    omega
  refine (ratio_totient_le _ h1).trans (Real.exp_le_exp.2 ?_)
  have := W0_recip j
  linarith

end E5.Lower
