import E5.Chars

/-!
# Theorem 6.14 (A‴), arithmetic part II: Ramanujan sums, the decomposition of `S(a/q+β)`,
and the mean square over `a`

* `ramanujan`: `Σ_{b<q, (b,q)=1} e(ab/q) = μ(q)` for `(a, q) = 1`.
* `decomp`: `Σ_{n∈S, (n,q)=1} c(n) e(an/q) = (μ(q)/φ(q))·ψ(1) + E(a)` with
  `E(a) = Σ_{b<q,(b,q)=1} e(ab/q)·(C(b) − ψ(1)/φ(q))`.
* `meansq_E`: `Σ_{a<q, (a,q)=1} |E(a)|² ≤ q·M²` when `|ψ(χ)| ≤ M` for `χ ≠ 1`.
-/

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

lemma sum_moeb (m : ℕ) (hm : 0 < m) : ∑ d ∈ m.divisors, (moebius d : ℤ) = if m = 1 then 1 else 0 := by
  have := congrArg (fun f : ArithmeticFunction ℤ => f m) moebius_mul_coe_zeta
  simp only [coe_mul_zeta_apply, one_apply] at this
  exact this

/-- a full geometric sum of `m`-th roots of unity -/
lemma geom_ee (m : ℕ) (hm : 0 < m) (a : ℤ) (ha : ¬ (m : ℤ) ∣ a) :
    ∑ k ∈ range m, ee (a * k / m) = 0 := by
  set r := ee (a / m)
  have hr : r ≠ 1 := by
    intro h1
    obtain ⟨j, hj⟩ := (ee_eq_one_iff _).1 h1
    apply ha
    have hm' : (m : ℝ) ≠ 0 := by positivity
    have : (a : ℝ) = j * m := by field_simp at hj; linarith
    exact ⟨j, by exact_mod_cast (by rw [this]; ring : (a : ℝ) = (m : ℝ) * j)⟩
  have e : ∀ k ∈ range m, ee (a * k / m) = r ^ k := by
    intro k _; rw [← ee_mul_nat]; congr 1; ring
  rw [sum_congr rfl e, geom_sum_eq hr]
  have : r ^ m = 1 := by
    rw [← ee_mul_nat, show (m : ℝ) * (a / m) = ((a : ℤ) : ℝ) by field_simp]
    exact ee_int a
  rw [this, sub_self, zero_div]

/-- **Ramanujan's sum at a reduced residue.** -/
theorem ramanujan (q : ℕ) (hq : 0 < q) (a : ℤ) (ha : Int.gcd a q = 1) :
    ∑ b ∈ (range q).filter (fun b => Nat.Coprime b q), ee (a * b / q) = (moebius q : ℂ) := by
  classical
  -- Möbius over gcd(b, q)
  have hind : ∀ b ∈ range q, (if Nat.Coprime b q then (1 : ℂ) else 0) =
      ∑ d ∈ q.divisors.filter (fun d => d ∣ b), (moebius d : ℂ) := by
    intro b _
    have hg : 0 < Nat.gcd b q := Nat.gcd_pos_of_pos_right b hq
    have h := sum_moeb (Nat.gcd b q) hg
    have hdiv : (Nat.gcd b q).divisors = q.divisors.filter (fun d => d ∣ b) := by
      ext d; simp only [Nat.mem_divisors, mem_filter, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hq.ne'⟩, h1⟩
      · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨⟨h1, h2⟩, hg.ne'⟩
    rw [← hdiv]
    have : ((∑ d ∈ (Nat.gcd b q).divisors, (moebius d : ℤ) : ℤ) : ℂ) = ((if Nat.gcd b q = 1 then 1 else 0 : ℤ) : ℂ) := by
      rw [h]
    push_cast at this
    rw [this]
  rw [sum_filter]
  have e1 : ∑ b ∈ range q, (if Nat.Coprime b q then ee (a * b / q) else 0) =
      ∑ b ∈ range q, ee (a * b / q) * ∑ d ∈ q.divisors.filter (fun d => d ∣ b), (moebius d : ℂ) := by
    apply sum_congr rfl; intro b hb
    rw [← hind b hb]; split_ifs <;> simp
  rw [e1]
  simp_rw [mul_sum]
  -- swap: Σ_b Σ_{d | q, d | b} = Σ_{d | q} Σ_{b, d | b}
  rw [sum_comm' (t' := q.divisors) (s' := fun d => (range q).filter (fun b => d ∣ b))]
  swap
  · intro b d; simp only [mem_filter, mem_range, Nat.mem_divisors]; tauto
  have e2 : ∀ d ∈ q.divisors, ∑ b ∈ (range q).filter (fun b => d ∣ b), ee (a * b / q) * (moebius d : ℂ) =
      (moebius d : ℂ) * (if q / d = 1 then 1 else 0) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    set m := q / d
    have hm : 0 < m := Nat.div_pos (Nat.le_of_dvd hq hdq) hd0
    have hqm : q = d * m := (Nat.mul_div_cancel' hdq).symm
    -- reindex b = d k
    have himg : (range q).filter (fun b => d ∣ b) = (range m).image (fun k => d * k) := by
      ext b; simp only [mem_filter, mem_range, mem_image]
      constructor
      · rintro ⟨hb, k, rfl⟩; exact ⟨k, by rw [hqm] at hb; exact (Nat.mul_lt_mul_left hd0).1 hb, rfl⟩
      · rintro ⟨k, hk, rfl⟩; exact ⟨by rw [hqm]; exact (Nat.mul_lt_mul_left hd0).2 hk, dvd_mul_right _ _⟩
    rw [himg, sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hd0 h), ← sum_mul, mul_comm]
    congr 1
    have e3 : ∀ k ∈ range m, ee (a * ((d * k : ℕ) : ℝ) / q) = ee (a * k / m) := by
      intro k _; congr 1; rw [hqm]; push_cast
      have : (d : ℝ) ≠ 0 := by positivity
      have : (m : ℝ) ≠ 0 := by positivity
      field_simp
    rw [sum_congr rfl e3]
    split_ifs with h1
    · rw [h1]; simp [ee_zero]
    · apply geom_ee m hm a
      intro hdvd
      apply h1
      have : (m : ℤ) ∣ (q : ℤ) := ⟨d, by rw [hqm]; push_cast; ring⟩
      have hg : Int.gcd a q = 1 := ha
      have := Int.dvd_gcd hdvd this
      rw [hg] at this
      have : (m : ℤ) ∣ 1 := by exact_mod_cast this
      exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this
  rw [sum_congr rfl e2]
  rw [sum_eq_single q]
  · simp [Nat.div_self hq]
  · intro d hd hne
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have : q / d ≠ 1 := by
      intro h; apply hne
      have := Nat.div_mul_cancel hdq
      rw [h, one_mul] at this; exact this
    simp [this]
  · intro h; exact absurd (Nat.mem_divisors_self q hq.ne') h

end E5

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

lemma conj_ee (t : ℝ) : conj (ee t) = ee (-t) := by
  unfold ee
  rw [← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]; push_cast; ring

/-- reduced residues below `q` -/
def Rq (q : ℕ) : Finset ℕ := (range q).filter (fun b => Nat.Coprime b q)

lemma ee_shift_mod (q : ℕ) (hq : 0 < q) (a : ℤ) (n : ℕ) : ee (a * n / q) = ee (a * (n % q : ℕ) / q) := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  obtain ⟨k, hk⟩ : ∃ k, n / q = k := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, n % q = r := ⟨_, rfl⟩
  have h := Nat.mod_add_div n q
  rw [hk, hr] at h
  rw [hr]
  have e : (a : ℝ) * n / q = a * r / q + ((a * k : ℤ) : ℝ) := by
    have : (n : ℝ) = r + q * k := by exact_mod_cast h.symm
    rw [this]; push_cast; field_simp
  rw [e, ee_add, ee_int, mul_one]

lemma sum_units_eq (q : ℕ) [NeZero q] (F : ZMod q → ℝ) :
    ∑ u : (ZMod q)ˣ, F (u : ZMod q) = ∑ b ∈ Rq q, F (b : ZMod q) := by
  classical
  apply sum_bij (i := fun (u : (ZMod q)ˣ) _ => ZMod.val (u : ZMod q))
  · intro u _
    simp only [Rq, mem_filter, mem_range]
    exact ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  · intro u _ v _ h
    exact Units.val_injective (ZMod.val_injective q h)
  · intro b hb
    simp only [Rq, mem_filter, mem_range] at hb
    refine ⟨ZMod.unitOfCoprime b hb.2, mem_univ _, ?_⟩
    simp [ZMod.val_natCast, Nat.mod_eq_of_lt hb.1]
  · intro u _; simp [ZMod.natCast_zmod_val]

section Dec

variable (q : ℕ) [NeZero q] (S : Finset ℕ) (c : ℕ → ℂ)

/-- `D(b) = C(b) − ψ(1)/φ(q)` -/
noncomputable def Dev (b : ℕ) : ℂ := Cres S c (b : ZMod q) - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q

/-- `E(a) = Σ_{b<q,(b,q)=1} e(ab/q) D(b)` -/
noncomputable def Ea (a : ℤ) : ℂ := ∑ b ∈ Rq q, ee (a * b / q) * Dev q S c b

lemma psi_one : psiC S c (1 : DirichletCharacter ℂ q) = ∑ n ∈ S.filter (fun n => Nat.Coprime n q), c n := by
  unfold psiC
  rw [sum_filter]
  apply sum_congr rfl; intro n _
  by_cases h : Nat.Coprime n q
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).2 h), if_pos h, one_mul]
  · rw [MulChar.map_nonunit _ (fun hu => h ((ZMod.isUnit_iff_coprime n q).1 hu)), if_neg h, zero_mul]

/-- **Decomposition.** -/
theorem decomp (a : ℤ) (ha : Int.gcd a q = 1) :
    ∑ n ∈ S.filter (fun n => Nat.Coprime n q), c n * ee (a * n / q) =
      (moebius q : ℂ) / Nat.totient q * psiC S c (1 : DirichletCharacter ℂ q) + Ea q S c a := by
  classical
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hφ : (Nat.totient q : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.2 hq).ne'
  -- group by residues
  have hfib : ∑ n ∈ S.filter (fun n => Nat.Coprime n q), c n * ee (a * n / q) =
      ∑ b ∈ Rq q, ee (a * b / q) * Cres S c (b : ZMod q) := by
    rw [← sum_fiberwise_of_maps_to (g := fun n => n % q) (t := Rq q)]
    · apply sum_congr rfl; intro b hb
      simp only [Rq, mem_filter, mem_range] at hb
      unfold Cres
      rw [mul_sum, filter_filter]
      apply sum_congr
      · ext n; simp only [mem_filter]
        constructor
        · rintro ⟨hn, hc, hmod⟩
          refine ⟨hn, ?_⟩
          rw [← hmod, ZMod.natCast_mod]
        · rintro ⟨hn, hz⟩
          have hmod : n % q = b := by
            rw [← ZMod.val_natCast, hz, ZMod.val_natCast, Nat.mod_eq_of_lt hb.1]
          refine ⟨hn, ?_, hmod⟩
          exact (ZMod.coprime_mod_iff_coprime n q).mp (hmod ▸ hb.2)
      · intro n hn
        simp only [mem_filter] at hn
        have hmod : n % q = b := by
          rw [← ZMod.val_natCast, hn.2, ZMod.val_natCast, Nat.mod_eq_of_lt hb.1]
        rw [ee_shift_mod q hq a n, hmod]; ring
    · intro n hn
      simp only [mem_filter] at hn
      simp only [Rq, mem_filter, mem_range]
      exact ⟨Nat.mod_lt n hq, (ZMod.coprime_mod_iff_coprime n q).mpr hn.2⟩
  rw [hfib]
  unfold Ea Dev
  simp_rw [mul_sub, sum_sub_distrib]
  rw [← sum_mul, show ∑ i ∈ Rq q, ee (a * i / q) = (moebius q : ℂ) from ramanujan q hq a ha]
  ring

/-- **Parseval modulo `q`.** -/
theorem parseval_mod (D : ℕ → ℂ) (B : Finset ℕ) (hB : ∀ b ∈ B, b < q) :
    ∑ a ∈ range q, ‖∑ b ∈ B, ee ((a : ℤ) * b / q) * D b‖ ^ 2 = q * ∑ b ∈ B, ‖D b‖ ^ 2 := by
  have key : ∑ a ∈ range q, ((‖∑ b ∈ B, ee ((a : ℤ) * b / q) * D b‖ ^ 2 : ℝ) : ℂ) =
      (((q : ℝ) * ∑ b ∈ B, ‖D b‖ ^ 2 : ℝ) : ℂ) := by
    have e1 : ∀ a ∈ range q, ((‖∑ b ∈ B, ee ((a : ℤ) * b / q) * D b‖ ^ 2 : ℝ) : ℂ) =
        ∑ b ∈ B, ∑ b' ∈ B, D b * conj (D b') * (ee (b * a / q) * ee (-(b' * a / q))) := by
      intro a _
      rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
      apply sum_congr rfl; intro b _; apply sum_congr rfl; intro b' _
      rw [map_mul, conj_ee]
      have e2 : ((a : ℤ) : ℝ) * b / q = b * a / q := by push_cast; ring
      have e3 : ((a : ℤ) : ℝ) * b' / q = b' * a / q := by push_cast; ring
      rw [e2, e3]; ring_nf
    rw [sum_congr rfl e1, sum_comm]
    have e4 : ∀ b ∈ B, ∑ a ∈ range q, ∑ b' ∈ B, D b * conj (D b') * (ee (b * a / q) * ee (-(b' * a / q))) =
        D b * conj (D b) * q := by
      intro b hb
      rw [sum_comm]
      rw [sum_eq_single b]
      · rw [← mul_sum, orth' q b b (hB b hb) (hB b hb), if_pos rfl]
      · intro b' hb' hne
        rw [← mul_sum, orth' q b b' (hB b hb) (hB b' hb'), if_neg (Ne.symm hne), mul_zero]
      · intro h; exact absurd hb h
    rw [sum_congr rfl e4]
    push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro b _
    rw [← Complex.mul_conj']; ring
  exact_mod_cast key

/-- **Mean square of `E` over reduced residues.** -/
theorem meansq_E (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 → ‖psiC S c χ‖ ≤ M) :
    ∑ a ∈ Rq q, ‖Ea q S c a‖ ^ 2 ≤ q * M ^ 2 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : ∑ a ∈ Rq q, ‖Ea q S c a‖ ^ 2 ≤ ∑ a ∈ range q, ‖Ea q S c a‖ ^ 2 :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have h2 := parseval_mod q (Dev q S c) (Rq q) (fun b hb => (mem_range.1 (mem_filter.1 hb).1))
  have h3 : ∑ b ∈ Rq q, ‖Dev q S c b‖ ^ 2 ≤ M ^ 2 := by
    have := res_variance S c M hM0 hM
    rw [sum_units_eq q (fun z => ‖Cres S c z - psiC S c (1 : DirichletCharacter ℂ q) / Nat.totient q‖ ^ 2)] at this
    exact this
  unfold Ea at h1
  calc ∑ a ∈ Rq q, ‖Ea q S c a‖ ^ 2 ≤ ∑ a ∈ range q, ‖∑ b ∈ Rq q, ee ((a : ℤ) * b / q) * Dev q S c b‖ ^ 2 := by
        unfold Ea; exact h1
    _ = q * ∑ b ∈ Rq q, ‖Dev q S c b‖ ^ 2 := h2
    _ ≤ q * M ^ 2 := mul_le_mul_of_nonneg_left h3 (by positivity)

end Dec

end E5
