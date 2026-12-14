import E5.Global

/-!
# Theorem 6.14 (A‴): Hölder, the `L^p` sum of `ŵ`, symmetry, and the cubes of `V` on clusters
-/

namespace E5

open Real Finset ArithmeticFunction

/-- **Hölder with `(3/2, 3)`, cubed.** -/
lemma holder3 (s : Finset ℕ) (f g : ℕ → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    (∑ i ∈ s, f i * g i) ^ 3 ≤ (∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ 2 * ∑ i ∈ s, g i ^ 3 := by
  have hpq : (3 / 2 : ℝ).HolderConjugate 3 := by rw [Real.holderConjugate_iff]; norm_num
  have h := inner_le_Lp_mul_Lq_of_nonneg s hpq hf hg
  have hA : 0 ≤ ∑ i ∈ s, f i ^ (3 / 2 : ℝ) := sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
  have hB : 0 ≤ ∑ i ∈ s, g i ^ (3 : ℝ) := sum_nonneg fun i hi => Real.rpow_nonneg (hg i hi) _
  have h0 : 0 ≤ ∑ i ∈ s, f i * g i := sum_nonneg fun i hi => mul_nonneg (hf i hi) (hg i hi)
  have hg3 : ∑ i ∈ s, g i ^ (3 : ℝ) = ∑ i ∈ s, g i ^ 3 := by
    apply sum_congr rfl; intro i _; exact_mod_cast Real.rpow_natCast (g i) 3
  calc (∑ i ∈ s, f i * g i) ^ 3 ≤ ((∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2 : ℝ)) *
        (∑ i ∈ s, g i ^ (3 : ℝ)) ^ (1 / (3 : ℝ))) ^ 3 := pow_le_pow_left₀ h0 h 3
    _ = (∑ i ∈ s, f i ^ (3 / 2 : ℝ)) ^ 2 * ∑ i ∈ s, g i ^ (3 : ℝ) := by
        rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hA, ← Real.rpow_natCast ((∑ i ∈ s, g i ^ (3 : ℝ)) ^ (1 / (3 : ℝ))),
          ← Real.rpow_mul hB]
        norm_num
    _ = _ := by rw [hg3]

/-- `Σ_{h<N} |ŵ(h/N)|^p = B^{(p)}_L(0)` -/
theorem step0_p (q p : ℝ) (L : ℕ) :
    ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ ^ p = Bsum q p L 0 := by
  unfold Bsum
  apply sum_congr rfl; intro h _
  have e1 : ‖what q L (h / 2 ^ L)‖ = ∏ j ∈ range L, ‖g q (2 ^ (L - 1 - j) * (h / 2 ^ L))‖ := by
    unfold what; rw [norm_prod, ← prod_range_reflect]
  have e2 : ∀ j ∈ range L, ‖g q (2 ^ (L - 1 - j) * (h / 2 ^ L))‖ = ‖g q (((h : ℝ) + 0) / 2 ^ (j + 1))‖ := by
    intro j hj
    have hj' : j < L := mem_range.1 hj
    have : (2 : ℝ) ^ (L - 1 - j) * (h / 2 ^ L) = ((h : ℝ) + 0) / 2 ^ (j + 1) := by
      have hL : (2 : ℝ) ^ L = 2 ^ (L - 1 - j) * 2 ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hL, add_zero]; field_simp
    rw [this]
  rw [e1, prod_congr rfl e2, ← Erdos10.Totient.prod_rpow' _ _ (fun _ _ => norm_nonneg _)]

lemma g_neg (q t : ℝ) : ‖g q (-t)‖ = ‖g q t‖ := by
  have h1 := normSq_g q (-t)
  have h2 := normSq_g q t
  rw [mul_neg, Real.sin_neg, neg_sq] at h1
  have : ‖g q (-t)‖ ^ 2 = ‖g q t‖ ^ 2 := by rw [h1, h2]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 this

lemma what_neg (q : ℝ) (L : ℕ) (t : ℝ) : ‖what q L (-t)‖ = ‖what q L t‖ := by
  unfold what; rw [norm_prod, norm_prod]
  apply prod_congr rfl; intro j _; rw [mul_neg, g_neg]

lemma what_add_nat (q : ℝ) (L : ℕ) (t : ℝ) (k : ℕ) : what q L (t + k) = what q L t := by
  unfold what
  apply prod_congr rfl; intro j _
  rw [mul_add, show (2 : ℝ) ^ j * k = ((2 ^ j * k : ℕ) : ℝ) by push_cast; ring, g_add_nat]

lemma SL_add_int (L : ℕ) (t : ℝ) (k : ℤ) : SL L (t + k) = SL L t := by
  unfold SL; apply sum_congr rfl; intro n _
  rw [mul_add, show (n : ℝ) * k = ((n * k : ℤ) : ℝ) by push_cast; ring, ee_add, ee_int, mul_one]

lemma SQ_add_int (L Q : ℕ) (t : ℝ) (k : ℤ) : SQ L Q (t + k) = SQ L Q t := by
  unfold SQ; apply sum_congr rfl; intro n _
  rw [mul_add, show (n : ℝ) * k = ((n * k : ℤ) : ℝ) by push_cast; ring, ee_add, ee_int, mul_one]

lemma delta_add_one (L Q : ℕ) (t : ℝ) : SL L (t + 1) - SQ L Q (t + 1) = SL L t - SQ L Q t := by
  have h1 := SL_add_int L t 1
  have h2 := SQ_add_int L Q t 1
  push_cast at h1 h2
  rw [h1, h2]

/-- reindexing `h ↦ −h mod N` -/
lemma reindex_neg (L Q : ℕ) (q : ℝ) :
    ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ * ‖SL L (-(h / 2 ^ L)) - SQ L Q (-(h / 2 ^ L))‖ =
      ∑ h ∈ range (2 ^ L), ‖what q L (h / 2 ^ L)‖ * ‖SL L (h / 2 ^ L) - SQ L Q (h / 2 ^ L)‖ := by
  set N := 2 ^ L
  have hN : 0 < N := by positivity
  apply sum_nbij' (fun h => (N - h) % N) (fun h => (N - h) % N)
  · intro h _; exact mem_range.2 (Nat.mod_lt _ hN)
  · intro h _; exact mem_range.2 (Nat.mod_lt _ hN)
  · intro h hh; have := mem_range.1 hh
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - h < N), Nat.mod_eq_of_lt (by omega : N - (N - h) < N)]; omega
  · intro h hh; have := mem_range.1 hh
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · rw [Nat.mod_eq_of_lt (by omega : N - h < N), Nat.mod_eq_of_lt (by omega : N - (N - h) < N)]; omega
  · intro h hh
    have hh' := mem_range.1 hh
    have hN' : ((N : ℕ) : ℝ) = (2 : ℝ) ^ L := by simp [N]
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · subst h0; simp
    · have hm : (N - h) % N = N - h := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have e : ((N - h : ℕ) : ℝ) / 2 ^ L = -((h : ℝ) / 2 ^ L) + 1 := by
        rw [Nat.cast_sub hh'.le, hN']; field_simp; ring
      have hw : what q L (-((h : ℝ) / 2 ^ L) + 1) = what q L (-((h : ℝ) / 2 ^ L)) := by
        have := what_add_nat q L (-((h : ℝ) / 2 ^ L)) 1
        simpa using this
      rw [e, hw, what_neg, delta_add_one]

end E5

namespace E5

open Real Finset ArithmeticFunction

namespace Grid

variable (G : Grid)

/-- the cluster with Dirichlet data `(q, a)` -/
noncomputable def fib (q a : ℕ) : Finset ℕ :=
  ((range G.N).filter (fun h => G.dq h = q)).filter (fun h => (G.da h).toNat = a)

lemma sum_fibers (F : ℕ → ℝ) :
    ∑ h ∈ range G.N, F h = ∑ q ∈ Icc 1 G.QD, ∑ a ∈ Aq q, ∑ h ∈ G.fib q a, F h := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := G.dq) (t := Icc 1 G.QD) (fun h _ => mem_Icc.2 (G.dq_spec h))]
  apply sum_congr rfl; intro q hq
  rw [mem_Icc] at hq
  rw [← sum_fiberwise_of_maps_to (g := fun h => (G.da h).toNat) (t := Aq q)]
  · rfl
  · intro h hh
    simp only [mem_filter, mem_range] at hh
    simp only [Aq, mem_filter, mem_range]
    have hr := G.da_range h hh.1
    have hg := (G.da_spec h).1
    rw [hh.2] at hr hg
    refine ⟨by omega, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, ← Int.gcd_natCast_natCast, Int.toNat_of_nonneg hr.1]; exact hg

lemma mem_fib {q a h : ℕ} (hh : h ∈ G.fib q a) : h < G.N ∧ G.dq h = q ∧ (G.da h).toNat = a := by
  simp only [fib, mem_filter, mem_range] at hh; exact ⟨hh.1.1, hh.1.2, hh.2⟩

/-- **`V` on one cluster.** `Σ_h |V(h/N − a/q)| ≤ (4L+9)N`. -/
lemma V_cluster (q a : ℕ) (hq : 0 < q) :
    ∑ h ∈ G.fib q a, ‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ ≤ (4 * G.L + 9) * G.N := by
  classical
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  set pt : ℕ → ℝ := fun h => (h : ℝ) / (2 ^ G.L : ℕ) - a / q
  have hinj : Set.InjOn pt (G.fib q a) := by
    intro h _ h' _ he
    simp only [pt] at he
    have : (h : ℝ) / (2 ^ G.L : ℕ) = (h' : ℝ) / (2 ^ G.L : ℕ) := by linarith
    have hN0 : ((2 ^ G.L : ℕ) : ℝ) ≠ 0 := by positivity
    have := (div_left_inj' hN0).1 this
    exact_mod_cast this
  set X := (G.fib q a).image pt
  have hsep : Sep X (1 / (G.N : ℝ)) := by
    intro u hu v hv hne
    obtain ⟨h, hh, rfl⟩ := mem_image.1 hu
    obtain ⟨h', hh', rfl⟩ := mem_image.1 hv
    have h1 := (G.mem_fib hh).1
    have h2 := (G.mem_fib hh').1
    have hne' : h ≠ h' := fun e => hne (by rw [e])
    have e : pt h - pt h' = (((h : ℤ) - h' : ℤ) : ℝ) / (G.N : ℕ) := by
      simp only [pt]; rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]; unfold N; ring
    rw [e]
    apply cd_rat _ _ G.N_pos
    rintro ⟨k, hk⟩
    have hlt : |(h : ℤ) - h'| < G.N := by rw [abs_lt]; constructor <;> omega
    rcases eq_or_ne k 0 with hk0 | hk0
    · rw [hk0, mul_zero] at hk; exact hne' (by omega)
    · rw [hk, abs_mul] at hlt
      have : (G.N : ℤ) ≤ |(G.N : ℤ)| * |k| := by
        rw [abs_of_nonneg (by positivity)]; exact le_mul_of_one_le_right (by positivity) (Int.one_le_abs hk0)
      linarith
  have hsum : ∑ h ∈ G.fib q a, ‖VN (2 ^ G.L) (pt h)‖ = ∑ u ∈ X, ‖VN (2 ^ G.L) u‖ := (sum_image (f := fun u => ‖VN (2 ^ G.L) u‖) hinj).symm
  rw [hsum, ← sum_filter_add_sum_filter_not X (fun u => cd (0 + u) < 1 / (G.N : ℝ))]
  have hNe : ((2 ^ G.L : ℕ) : ℝ) = G.N := rfl
  have hclose : ∑ u ∈ X.filter (fun u => cd (0 + u) < 1 / (G.N : ℝ)), ‖VN (2 ^ G.L) u‖ ≤ 3 * G.N := by
    have hc := count_near X (1 / (G.N : ℝ)) (by positivity) hsep 0 (1 / G.N) (by positivity)
    have : 2 * (1 / (G.N : ℝ)) / (1 / G.N) + 1 = 3 := by field_simp; norm_num
    rw [this] at hc
    calc _ ≤ ∑ u ∈ X.filter (fun u => cd (0 + u) < 1 / (G.N : ℝ)), (G.N : ℝ) := by
          apply sum_le_sum; intro u _; have := norm_VN_le_N (2 ^ G.L) u; rw [hNe] at this; exact this
      _ = (X.filter (fun u => cd (0 + u) < 1 / (G.N : ℝ))).card * G.N := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * G.N := mul_le_mul_of_nonneg_right hc hN.le
  have hfar : ∑ u ∈ X.filter (fun u => ¬ cd (0 + u) < 1 / (G.N : ℝ)), ‖VN (2 ^ G.L) u‖ ≤ (4 * G.L + 6) * G.N := by
    have hsh := shell_sum X (1 / (G.N : ℝ)) (by positivity) hsep 0 G.L (by
      unfold N; rw [pow_succ]; field_simp; norm_num)
    have e : X.filter (fun u => ¬ cd (0 + u) < 1 / (G.N : ℝ)) = X.filter (fun u => 1 / (G.N : ℝ) ≤ cd (0 + u)) := by
      apply filter_congr; intro u _; exact not_lt
    rw [e]
    calc _ ≤ ∑ u ∈ X.filter (fun u => 1 / (G.N : ℝ) ≤ cd (0 + u)), 1 / cd (0 + u) := by
          apply sum_le_sum; intro u hu
          simp only [mem_filter] at hu
          have hpos : 0 < cd (0 + u) := lt_of_lt_of_le (by positivity) hu.2
          rw [zero_add] at hpos ⊢
          refine (norm_VN_le _ _ hpos).trans ?_
          apply one_div_le_one_div_of_le hpos; linarith
      _ ≤ (4 * (G.L + 1) + 2) / (1 / (G.N : ℝ)) := hsh
      _ = (4 * G.L + 6) * G.N := by field_simp; ring
  calc _ ≤ 3 * (G.N : ℝ) + (4 * G.L + 6) * G.N := add_le_add hclose hfar
    _ = (4 * G.L + 9) * G.N := by ring

end Grid

end E5

namespace E5

open Real Finset ArithmeticFunction

namespace Grid

variable (G : Grid)

/-- the missing-main-term weight at `h` -/
noncomputable def Vt (Am h : ℕ) : ℝ :=
  if G.dq h ≤ 2 ^ Am then 0 else ‖VN (2 ^ G.L) (G.β h)‖ / Nat.totient (G.dq h)

lemma Vt_nonneg (Am h : ℕ) : 0 ≤ G.Vt Am h := by
  unfold Vt; split_ifs <;> positivity

/-- **Cubes of the missing main terms.** -/
theorem sum_Vt_cubes (Am : ℕ) (c : ℝ) (hc : 0 < c)
    (hφ : ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - (1 / 100 : ℝ)) ≤ Nat.totient n) :
    ∑ h ∈ range G.N, G.Vt Am h ^ 3 ≤
      (4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) * (1 + G.L) := by
  classical
  have hN : (0 : ℝ) < G.N := by exact_mod_cast G.N_pos
  rw [G.sum_fibers]
  set Kc := (4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ))
  have hKc : 0 ≤ Kc := by positivity
  have hq : ∀ q ∈ Icc 1 G.QD, ∑ a ∈ Aq q, ∑ h ∈ G.fib q a, G.Vt Am h ^ 3 ≤ Kc * (1 / (q : ℝ)) := by
    intro q hq
    rw [mem_Icc] at hq
    have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq.1
    by_cases hsmall : q ≤ 2 ^ Am
    · have : ∀ a ∈ Aq q, ∑ h ∈ G.fib q a, G.Vt Am h ^ 3 = 0 := by
        intro a _; apply sum_eq_zero; intro h hh
        have := G.mem_fib hh
        simp [Vt, this.2.1, hsmall]
      rw [sum_congr rfl this, sum_const_zero]; positivity
    · push Not at hsmall
      have hφq := hφ q hq.1
      have hφpos : (0 : ℝ) < Nat.totient q := by exact_mod_cast Nat.totient_pos.2 (by omega)
      -- each cluster
      have hcl : ∀ a ∈ Aq q, ∑ h ∈ G.fib q a, G.Vt Am h ^ 3 ≤ (4 * G.L + 9) * (G.N : ℝ) ^ 3 / (Nat.totient q : ℝ) ^ 3 := by
        intro a _
        have hV := G.V_cluster q a (by omega)
        have e : ∀ h ∈ G.fib q a, G.Vt Am h ^ 3 =
            (‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ / Nat.totient q) ^ 3 := by
          intro h hh
          have hm := G.mem_fib hh
          have h0 := (G.da_range h hm.1).1
          have hda : G.da h = (a : ℤ) := by rw [← hm.2.2, Int.toNat_of_nonneg h0]
          unfold Vt
          rw [if_neg (by rw [hm.2.1]; omega), hm.2.1]
          unfold β θ; rw [hm.2.1, hda]; simp
        rw [sum_congr rfl e]
        have hb : ∀ h ∈ G.fib q a, (‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ / Nat.totient q) ^ 3 ≤
            (G.N : ℝ) ^ 2 * ‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖ / (Nat.totient q : ℝ) ^ 3 := by
          intro h _
          set v := ‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖
          have hv : v ≤ G.N := by have := norm_VN_le_N (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q); exact this
          have hv0 : 0 ≤ v := norm_nonneg _
          rw [div_pow]
          apply div_le_div_of_nonneg_right _ (by positivity)
          have : v ^ 2 ≤ (G.N : ℝ) ^ 2 := pow_le_pow_left₀ hv0 hv 2
          nlinarith
        refine (sum_le_sum hb).trans ?_
        rw [← sum_div, ← mul_sum]
        apply div_le_div_of_nonneg_right _ (by positivity)
        calc (G.N : ℝ) ^ 2 * ∑ h ∈ G.fib q a, ‖VN (2 ^ G.L) ((h : ℝ) / (2 ^ G.L : ℕ) - a / q)‖
            ≤ (G.N : ℝ) ^ 2 * ((4 * G.L + 9) * G.N) := mul_le_mul_of_nonneg_left hV (by positivity)
          _ = (4 * G.L + 9) * (G.N : ℝ) ^ 3 := by ring
      refine (sum_le_sum hcl).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have hcard : ((Aq q).card : ℝ) ≤ 2 * q := by
        have := card_le_card (filter_subset (fun a => Nat.Coprime a q) (range (q + 1)))
        rw [card_range] at this
        have : ((Aq q).card : ℝ) ≤ q + 1 := by exact_mod_cast this
        linarith
      -- 2q / φ³ ≤ (2/c³) Q^{-0.97} / q
      have hφ3 : c ^ 3 * (q : ℝ) ^ (297 / 100 : ℝ) ≤ (Nat.totient q : ℝ) ^ 3 := by
        have h0 : 0 ≤ c * (q : ℝ) ^ (1 - (1 / 100 : ℝ)) := by positivity
        have := pow_le_pow_left₀ h0 hφq 3
        rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 - (1 / 100 : ℝ))), ← Real.rpow_mul (by positivity)] at this
        norm_num at this ⊢; linarith
      have hQ : ((2 : ℝ) ^ Am) ≤ q := by exact_mod_cast hsmall.le
      have hQ0 : (0 : ℝ) < 2 ^ Am := by positivity
      have hdec : (q : ℝ) ^ (-(97 / 100 : ℝ)) ≤ ((2 : ℝ) ^ Am) ^ (-(97 / 100 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hQ0 hQ (by norm_num)
      have hqpow : (q : ℝ) ^ (297 / 100 : ℝ) = q * q * (q : ℝ) ^ (97 / 100 : ℝ) := by
        rw [show (297 / 100 : ℝ) = 1 + 1 + 97 / 100 by norm_num, Real.rpow_add (by positivity),
          Real.rpow_add (by positivity), Real.rpow_one]
      have hinv : (q : ℝ) ^ (-(97 / 100 : ℝ)) = 1 / (q : ℝ) ^ (97 / 100 : ℝ) := by
        rw [Real.rpow_neg (by positivity), one_div]
      calc ((Aq q).card : ℝ) * ((4 * G.L + 9) * (G.N : ℝ) ^ 3 / (Nat.totient q : ℝ) ^ 3)
          ≤ 2 * q * ((4 * G.L + 9) * (G.N : ℝ) ^ 3 / (c ^ 3 * (q : ℝ) ^ (297 / 100 : ℝ))) := by
            apply mul_le_mul hcard _ (by positivity) (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hφ3
        _ = (4 * G.L + 9) * (G.N : ℝ) ^ 3 * (2 / c ^ 3) * (q : ℝ) ^ (-(97 / 100 : ℝ)) * (1 / q) := by
            rw [hqpow, hinv]; field_simp
        _ ≤ Kc * (1 / (q : ℝ)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left hdec (by positivity)
  refine (sum_le_sum hq).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hKc
  refine (sum_inv_le_log G.QD).trans ?_
  have := log_le_L G.L G.QD (by exact_mod_cast G.QD_pos) (by
    unfold QD; exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by have := G.hLD2; omega))
  linarith

end Grid

end E5
