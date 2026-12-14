import E5.Ferr

/-!
# Theorem 6.14 (A‴): Dirichlet data at every grid point, and the pointwise decomposition of `S − S_Q`

For `h < N` choose (Dirichlet, parameter `Q_D`) `q = dq h ≤ Q_D`, `a = da h` with `(a, q) = 1` and
`|h/N − a/q| ≤ 1/(q Q_D)`. With `β = h/N − a/q`:
`|S(h/N) − S_Q(h/N)| ≤ |E| + (L+1)³ + 1 + (3√(2Q)q + (8A+6)4^A) + [q > Q]·|V(β)|/φ(q)`,
where `E = trig (αc q a) β` is the coprime part minus `μ(q)/φ(q)·V(β)`.
-/

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

/-- Dirichlet data: `(q, a)` -/
noncomputable def dirQ (θ : ℝ) (n : ℕ) (hn : 0 < n) : ℕ := Classical.choose (dirichlet_coprime θ n hn)

lemma dirQ_spec (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    1 ≤ dirQ θ n hn ∧ dirQ θ n hn ≤ n ∧ ∃ a : ℤ, Int.gcd a (dirQ θ n hn) = 1 ∧
      |θ - a / dirQ θ n hn| ≤ 1 / ((dirQ θ n hn : ℝ) * n) :=
  Classical.choose_spec (dirichlet_coprime θ n hn)

noncomputable def dirA (θ : ℝ) (n : ℕ) (hn : 0 < n) : ℤ := Classical.choose (dirQ_spec θ n hn).2.2

lemma dirA_spec (θ : ℝ) (n : ℕ) (hn : 0 < n) :
    Int.gcd (dirA θ n hn) (dirQ θ n hn) = 1 ∧
      |θ - dirA θ n hn / dirQ θ n hn| ≤ 1 / ((dirQ θ n hn : ℝ) * n) :=
  Classical.choose_spec (dirQ_spec θ n hn).2.2

/-- for `θ ∈ [0, 1)` and `n ≥ 2`, the numerator lies in `[0, q]` -/
lemma dirA_range (θ : ℝ) (h0 : 0 ≤ θ) (h1 : θ < 1) (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ dirA θ n (by omega) ∧ dirA θ n (by omega) ≤ dirQ θ n (by omega) := by
  have hq := (dirQ_spec θ n (by omega)).1
  obtain ⟨-, hβ⟩ := dirA_spec θ n (by omega)
  set q := dirQ θ n (by omega)
  set a := dirA θ n (by omega)
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 / ((q : ℝ) * n) ≤ 1 / (2 * q) := one_div_le_one_div_of_le (by positivity) (by nlinarith)
  rw [abs_le] at hβ
  have hqpos : (0 : ℝ) < q := by linarith
  constructor
  · by_contra hneg; push Not at hneg
    have : (a : ℝ) ≤ -1 := by exact_mod_cast (show a ≤ -1 by omega)
    have : (a : ℝ) / q ≤ -1 / q := div_le_div_of_nonneg_right this hqpos.le
    have : (1 : ℝ) / (2 * (q : ℝ)) < 1 / (q : ℝ) := by rw [div_lt_div_iff₀ (by positivity) hqpos]; linarith
    have : (-1 : ℝ) / q = -(1 / (q : ℝ)) := by ring
    linarith
  · by_contra hbig; push Not at hbig
    have : (q : ℝ) + 1 ≤ a := by exact_mod_cast (show (q : ℤ) + 1 ≤ a by omega)
    have : ((q : ℝ) + 1) / q ≤ (a : ℝ) / q := div_le_div_of_nonneg_right this hqpos.le
    have : ((q : ℝ) + 1) / q = 1 + 1 / (q : ℝ) := by field_simp
    have : (1 : ℝ) / (2 * (q : ℝ)) < 1 / (q : ℝ) := by rw [div_lt_div_iff₀ (by positivity) hqpos]; linarith
    linarith

/-- number of prime factors -/
lemma card_primeFactors_lt (q L : ℕ) (hq : 1 ≤ q) (hqL : q < 2 ^ L) : q.primeFactors.card ≤ L := by
  have h1 : 2 ^ q.primeFactors.card ≤ ∏ p ∈ q.primeFactors, p := by
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by rw [prod_const]
      _ ≤ ∏ p ∈ q.primeFactors, p := prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have h2 : ∏ p ∈ q.primeFactors, p ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  by_contra h; push Not at h
  have : 2 ^ L < 2 ^ q.primeFactors.card := Nat.pow_lt_pow_right (by norm_num) h
  omega

/-- the non-coprime part -/
lemma noncoprime_bound (q L : ℕ) (hq : 1 ≤ q) (hqL : q < 2 ^ L) (x : ℕ) (hx : x < 2 ^ L) (θ : ℝ) :
    ‖∑ n ∈ (Icc 1 x).filter (fun n => ¬ Nat.Coprime n q), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ ≤
      ((L : ℝ) + 1) ^ 3 := by
  classical
  set T := ((Icc 1 x).filter (fun n => ¬ Nat.Coprime n q)).filter (fun n => IsPrimePow n)
  have hz : ∀ n ∈ (Icc 1 x).filter (fun n => ¬ Nat.Coprime n q), n ∉ T →
      ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ) = 0 := by
    intro n hn hnT
    have : ¬ IsPrimePow n := fun h => hnT (mem_filter.2 ⟨hn, h⟩)
    rw [vonMangoldt_eq_zero_iff.2 this]; simp
  rw [← sum_subset (filter_subset _ _) hz]
  have hterm : ∀ n ∈ T, ‖((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ ≤ L := by
    intro n hn
    simp only [T, mem_filter, mem_Icc] at hn
    rw [norm_mul, norm_ee, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
    calc (vonMangoldt n : ℝ) ≤ Real.log n := vonMangoldt_le_log
      _ ≤ L := log_le_L L n (by exact_mod_cast (show 0 < n by omega))
          (by exact_mod_cast (show n ≤ 2 ^ L by omega))
  -- count prime powers sharing a prime with q
  have hcard : T.card ≤ q.primeFactors.card * (L + 1) := by
    set f : ℕ → ℕ × ℕ := fun n => (n.minFac, n.factorization n.minFac)
    have hinj : Set.InjOn f T := by
      intro n hn m hm he
      simp only [T, mem_coe, mem_filter] at hn hm
      simp only [f, Prod.mk.injEq] at he
      calc n = n.minFac ^ (n.factorization n.minFac) := hn.2.minFac_pow_factorization_eq.symm
        _ = m.minFac ^ (m.factorization m.minFac) := by rw [he.2, he.1]
        _ = m := hm.2.minFac_pow_factorization_eq
    have hsub : T.image f ⊆ q.primeFactors ×ˢ range (L + 1) := by
      intro y hy
      obtain ⟨n, hn, rfl⟩ := mem_image.1 hy
      simp only [T, mem_filter, mem_Icc] at hn
      obtain ⟨⟨⟨hn1, hnx⟩, hcop⟩, hpp⟩ := hn
      have hp := Nat.minFac_prime (show n ≠ 1 from hpp.ne_one)
      have he := hpp.minFac_pow_factorization_eq
      simp only [f, mem_product, mem_range]
      constructor
      · -- the prime divides q
        rw [Nat.mem_primeFactors]
        refine ⟨hp, ?_, by omega⟩
        by_contra hnd
        apply hcop
        have : Nat.Coprime n.minFac q := (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
        rw [← he]
        exact Nat.Coprime.pow_left _ this
      · have h2 : 2 ^ (n.factorization n.minFac) ≤ n := by
          calc 2 ^ (n.factorization n.minFac) ≤ n.minFac ^ (n.factorization n.minFac) :=
                Nat.pow_le_pow_left hp.two_le _
            _ = n := he
        by_contra h; push Not at h
        have : 2 ^ (L + 1) ≤ 2 ^ (n.factorization n.minFac) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ L < 2 ^ (L + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        omega
    have h1 := card_le_card hsub
    rw [card_image_of_injOn hinj, card_product, card_range] at h1
    exact h1
  have hcq := card_primeFactors_lt q L hq hqL
  calc ‖∑ n ∈ T, ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ ≤ ∑ n ∈ T, ‖((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ T, (L : ℝ) := sum_le_sum hterm
    _ = T.card * L := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((L : ℝ) + 1) ^ 3 := by
        have : (T.card : ℝ) ≤ L * (L + 1) := by
          have : T.card ≤ L * (L + 1) := le_trans hcard (Nat.mul_le_mul_right _ hcq)
          exact_mod_cast this
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith

end E5

namespace E5

open Real Finset ArithmeticFunction ComplexConjugate

/-- **Pointwise decomposition of `S − S_Q`** at a point with Dirichlet data `(q₀, a)`. -/
theorem delta_bound (L Am LD : ℕ) (hQ : 2 * 2 ^ Am ≤ 2 ^ LD) (q0 : ℕ) [NeZero q0] (a : ℤ)
    (ha : Int.gcd a q0 = 1) (hq0L : q0 < 2 ^ L) (θ : ℝ)
    (hβ : |θ - a / q0| ≤ 1 / ((q0 : ℝ) * (2 ^ LD : ℕ))) :
    ‖SL L θ - SQ L (2 ^ Am) θ‖ ≤ ‖trig (Icc 1 (2 ^ L - 1)) (αc q0 a) (θ - a / q0)‖ + ((L : ℝ) + 1) ^ 3 + 1 +
      (3 * √(2 * 2 ^ Am) * q0 + (8 * Am + 6) * 4 ^ Am) +
      (if q0 ≤ 2 ^ Am then 0 else ‖VN (2 ^ L) (θ - a / q0)‖ / Nat.totient q0) := by
  have hq0 : 1 ≤ q0 := Nat.one_le_iff_ne_zero.2 (NeZero.ne q0)
  set β := θ - a / q0
  set x := 2 ^ L - 1
  set cst : ℂ := (moebius q0 : ℂ) / Nat.totient q0
  have hSQ := SQ_approx L Am (2 ^ LD) hQ θ q0 a hq0 ha (by push_cast at hβ ⊢; exact hβ)
  -- coprime part
  have hcop : ∑ n ∈ (Icc 1 x).filter (fun n => Nat.Coprime n q0), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ) =
      trig (Icc 1 x) (αc q0 a) β + cst * ∑ n ∈ Icc 1 x, ee (n * β) := by
    unfold trig αc
    simp_rw [sub_mul, sum_sub_distrib]
    rw [sum_filter, ← mul_sum]
    simp only [cst, sub_add_cancel]
    apply sum_congr rfl; intro n _
    split_ifs
    · rw [mul_assoc, ← ee_add]; congr 2; simp only [β]; ring
    · simp
  have hdec : SL L θ - SQ L (2 ^ Am) θ = trig (Icc 1 x) (αc q0 a) β +
      ∑ n ∈ (Icc 1 x).filter (fun n => ¬ Nat.Coprime n q0), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ) - cst +
      (cst * VN (2 ^ L) β - (if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0)) +
      ((if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0) - SQ L (2 ^ Am) θ) := by
    rw [SL_eq, ← sum_filter_add_sum_filter_not _ (fun n => Nat.Coprime n q0), hcop, VN_eq]
    ring
  rw [hdec]
  have hP := noncoprime_bound q0 L hq0 hq0L x (by omega) θ
  have hc1 : ‖cst‖ ≤ 1 := cst_norm_le q0
  have hite : ‖cst * VN (2 ^ L) β - (if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0)‖ ≤
      (if q0 ≤ 2 ^ Am then 0 else ‖VN (2 ^ L) β‖ / Nat.totient q0) := by
    split_ifs with h
    · simp
    · rw [sub_zero, norm_mul]
      simp only [cst]
      rw [norm_div, Complex.norm_intCast, Complex.norm_natCast, div_mul_eq_mul_div, mul_comm]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      calc ‖VN (2 ^ L) β‖ * |((moebius q0 : ℤ) : ℝ)| ≤ ‖VN (2 ^ L) β‖ * 1 :=
            mul_le_mul_of_nonneg_left (moebius_abs_le q0) (norm_nonneg _)
        _ = _ := mul_one _
  have hsq : ‖(if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0) - SQ L (2 ^ Am) θ‖ ≤
      3 * √(2 * 2 ^ Am) * q0 + (8 * Am + 6) * 4 ^ Am := by
    rw [norm_sub_rev]; simpa [cst, β] using hSQ
  calc _ ≤ ‖trig (Icc 1 x) (αc q0 a) β‖ +
        ‖∑ n ∈ (Icc 1 x).filter (fun n => ¬ Nat.Coprime n q0), ((vonMangoldt n : ℝ) : ℂ) * ee (n * θ)‖ + ‖cst‖ +
        ‖cst * VN (2 ^ L) β - (if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0)‖ +
        ‖(if q0 ≤ 2 ^ Am then cst * VN (2 ^ L) β else 0) - SQ L (2 ^ Am) θ‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
        exact norm_add_le _ _
    _ ≤ _ := by linarith

end E5
