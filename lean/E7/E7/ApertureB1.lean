import E7.ApertureRest
import E6.Variance

/-!
# E7 / Proposition `prop:barriers-aperture`: the equidistribution input from Bourgain's bound

The complete model: exponents `a ∈ (ℤ/T)^K` uniform, `T` any period of `2` modulo the primes in play, shift
`s(a) = Σ_i 2^{a_i}`. For a squarefree modulus `M = Π_S q`:
* `count_formula`: `#{a : s(a) ≡ β (M)} = M⁻¹ Σ_ξ e(−ξβ/M) (Σ_{j<T} e(ξ 2^j/M))^K`;
* `reduce`: a nonzero frequency `ξ` modulo `M` is a unit frequency modulo the product `M_R` of the primes of `S`
  not dividing it (`e(ξ n/M) = e(ξ' n/M_R)`);
* `exp_sum_bound` (named input `BourgainArb`, the paper's Bourgain bound for arbitrary moduli at `t = T`):
  `|Σ_{j<T} e(ξ 2^j/M)| ≤ T H^{−uε/b}` for `ξ ≠ 0`, when every `q ∈ S` has `q ≤ H^v`, `ord_q(2) > H^{u/b}` and
  `|S| ≤ m + 2`;
* `count_bound`: `|#{a : s(a) ≡ β (M)} − T^K/M| ≤ T^K H^{−uεK/b}`.
-/

open Finset Real
open Erdos10.Variance

namespace E7.Aperture

/-- **Bourgain's bound for arbitrary moduli** (complete sums), as quoted in the paper (lemma `lem:barriers-BC`(a)
with `t = T`, `ϑ = 2`; Bourgain–Kim Theorem 2.3): for `δ > 0` and `C₀` there is `ε > 0` such that for every odd
`N > 1` with fewer than `C₀` prime factors (with multiplicity) and `ord_p(2) > N^δ` for every `p ∣ N`,
`|Σ_{s<T} e(ξ 2^s/N)| < T^{1−ε}` for every unit `ξ`, `T = ord_N(2)`. -/
def BourgainArb : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ C₀ : ℕ, ∃ ε : ℝ, 0 < ε ∧ ∀ N : ℕ, 1 < N → Odd N → N.primeFactorsList.length < C₀ →
    (∀ p ∈ N.primeFactors, (N : ℝ) ^ δ < orderOf (2 : ZMod p)) →
    ∀ ξ : ZMod N, IsUnit ξ →
      ‖∑ s ∈ range (orderOf (2 : ZMod N)), ee N (ξ * 2 ^ s)‖ < (orderOf (2 : ZMod N) : ℝ) ^ (1 - ε)

lemma ee_natCast (M : ℕ) (hM : M ≠ 0) (n : ℕ) :
    ee M (n : ZMod M) = Complex.exp (2 * Real.pi * Complex.I * n / M) := by
  unfold ee
  rw [ZMod.val_natCast]
  have hn : (n : ℂ) = (n % M : ℕ) + (n / M : ℕ) * M := by
    have := Nat.mod_add_div n M; exact_mod_cast (by rw [mul_comm]; omega : n = n % M + n / M * M)
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM
  rw [show 2 * Real.pi * Complex.I * (n : ℂ) / M =
      2 * Real.pi * Complex.I * ((n % M : ℕ) : ℂ) / M + ((n / M : ℕ) : ℂ) * (2 * Real.pi * Complex.I) by
    rw [hn]; field_simp]
  rw [Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]

lemma norm_ee (M : ℕ) (x : ZMod M) : ‖ee M x‖ = 1 := by
  unfold ee
  rw [Complex.norm_exp]
  have : (2 * Real.pi * Complex.I * (x.val : ℂ) / M).re = 0 := by
    simp [Complex.div_re, Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_zero]

lemma prod_pos_of_primes (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) : 0 < ∏ q ∈ S, q :=
  prod_pos (fun q hq => (hS q hq).pos)

lemma primeFactorsList_length_prod (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) :
    (∏ q ∈ S, q).primeFactorsList.length = S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, card_insert_of_notMem ha]
    have hpa := hS a (mem_insert_self a s)
    have hs : ∀ q ∈ s, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have h0 : (∏ q ∈ s, q) ≠ 0 := (prod_pos_of_primes s hs).ne'
    rw [(Nat.perm_primeFactorsList_mul hpa.ne_zero h0).length_eq, List.length_append,
      Nat.primeFactorsList_prime hpa, ih hs]
    simp; ring

/-- **reduction of a nonzero frequency to a unit frequency** -/
theorem reduce (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime) (ξ : ZMod (∏ q ∈ S, q)) (hξ : ξ ≠ 0) :
    ∃ R ⊆ S, R.Nonempty ∧ ∃ ξ' : ZMod (∏ q ∈ R, q), IsUnit ξ' ∧
      ∀ n : ℕ, ee (∏ q ∈ S, q) (ξ * n) = ee (∏ q ∈ R, q) (ξ' * n) := by
  classical
  have hM : 0 < ∏ q ∈ S, q := prod_pos_of_primes S hS
  haveI : NeZero (∏ q ∈ S, q) := ⟨hM.ne'⟩
  set R := S.filter (fun q => ¬ q ∣ ξ.val)
  set D := ∏ q ∈ S.filter (fun q => q ∣ ξ.val), q
  have hMRD : ∏ q ∈ S, q = (∏ q ∈ R, q) * D := (prod_filter_not_mul_prod_filter S (fun q => q ∣ ξ.val) id).symm
  have hRpos : 0 < ∏ q ∈ R, q := prod_pos_of_primes R (fun q hq => hS q (mem_filter.mp hq).1)
  have hDpos : 0 < D := prod_pos_of_primes _ (fun q hq => hS q (mem_filter.mp hq).1)
  have hDdvd : D ∣ ξ.val := Finset.prod_primes_dvd _ (fun q hq => (hS q (mem_filter.mp hq).1).prime)
    (fun q hq => (mem_filter.mp hq).2)
  obtain ⟨c, hc⟩ := hDdvd
  refine ⟨R, filter_subset _ _, ?_, (c : ZMod (∏ q ∈ R, q)), ?_, ?_⟩
  · -- `R ≠ ∅`
    by_contra hR
    rw [not_nonempty_iff_eq_empty] at hR
    have hRe : ∏ q ∈ R, q = 1 := by rw [hR, prod_empty]
    rw [hRe, one_mul] at hMRD
    have : (∏ q ∈ S, q) ∣ ξ.val := Dvd.dvd.trans (dvd_of_eq hMRD) ⟨c, hc⟩
    have hval : ξ.val = 0 := Nat.eq_zero_of_dvd_of_lt this (ZMod.val_lt ξ)
    exact hξ ((ZMod.val_eq_zero ξ).mp hval)
  · -- `ξ'` is a unit
    rw [ZMod.isUnit_iff_coprime]
    apply Nat.Coprime.prod_right
    intro q hq
    rw [mem_filter] at hq
    have hqp := hS q hq.1
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hqp]
    intro hqc
    exact hq.2 (hc ▸ Dvd.dvd.mul_left hqc D)
  · intro n
    have h1 : ξ * (n : ZMod (∏ q ∈ S, q)) = ((ξ.val * n : ℕ) : ZMod (∏ q ∈ S, q)) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    have h2 : (c : ZMod (∏ q ∈ R, q)) * (n : ZMod (∏ q ∈ R, q)) = ((c * n : ℕ) : ZMod (∏ q ∈ R, q)) := by push_cast; rfl
    rw [h1, h2, ee_natCast _ hM.ne', ee_natCast _ hRpos.ne']
    congr 1
    rw [hc]
    rw [show ((∏ q ∈ S, q : ℕ) : ℂ) = ((∏ q ∈ R, q : ℕ) : ℂ) * (D : ℂ) by rw [hMRD]; push_cast; ring]
    have hD0 : (D : ℂ) ≠ 0 := by exact_mod_cast hDpos.ne'
    have hR0 : ((∏ q ∈ R, q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hRpos.ne'
    push_cast
    field_simp

/-- **the exponential sum bound** -/
theorem exp_sum_bound (hB : BourgainArb) (m : ℕ) (u v b : ℝ) (hu : 0 < u) (hv : 0 < v) (hb : 0 < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (H : ℝ), 1 ≤ H → ∀ (S : Finset ℕ), (∀ q ∈ S, q.Prime ∧ q ≠ 2) → S.card ≤ m + 2 →
      (∀ q ∈ S, (q : ℝ) ≤ H ^ v) → (∀ q ∈ S, H ^ (u / b) < orderOf (2 : ZMod q)) →
      ∀ T : ℕ, 0 < T → (2 : ZMod (∏ q ∈ S, q)) ^ T = 1 →
      ∀ ξ : ZMod (∏ q ∈ S, q), ξ ≠ 0 →
        ‖∑ j ∈ range T, ee (∏ q ∈ S, q) (ξ * 2 ^ j)‖ ≤ T * H ^ (-(u / b * ε)) := by
  set δ := u / (b * v * (m + 2))
  have hδ : 0 < δ := by positivity
  obtain ⟨ε, hε, hBε⟩ := hB δ hδ (m + 3)
  refine ⟨ε, hε, ?_⟩
  intro H hH S hS hSc hSv hSo T hT h2 ξ hξ
  have hSp : ∀ q ∈ S, q.Prime := fun q hq => (hS q hq).1
  obtain ⟨R, hRS, hRne, ξ', hξ', heq⟩ := reduce S hSp ξ hξ
  have hRp : ∀ q ∈ R, q.Prime := fun q hq => hSp q (hRS hq)
  have hMR0 : 0 < ∏ q ∈ R, q := prod_pos_of_primes R hRp
  haveI : NeZero (∏ q ∈ R, q) := ⟨hMR0.ne'⟩
  -- the sum through `ξ'`
  have hsum : ∑ j ∈ range T, ee (∏ q ∈ S, q) (ξ * 2 ^ j) = ∑ j ∈ range T, ee (∏ q ∈ R, q) (ξ' * 2 ^ j) := by
    apply sum_congr rfl; intro j _
    have := heq (2 ^ j); push_cast at this; exact this
  rw [hsum]
  -- the period `T_R`
  set TR := orderOf (2 : ZMod (∏ q ∈ R, q))
  have hdvd : (∏ q ∈ R, q) ∣ ∏ q ∈ S, q := prod_dvd_prod_of_subset _ _ _ hRS
  have h2R : (2 : ZMod (∏ q ∈ R, q)) ^ T = 1 := by
    have := congrArg (ZMod.castHom hdvd (ZMod (∏ q ∈ R, q))) h2
    rwa [map_pow, map_ofNat, map_one] at this
  have hTR : TR ∣ T := orderOf_dvd_of_pow_eq_one h2R
  have hTR0 : 0 < TR := by
    rcases Nat.eq_zero_or_pos TR with h | h
    · rw [h, zero_dvd_iff] at hTR; omega
    · exact h
  obtain ⟨k, hk⟩ := hTR
  have hper : ∀ j, ee (∏ q ∈ R, q) (ξ' * 2 ^ (j + TR)) = ee (∏ q ∈ R, q) (ξ' * 2 ^ j) := by
    intro j; rw [pow_add, pow_orderOf_eq_one, mul_one]
  rw [hk, mul_comm TR k, sum_range_periodic (fun j => ee (∏ q ∈ R, q) (ξ' * 2 ^ j)) TR k hper]
  -- Bourgain on `M_R`
  have hMR1 : 1 < (∏ q ∈ R, q) := by
    obtain ⟨q, hq⟩ := hRne
    have hq2 := (hRp q hq).two_le
    calc 1 < q := by omega
      _ ≤ (∏ q ∈ R, q) := Nat.le_of_dvd hMR0 (dvd_prod_of_mem _ hq)
  have hMRodd : Odd (∏ q ∈ R, q) := by
    apply Finset.prod_induction _ Odd (fun a b ha hb => ha.mul hb) odd_one
    intro q hq
    exact (hRp q hq).odd_of_ne_two (hS q (hRS hq)).2
  have hlen : (∏ q ∈ R, q).primeFactorsList.length < m + 3 := by
    rw [primeFactorsList_length_prod R hRp]
    have := card_le_card hRS; omega
  have hMRle : ((∏ q ∈ R, q : ℕ) : ℝ) ≤ H ^ (v * (m + 2)) := by
    have h1 : ((∏ q ∈ R, q : ℕ) : ℝ) ≤ ∏ _q ∈ R, H ^ v := by
      push_cast
      exact prod_le_prod₀ (fun q _ => by positivity) (fun q hq => hSv q (hRS hq))
    rw [prod_const] at h1
    refine h1.trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    apply Real.rpow_le_rpow_of_exponent_le hH
    have : (R.card : ℝ) ≤ m + 2 := by exact_mod_cast (card_le_card hRS).trans hSc
    nlinarith
  have hfac : ∀ p ∈ (∏ q ∈ R, q).primeFactors, ((∏ q ∈ R, q : ℕ) : ℝ) ^ δ < orderOf (2 : ZMod p) := by
    intro p hp
    rw [Nat.primeFactors_prod hRp] at hp
    refine lt_of_le_of_lt ?_ (hSo p (hRS hp))
    calc ((∏ q ∈ R, q : ℕ) : ℝ) ^ δ ≤ (H ^ (v * (m + 2))) ^ δ := Real.rpow_le_rpow (by positivity) hMRle hδ.le
      _ = H ^ (u / b) := by
          rw [← Real.rpow_mul (by linarith)]; congr 1; simp only [δ]; field_simp
  have hbg := hBε (∏ q ∈ R, q) hMR1 hMRodd hlen hfac ξ' hξ'
  -- `T_R ≥ H^{u/b}`
  have hTRge : H ^ (u / b) ≤ TR := by
    obtain ⟨q, hq⟩ := hRne
    have hqd : q ∣ (∏ q ∈ R, q) := dvd_prod_of_mem _ hq
    have h2q : (2 : ZMod q) ^ TR = 1 := by
      have := congrArg (ZMod.castHom hqd (ZMod q)) (pow_orderOf_eq_one (2 : ZMod (∏ q ∈ R, q)))
      rwa [map_pow, map_ofNat, map_one] at this
    have : orderOf (2 : ZMod q) ≤ TR := Nat.le_of_dvd hTR0 (orderOf_dvd_of_pow_eq_one h2q)
    exact (hSo q (hRS hq)).le.trans (by exact_mod_cast this)
  have hTRr : (0 : ℝ) < TR := by exact_mod_cast hTR0
  have hHub : 0 < H ^ (u / b) := Real.rpow_pos_of_pos (by linarith) _
  calc ‖(k : ℂ) * ∑ j ∈ range TR, ee (∏ q ∈ R, q) (ξ' * 2 ^ j)‖ = k * ‖∑ j ∈ range TR, ee (∏ q ∈ R, q) (ξ' * 2 ^ j)‖ := by
        rw [norm_mul, Complex.norm_natCast]
    _ ≤ k * (TR : ℝ) ^ (1 - ε) := mul_le_mul_of_nonneg_left hbg.le (Nat.cast_nonneg k)
    _ = (k * TR : ℝ) * (TR : ℝ) ^ (-ε) := by
        rw [show (1 - ε) = 1 + -ε by ring, Real.rpow_add hTRr, Real.rpow_one]; ring
    _ ≤ (k * TR : ℝ) * (H ^ (u / b)) ^ (-ε) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_nonpos hHub hTRge (by linarith)
    _ = ((k * TR : ℕ) : ℝ) * H ^ (-(u / b * ε)) := by
        rw [← Real.rpow_mul (by linarith)]; push_cast; ring_nf

/-- **the count formula** -/
theorem count_formula (M : ℕ) [NeZero M] (K T : ℕ) (β : ZMod M) :
    (((univ.filter fun a : Fin K → Fin T => shift M a = β).card : ℕ) : ℂ) =
      (M : ℂ)⁻¹ * ∑ ξ : ZMod M, ee M (-(ξ * β)) * (∑ j ∈ range T, ee M (ξ * 2 ^ j)) ^ K := by
  have horth : ∀ y : ZMod M, ∑ ξ : ZMod M, ee M (ξ * y) = if y = 0 then (M : ℂ) else 0 := by
    intro y
    simp_rw [ee_eq_stdAddChar]
    rw [AddChar.sum_mulShift y (ZMod.isPrimitive_stdAddChar M), ZMod.card]
    split_ifs <;> simp
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne M
  rw [card_filter, Nat.cast_sum]
  have e1 : ∀ a : Fin K → Fin T, (((if shift M a = β then 1 else 0 : ℕ)) : ℂ) =
      (M : ℂ)⁻¹ * ∑ ξ : ZMod M, ee M (ξ * (shift M a - β)) := by
    intro a
    rw [horth]
    by_cases h : shift M a = β
    · rw [if_pos h, if_pos (sub_eq_zero.mpr h)]; field_simp; simp
    · rw [if_neg h, if_neg (fun h' => h (sub_eq_zero.mp h'))]; simp
  simp_rw [e1]
  rw [← mul_sum, sum_comm]
  congr 1
  apply sum_congr rfl; intro ξ _
  have : ∀ a : Fin K → Fin T, ee M (ξ * (shift M a - β)) = ee M (-(ξ * β)) * ee M (ξ * shift M a) := by
    intro a
    rw [ee_eq_stdAddChar, ee_eq_stdAddChar, ee_eq_stdAddChar, ← AddChar.map_add_eq_mul]; congr 1; ring
  simp_rw [this]
  rw [← mul_sum, sum_ee_shift]

/-- **the count bound** -/
theorem count_bound (M : ℕ) [NeZero M] (K T : ℕ) (β : ZMod M) (B : ℝ) (hB0 : 0 ≤ B)
    (hξ : ∀ ξ : ZMod M, ξ ≠ 0 → ‖∑ j ∈ range T, ee M (ξ * 2 ^ j)‖ ≤ T * B) :
    |((univ.filter fun a : Fin K → Fin T => shift M a = β).card : ℝ) - (T : ℝ) ^ K / M| ≤ (T : ℝ) ^ K * B ^ K := by
  have hM : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hf := count_formula M K T β
  rw [← sum_erase_add _ _ (mem_univ (0 : ZMod M))] at hf
  have h0 : ee M (-((0 : ZMod M) * β)) * (∑ j ∈ range T, ee M ((0 : ZMod M) * 2 ^ j)) ^ K = (T : ℂ) ^ K := by
    simp [ee]
  rw [h0] at hf
  have hdiff : (((univ.filter fun a : Fin K → Fin T => shift M a = β).card : ℝ) : ℂ) - (((T : ℝ) ^ K / M : ℝ) : ℂ) =
      (M : ℂ)⁻¹ * ∑ ξ ∈ univ.erase (0 : ZMod M), ee M (-(ξ * β)) * (∑ j ∈ range T, ee M (ξ * 2 ^ j)) ^ K := by
    push_cast
    rw [hf]; field_simp; ring
  have hnorm : ‖(M : ℂ)⁻¹ * ∑ ξ ∈ univ.erase (0 : ZMod M), ee M (-(ξ * β)) * (∑ j ∈ range T, ee M (ξ * 2 ^ j)) ^ K‖ ≤
      (T : ℝ) ^ K * B ^ K := by
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hs : ‖∑ ξ ∈ univ.erase (0 : ZMod M), ee M (-(ξ * β)) * (∑ j ∈ range T, ee M (ξ * 2 ^ j)) ^ K‖ ≤
        ∑ _ξ ∈ univ.erase (0 : ZMod M), (T * B) ^ K := by
      refine (norm_sum_le _ _).trans (sum_le_sum (fun ξ hξ0 => ?_))
      rw [norm_mul, norm_ee, one_mul, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hξ ξ (ne_of_mem_erase hξ0)) K
    have hcard : ((univ.erase (0 : ZMod M)).card : ℝ) ≤ M := by
      rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]; push_cast
      have : 1 ≤ M := Nat.pos_of_ne_zero (NeZero.ne M)
      rw [Nat.cast_sub this]; push_cast; linarith
    rw [sum_const, nsmul_eq_mul] at hs
    calc (M : ℝ)⁻¹ * ‖∑ ξ ∈ univ.erase (0 : ZMod M), ee M (-(ξ * β)) * (∑ j ∈ range T, ee M (ξ * 2 ^ j)) ^ K‖
        ≤ (M : ℝ)⁻¹ * (((univ.erase (0 : ZMod M)).card : ℝ) * (T * B) ^ K) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ ≤ (M : ℝ)⁻¹ * ((M : ℝ) * (T * B) ^ K) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (T : ℝ) ^ K * B ^ K := by field_simp; ring
  have := congrArg norm hdiff
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at this
  rw [this]; exact hnorm

end E7.Aperture
