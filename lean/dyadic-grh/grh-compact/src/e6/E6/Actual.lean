import E6.BoxVariance
import E6.Cantelli

/-!
# Corollary 8.13 (`cor:fixed-actual`, "Corollary 2"): actual integers, unconditionally

`D_X(n) = V^{-1} Pr_a[(n - s(a), P) = 1]`, `a` uniform in `[0, H)^K`, `H = ⌊log₂(X/(4K))⌋`,
`P` the product of the odd primes up to `(log X)^3`. Then
`#{n ∈ [X, 2X] : D_X(n) < 1/2} ≤ (4Δ_K + o(1)) X`,
modulo the fundamental lemma of sieve theory (both moments of `D_X` over `n` equal the moments
of the box model modulo `P` up to `1 + o(1)`; `FundamentalLemmaInput`).

Kernel parts: the box-model variance `≤ Δ_K + o(1)` (box Parseval, `ψ_{e,H} → φ_e`,
`Σ_{e | P} w(e)/H → 0`, dominated convergence) and Chebyshev.
-/

open Finset Filter
open scoped Classical

namespace Erdos10.Variance

/-! ## Box-law bounds -/

lemma count_class_le (H T j : ℕ) (hT : 0 < T) :
    ((range H).filter (fun j' => j' ≡ j [MOD T])).card ≤ H / T + 1 := by
  have hinj : Set.InjOn (fun j' => j' / T) (((range H).filter (fun j' => j' ≡ j [MOD T])) : Set ℕ) := by
    intro a ha b hb h
    rw [Finset.mem_coe, mem_filter, mem_range] at ha hb
    unfold Nat.ModEq at ha hb
    simp only at h
    have ha' := Nat.div_add_mod a T
    have hb' := Nat.div_add_mod b T
    rw [← ha', ← hb', h, ha.2.trans hb.2.symm]
  have hsub : ((range H).filter (fun j' => j' ≡ j [MOD T])).image (· / T) ⊆ range (H / T + 1) := by
    intro x hx
    simp only [mem_image, mem_filter, mem_range] at hx
    obtain ⟨a, ⟨ha, _⟩, rfl⟩ := hx
    simp only [mem_range]
    exact Nat.lt_succ_of_le (Nat.div_le_div_right ha.le)
  calc ((range H).filter (fun j' => j' ≡ j [MOD T])).card
      = (((range H).filter (fun j' => j' ≡ j [MOD T])).image (· / T)).card := (card_image_of_injOn hinj).symm
    _ ≤ (range (H / T + 1)).card := card_le_card hsub
    _ = H / T + 1 := card_range _

lemma two_pow_eq_iff {e : ℕ} (he : Odd e) (a b : ℕ) :
    (2 : ZMod e) ^ a = 2 ^ b ↔ a ≡ b [MOD ordTwo e] := by
  have hu := isUnit_two he
  have h : orderOf hu.unit = ordTwo e := by
    rw [ordTwo, ← orderOf_units, IsUnit.unit_spec]
  rw [← h, ← pow_eq_pow_iff_modEq, ← Units.val_inj, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec]

/-- **Box Parseval bound.** `Σ_{ξ mod e} |ψ_{e,H}(ξ)|² ≤ e (1/T_e + 1/H)` for odd `e`, `H > 0`. -/
theorem parseval_box {e : ℕ} [NeZero e] (he : Odd e) (H : ℕ) (hH : 0 < H) :
    ∑ ξ : ZMod e, ‖phiT e H ξ‖ ^ 2 ≤ (e : ℝ) * (1 / ordTwo e + 1 / H) := by
  have hT := ordTwo_pos he
  set T := ordTwo e
  -- exact value
  have hval : ∑ ξ : ZMod e, ‖phiT e H ξ‖ ^ 2 = (e : ℝ) * ((H : ℝ)⁻¹) ^ 2 *
      ∑ j ∈ range H, (((range H).filter (fun j' => j' ≡ j [MOD T])).card : ℝ) := by
    apply Complex.ofReal_injective
    push_cast
    have hsq : ∀ ξ : ZMod e, ((‖phiT e H ξ‖ ^ 2 : ℝ) : ℂ) =
        ((H : ℂ)⁻¹) ^ 2 * ∑ j ∈ range H, ∑ j' ∈ range H, ee e (ξ * (2 ^ j - 2 ^ j')) := by
      intro ξ
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
      simp only [phiT, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
      rw [show ∀ a b c : ℂ, (a * b) * (a * c) = a ^ 2 * (b * c) from fun a b c => by ring,
        Finset.sum_mul_sum]
      simp only [ee_mul_sub]
    push_cast at hsq
    simp only [hsq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (s := (univ : Finset (ZMod e))) (t := range H)]
    have hin : ∀ j ∈ range H, ∀ j' ∈ range H,
        ∑ ξ : ZMod e, ee e (ξ * (2 ^ j - 2 ^ j')) = if j' ≡ j [MOD T] then (e : ℂ) else 0 := by
      intro j _ j' _
      rw [sum_ee_mul]
      congr 1
      apply propext
      rw [sub_eq_zero, eq_comm, two_pow_eq_iff he]
    rw [Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun j' hj' => hin j hj j' hj'))]
    simp only [← Finset.sum_filter, sum_const, nsmul_eq_mul]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hval]
  have hcount : ∑ j ∈ range H, (((range H).filter (fun j' => j' ≡ j [MOD T])).card : ℝ) ≤
      H * ((H : ℝ) / T + 1) := by
    calc ∑ j ∈ range H, (((range H).filter (fun j' => j' ≡ j [MOD T])).card : ℝ)
        ≤ ∑ j ∈ range H, ((H : ℝ) / T + 1) := by
          apply sum_le_sum
          intro j _
          have h1 := count_class_le H T j hT
          have h2 : ((H / T : ℕ) : ℝ) ≤ (H : ℝ) / T := Nat.cast_div_le
          calc (((range H).filter (fun j' => j' ≡ j [MOD T])).card : ℝ) ≤ ((H / T + 1 : ℕ) : ℝ) := by
                exact_mod_cast h1
            _ ≤ (H : ℝ) / T + 1 := by push_cast; linarith
      _ = H * ((H : ℝ) / T + 1) := by rw [sum_const, card_range, nsmul_eq_mul]
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  calc (e : ℝ) * ((H : ℝ)⁻¹) ^ 2 * ∑ j ∈ range H, (((range H).filter (fun j' => j' ≡ j [MOD T])).card : ℝ)
      ≤ (e : ℝ) * ((H : ℝ)⁻¹) ^ 2 * (H * ((H : ℝ) / T + 1)) := by
        apply mul_le_mul_of_nonneg_left hcount (by positivity)
    _ = (e : ℝ) * (1 / T + 1 / H) := by field_simp

lemma norm_phiT_le_one {e : ℕ} [NeZero e] (H : ℕ) (ξ : ZMod e) : ‖phiT e H ξ‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos H with rfl | hH
  · simp [phiT]
  unfold phiT
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have : ‖∑ j ∈ range H, ee e (ξ * 2 ^ j)‖ ≤ H := by
    refine (norm_sum_le _ _).trans ?_
    simp [norm_ee]
  have hH' : (0 : ℝ) < H := by exact_mod_cast hH
  rw [inv_mul_le_iff₀ hH', mul_one]; exact this

/-- **Box `e`-term bound.** `c_e Σ_{supp ξ = e} |ψ_{e,H}(ξ)|^{2K} ≤ w(e)(1/T_e + 1/H)`. -/
theorem eterm_box_le {e : ℕ} (he : Odd e) (hsq : Squarefree e) (K H : ℕ) (hK : 1 ≤ K) (hH : 0 < H) :
    cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e H (m : ZMod e)‖ ^ (2 * K) ≤
      ww e * (1 / ordTwo e + 1 / H) := by
  haveI : NeZero e := ⟨by rintro rfl; simp at he⟩
  have h1 : ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e H (m : ZMod e)‖ ^ (2 * K) ≤
      ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e H (m : ZMod e)‖ ^ 2 := by
    apply sum_le_sum
    intro m _
    exact pow_le_pow_of_le_one (norm_nonneg _) (norm_phiT_le_one H _) (by omega)
  have h2 : ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e H (m : ZMod e)‖ ^ 2 ≤
      (e : ℝ) * (1 / ordTwo e + 1 / H) := by
    rw [← ge_iff_le]
    refine le_trans ?_ (parseval_box he H hH)
    have hinj : Set.InjOn (fun m : ℕ => (m : ZMod e)) ((range e).filter (fun m => Nat.Coprime m e) : Set ℕ) := by
      intro a ha b hb h
      simp only [coe_filter, mem_range, Set.mem_setOf_eq] at ha hb
      have := congrArg ZMod.val h
      simp only [ZMod.val_natCast] at this
      rwa [Nat.mod_eq_of_lt ha.1, Nat.mod_eq_of_lt hb.1] at this
    rw [← Finset.sum_image (f := fun ξ : ZMod e => ‖phiT e H ξ‖ ^ 2) hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
  have h3 := cc_mul_le_ww he hsq
  have hpos : (0 : ℝ) ≤ 1 / ordTwo e + 1 / H := by positivity
  calc cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e H (m : ZMod e)‖ ^ (2 * K)
      ≤ cc e * ((e : ℝ) * (1 / ordTwo e + 1 / H)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (cc_nonneg e)
    _ = (cc e * e) * (1 / ordTwo e + 1 / H) := by ring
    _ ≤ ww e * (1 / ordTwo e + 1 / H) := mul_le_mul_of_nonneg_right h3 hpos

/-- `|ψ_{e,H}(ξ) - φ_e(ξ)| ≤ 2 T_e / H`. -/
lemma phiT_sub_phi_le {e : ℕ} [NeZero e] (he : Odd e) (H : ℕ) (hH : 0 < H) (ξ : ZMod e) :
    ‖phiT e H ξ - phi e ξ‖ ≤ 2 * ordTwo e / H := by
  have hT := ordTwo_pos he
  set T := ordTwo e
  set f : ℕ → ℂ := fun j => ee e (ξ * 2 ^ j)
  have hper : ∀ j, f (j + T) = f j := by
    intro j; simp only [f]; rw [pow_add, show (2 : ZMod e) ^ T = 1 from pow_orderOf_eq_one _, mul_one]
  have hHq := Nat.div_add_mod' H T
  have hsplit : ∑ j ∈ range H, f j = ((H / T : ℕ) : ℂ) * ∑ j ∈ range T, f j + ∑ j ∈ range (H % T), f j := by
    conv_lhs => rw [← hHq]
    rw [Finset.sum_range_add, sum_range_periodic f T (H / T) hper]
    simp only [periodic_mul f T hper]
  have hphi : ∑ j ∈ range T, f j = (T : ℂ) * phi e ξ := by
    rw [phi]; have : (T : ℂ) ≠ 0 := by exact_mod_cast hT.ne'
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]
  have hH' : (H : ℂ) ≠ 0 := by exact_mod_cast hH.ne'
  have hHr : (0 : ℝ) < H := by exact_mod_cast hH
  have key : phiT e H ξ - phi e ξ = (H : ℂ)⁻¹ * (∑ j ∈ range (H % T), f j - ((H % T : ℕ) : ℂ) * phi e ξ) := by
    rw [phiT, show (∑ j ∈ range H, ee e (ξ * 2 ^ j)) = ∑ j ∈ range H, f j from rfl, hsplit, hphi]
    have hc : (H : ℂ) = ((H / T : ℕ) : ℂ) * T + ((H % T : ℕ) : ℂ) := by exact_mod_cast hHq.symm
    field_simp
    rw [hc]; ring
  rw [key, norm_mul, norm_inv, Complex.norm_natCast]
  have hr : ((H % T : ℕ) : ℝ) ≤ T := by exact_mod_cast (Nat.mod_lt H hT).le
  have h1 : ‖∑ j ∈ range (H % T), f j - ((H % T : ℕ) : ℂ) * phi e ξ‖ ≤ 2 * T := by
    calc _ ≤ ‖∑ j ∈ range (H % T), f j‖ + ‖((H % T : ℕ) : ℂ) * phi e ξ‖ := norm_sub_le _ _
      _ ≤ (H % T : ℕ) + (H % T : ℕ) * 1 := by
          gcongr
          · refine (norm_sum_le _ _).trans ?_
            simp [f, norm_ee]
          · rw [norm_mul, Complex.norm_natCast]
            exact mul_le_mul_of_nonneg_left (norm_phi_le_one he ξ) (Nat.cast_nonneg _)
      _ ≤ 2 * T := by linarith
  rw [inv_mul_le_iff₀ hHr]
  calc _ ≤ 2 * (T : ℝ) := h1
    _ = (H : ℝ) * (2 * T / H) := by field_simp

lemma tendsto_phiT {e : ℕ} [NeZero e] (he : Odd e) (ξ : ZMod e) :
    Tendsto (fun H : ℕ => phiT e H ξ) atTop (nhds (phi e ξ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb : Tendsto (fun H : ℕ => 2 * (ordTwo e : ℝ) / H) atTop (nhds 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat (2 * (ordTwo e : ℝ))
    exact this
  refine squeeze_zero' (Eventually.of_forall (fun H => norm_nonneg _)) ?_ hb
  filter_upwards [eventually_ge_atTop 1] with H hH
  exact phiT_sub_phi_le he H hH ξ

/-! ## `Σ_{e | P} w(e) ≤ ∏_{q ∈ Q} (1 + 1/(q-2)) ≤ e^{13.5} m^{12}` -/

lemma sum_ww_divisors_le (Q : Finset ℕ) [hQ : Fact (∀ q ∈ Q, q.Prime)] (hodd : ∀ q ∈ Q, q ≠ 2) :
    ∑ e ∈ (PP Q).divisors, ww e ≤ ∏ q ∈ Q, (((q : ℝ) - 2)⁻¹ + 1) := by
  have hq3 : ∀ q ∈ Q, (3 : ℝ) ≤ q := by
    intro q hq; have := (hQ.out q hq).two_le; have := hodd q hq
    exact_mod_cast (by omega : 3 ≤ q)
  rw [Finset.prod_add]
  simp only [prod_const_one, mul_one]
  have hsqP := squarefree_PP Q
  have hpf : (PP Q).primeFactors = Q := Nat.primeFactors_prod (fun p hp => hQ.out p hp)
  have hinj : Set.InjOn Nat.primeFactors ((PP Q).divisors : Set ℕ) := by
    intro a ha b hb h
    have ha' := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors ha)
    have hb' := hsqP.squarefree_of_dvd (Nat.dvd_of_mem_divisors hb)
    rw [← Nat.prod_primeFactors_of_squarefree ha', ← Nat.prod_primeFactors_of_squarefree hb']
    rw [h]
  have hsub : (PP Q).divisors.image Nat.primeFactors ⊆ Q.powerset := by
    intro t ht
    simp only [mem_image] at ht
    obtain ⟨e, he, rfl⟩ := ht
    rw [mem_powerset, ← hpf]
    exact Nat.primeFactors_mono (Nat.dvd_of_mem_divisors he) (PP_ne_zero Q)
  calc ∑ e ∈ (PP Q).divisors, ww e = ∑ t ∈ (PP Q).divisors.image Nat.primeFactors, ∏ q ∈ t, ((q : ℝ) - 2)⁻¹ := by
        rw [Finset.sum_image hinj]; rfl
    _ ≤ ∑ t ∈ Q.powerset, ∏ q ∈ t, ((q : ℝ) - 2)⁻¹ := by
        apply sum_le_sum_of_subset_of_nonneg hsub
        intro t ht _
        apply prod_nonneg
        intro q hq
        have := hq3 q (mem_powerset.1 ht hq)
        have : (0 : ℝ) < q - 2 := by linarith
        positivity

lemma prod_Qy_le (z : ℕ) (hz : 1 ≤ z) :
    ∏ q ∈ Qy z, (((q : ℝ) - 2)⁻¹ + 1) ≤ Real.exp (27 / 2) * ((Nat.log 2 z + 1 : ℕ) : ℝ) ^ 12 := by
  set m := Nat.log 2 z + 1
  have hq3 : ∀ q ∈ Qy z, (3 : ℝ) ≤ q := by
    intro q hq; have := ((fact_Qy z).out q hq).two_le; have := Qy_odd z q hq
    exact_mod_cast (by omega : 3 ≤ q)
  have hzm : z < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) z
  calc ∏ q ∈ Qy z, (((q : ℝ) - 2)⁻¹ + 1) ≤ ∏ q ∈ Qy z, Real.exp (((q : ℝ) - 2)⁻¹) := by
        apply prod_le_prod₀
        · intro q hq; have := hq3 q hq; have : (0 : ℝ) < q - 2 := by linarith
          positivity
        · intro q _; exact Real.add_one_le_exp _
    _ = Real.exp (∑ q ∈ Qy z, ((q : ℝ) - 2)⁻¹) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (3 * (1 / 2 + 4 * (1 + Real.log m))) := by
        apply Real.exp_le_exp.2
        calc ∑ q ∈ Qy z, ((q : ℝ) - 2)⁻¹ ≤ ∑ q ∈ Qy z, 3 * ((1 : ℝ) / q) := by
              apply sum_le_sum
              intro q hq
              have h3 := hq3 q hq
              rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
              rw [show 3 * (1 / (q : ℝ)) * (q - 2) = 3 - 6 / q by field_simp; ring]
              have : 6 / (q : ℝ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
              linarith
          _ = 3 * ∑ q ∈ Qy z, (1 : ℝ) / q := by rw [mul_sum]
          _ ≤ 3 * ∑ p ∈ (Icc 1 (2 ^ m)).filter Nat.Prime, (1 : ℝ) / p := by
              gcongr
              intro q hq
              simp only [Qy, mem_filter, mem_range] at hq
              simp only [mem_filter, mem_Icc]
              exact ⟨⟨hq.2.1.one_lt.le, by omega⟩, hq.2.1⟩
          _ ≤ 3 * (1 / 2 + 4 * (1 + Real.log m)) := by
              gcongr; exact sum_inv_primes_le m (by omega)
    _ = Real.exp (27 / 2) * (m : ℝ) ^ 12 := by
        have hpos : (0 : ℝ) < m := by positivity
        rw [show 3 * (1 / 2 + 4 * (1 + Real.log m)) = 27 / 2 + 12 * Real.log m by ring,
          Real.exp_add, ← Real.log_rpow hpos, Real.exp_log (by positivity)]
        norm_cast

end Erdos10.Variance

namespace Erdos10.Actual

open Erdos10.Variance

/-! ## The objects of Corollary 8.13 -/

/-- `H = ⌊log₂(X/(4K))⌋`. -/
noncomputable def HX (K : ℕ) (X : ℝ) : ℕ := ⌊Real.logb 2 (X / (4 * K))⌋₊

/-- `z = ⌊(log X)³⌋`. -/
noncomputable def zX (X : ℝ) : ℕ := ⌊Real.log X ^ 3⌋₊

/-- `𝒬` = the odd primes up to `(log X)³`. -/
noncomputable abbrev QX (X : ℝ) : Finset ℕ := Qy (zX X)

/-- `D_X(n) = V^{-1} Pr_a[(n - s(a), P) = 1]`, `a` uniform in `[0, H)^K`, `s(a) = Σ 2^{a_i}`. -/
noncomputable def DX (K : ℕ) (X : ℝ) (n : ℕ) : ℝ :=
  Dens (QX X) K (HX K X) (n : ZMod (PP (QX X)))

/-- The integers `n ∈ [X, 2X]`. -/
noncomputable def ints (X : ℝ) : Finset ℕ := Icc ⌈X⌉₊ ⌊2 * X⌋₊

/-- The box-model second moment `E_r D(r)²`, `r` uniform modulo `P`. -/
noncomputable def boxM2 (K : ℕ) (X : ℝ) : ℝ :=
  ((PP (QX X) : ℝ))⁻¹ * ∑ r : ZMod (PP (QX X)), Dens (QX X) K (HX K X) r ^ 2

/-- **Named input (fundamental lemma of sieve theory).** With `z = (log X)³` and level `X^{1/2}`
(dimension `1` for the first moment, at most `2` for the second), both moments of `D_X` over
`n ∈ [X, 2X]` equal the box-model moments modulo `P` (`E D = 1`, `E D² = boxM2`) up to `1 + o(1)`.
Only the two needed inequalities are assumed. -/
def FundamentalLemmaInput (K : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop,
    (1 - ε) * ((ints X).card : ℝ) ≤ ∑ n ∈ ints X, DX K X n ∧
    ∑ n ∈ ints X, DX K X n ^ 2 ≤ (1 + ε) * (ints X).card * boxM2 K X

lemma card_ints_le {X : ℝ} (hX : 0 ≤ X) : ((ints X).card : ℝ) ≤ X + 1 := by
  unfold ints
  rw [Nat.card_Icc]
  have h1 : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
  have h2 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  rcases le_or_gt ⌈X⌉₊ (⌊2 * X⌋₊ + 1) with h | h
  · rw [Nat.cast_sub h]; push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h.le]; push_cast; linarith

lemma tendsto_HX (K : ℕ) (hK : 1 ≤ K) : Tendsto (HX K) atTop atTop := by
  have hK' : (0 : ℝ) < 4 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have h1 : Tendsto (fun X : ℝ => Real.logb 2 (X / (4 * K))) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp (tendsto_id.atTop_div_const hK')
  exact (tendsto_nat_floor_atTop).comp h1

lemma tendsto_zX : Tendsto zX atTop atTop := by
  have h1 : Tendsto (fun X : ℝ => Real.log X ^ 3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num)).comp Real.tendsto_log_atTop
  exact (tendsto_nat_floor_atTop).comp h1

lemma HX_ge (K : ℕ) (hK : 1 ≤ K) : ∀ᶠ X in atTop, Real.log X / 2 ≤ (HX K X : ℝ) := by
  have hK' : (0 : ℝ) < 4 * K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    linarith
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (2 * (Real.log (4 * K) + 1)),
    eventually_ge_atTop (4 * (K : ℝ))] with X hX hX4
  have hXpos : 0 < X := by linarith
  have hq : 1 ≤ X / (4 * K) := by rw [le_div_iff₀ hK']; linarith
  have hlog0 : 0 ≤ Real.log (X / (4 * K)) := Real.log_nonneg hq
  have hlb : Real.log (X / (4 * K)) ≤ Real.logb 2 (X / (4 * K)) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
    have := Real.log_two_lt_d9
    nlinarith
  have hfl : Real.logb 2 (X / (4 * K)) - 1 ≤ (HX K X : ℝ) := by
    unfold HX; have := Nat.lt_floor_add_one (Real.logb 2 (X / (4 * K))); linarith
  rw [Real.log_div hXpos.ne' hK'.ne'] at hlb
  linarith

/-- `Σ_{e | P} w(e) / H → 0`. -/
lemma sum_ww_div_HX_tendsto (K : ℕ) (hK : 1 ≤ K) :
    ∀ ε > 0, ∀ᶠ X in atTop, (∑ e ∈ (PP (QX X)).divisors, ww e) / HX K X ≤ ε := by
  intro ε hε
  set C := Real.exp (27 / 2) * 5 ^ 12
  have hC : 0 < C := by positivity
  have hlim : Tendsto (fun X : ℝ => Real.log (Real.log X) ^ 12 / Real.log X) atTop (nhds 0) :=
    (Real.isLittleO_pow_log_id_atTop (n := 12)).tendsto_div_nhds_zero.comp Real.tendsto_log_atTop
  filter_upwards [hlim.eventually (gt_mem_nhds (show 0 < ε / (2 * C) by positivity)), HX_ge K hK,
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
    eventually_ge_atTop (Real.exp 1)] with X hX1 hX2 hX3 hX4
  simp only [Function.comp] at hX3
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX4
  have hlogX : 1 ≤ Real.log X := by rw [Real.le_log_iff_exp_le hXpos]; exact hX4
  have hL : 0 < Real.log (Real.log X) := by linarith
  -- z ≥ 1
  have hz1 : 1 ≤ zX X := by
    unfold zX; apply Nat.le_floor; push_cast; exact one_le_pow₀ hlogX
  -- m ≤ 5 log log X
  have hm : ((Nat.log 2 (zX X) + 1 : ℕ) : ℝ) ≤ 5 * Real.log (Real.log X) := by
    have h2 : (2 : ℝ) ^ Nat.log 2 (zX X) ≤ zX X := by
      exact_mod_cast Nat.pow_log_le_self 2 (show zX X ≠ 0 by omega)
    have hzle : (zX X : ℝ) ≤ Real.log X ^ 3 := Nat.floor_le (by positivity)
    have h3 : (Nat.log 2 (zX X) : ℝ) * Real.log 2 ≤ 3 * Real.log (Real.log X) := by
      have := Real.log_le_log (by positivity) (h2.trans hzle)
      rwa [Real.log_pow, Real.log_pow] at this
    have hl2 := Real.log_two_gt_d9
    have h4 : (Nat.log 2 (zX X) : ℝ) ≤ 3 * Real.log (Real.log X) / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]; exact h3
    have h5 : 3 * Real.log (Real.log X) / Real.log 2 ≤ 4.4 * Real.log (Real.log X) := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    push_cast; linarith
  have hprod := (sum_ww_divisors_le (QX X) (Qy_odd _)).trans (prod_Qy_le (zX X) hz1)
  have hm12 : ((Nat.log 2 (zX X) + 1 : ℕ) : ℝ) ^ 12 ≤ (5 * Real.log (Real.log X)) ^ 12 :=
    pow_le_pow_left₀ (by positivity) hm 12
  have hsum : ∑ e ∈ (PP (QX X)).divisors, ww e ≤ C * Real.log (Real.log X) ^ 12 := by
    calc _ ≤ _ := hprod
      _ ≤ Real.exp (27 / 2) * (5 * Real.log (Real.log X)) ^ 12 :=
          mul_le_mul_of_nonneg_left hm12 (by positivity)
      _ = C * Real.log (Real.log X) ^ 12 := by simp only [C]; ring
  have hH : 0 < (HX K X : ℝ) := by linarith
  have hsum0 : 0 ≤ ∑ e ∈ (PP (QX X)).divisors, ww e :=
    sum_nonneg (fun e he => ww_nonneg ((odd_PP _ (Qy_odd _)).of_dvd_nat (Nat.dvd_of_mem_divisors he)))
  rw [div_le_iff₀ hH]
  have hX1' : Real.log (Real.log X) ^ 12 < ε / (2 * C) * Real.log X := by
    rwa [div_lt_iff₀ (by linarith)] at hX1
  calc ∑ e ∈ (PP (QX X)).divisors, ww e ≤ C * Real.log (Real.log X) ^ 12 := hsum
    _ ≤ C * (ε / (2 * C) * Real.log X) := by nlinarith
    _ = ε * (Real.log X / 2) := by field_simp
    _ ≤ ε * HX K X := by nlinarith

/-! ## The box-model variance is at most `Δ_K + o(1)` -/

/-- The `e`-term of the box-model variance. -/
noncomputable def termX (K : ℕ) (X : ℝ) (e : ℕ) : ℝ :=
  cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phiT e (HX K X) (m : ZMod e)‖ ^ (2 * K)

/-- Truncated `e`-term, dominated by `w(e)/T_e`. -/
noncomputable def gX (K : ℕ) (X : ℝ) (e : ℕ) : ℝ :=
  if e ∣ PP (QX X) ∧ 1 < e then min (termX K X e) (ww e / ordTwo e) else 0

lemma dvd_PP_odd_sqfree {X : ℝ} {e : ℕ} (h : e ∣ PP (QX X)) : Odd e ∧ Squarefree e :=
  ⟨(odd_PP _ (Qy_odd _)).of_dvd_nat h, (squarefree_PP _).squarefree_of_dvd h⟩

lemma eventually_dvd {e : ℕ} (hodd : Odd e) (he : Squarefree e) :
    ∀ᶠ X in atTop, e ∣ PP (QX X) := by
  have he0 : 0 < e := by rcases hodd with ⟨k, rfl⟩; omega
  filter_upwards [tendsto_zX.eventually_ge_atTop e] with X hX
  rw [← Nat.prod_primeFactors_of_squarefree he]
  apply Finset.prod_dvd_prod_of_subset
  intro q hq
  simp only [QX, Qy, mem_filter, mem_range]
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := Nat.dvd_of_mem_primeFactors hq
  refine ⟨by have := Nat.le_of_dvd he0 hqd; omega, hqp, ?_⟩
  rintro rfl; exact (Nat.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hqd)

lemma termX_nonneg (K : ℕ) (X : ℝ) (e : ℕ) : 0 ≤ termX K X e :=
  mul_nonneg (cc_nonneg e) (sum_nonneg (fun _ _ => by positivity))

lemma gX_nonneg (K : ℕ) (X : ℝ) (e : ℕ) : 0 ≤ gX K X e := by
  unfold gX; split_ifs with h
  · exact le_min (termX_nonneg K X e) (div_nonneg (ww_nonneg (dvd_PP_odd_sqfree h.1).1) (Nat.cast_nonneg _))
  · exact le_rfl

lemma gX_le (K : ℕ) (X : ℝ) (e : ℕ) :
    gX K X e ≤ if Odd e ∧ Squarefree e then ww e / ordTwo e else 0 := by
  unfold gX
  by_cases h : e ∣ PP (QX X) ∧ 1 < e
  · rw [if_pos h, if_pos (dvd_PP_odd_sqfree h.1)]; exact min_le_right _ _
  · rw [if_neg h]
    split_ifs with h'
    · exact div_nonneg (ww_nonneg h'.1) (Nat.cast_nonneg _)
    · exact le_rfl

lemma tendsto_gX (K : ℕ) (hK : 1 ≤ K) (e : ℕ) :
    Tendsto (fun X => gX K X e) atTop (nhds (deltaTerm K e)) := by
  by_cases he : Odd e ∧ Squarefree e ∧ 1 < e
  · haveI : NeZero e := ⟨by omega⟩
    have hterm : Tendsto (fun X => termX K X e) atTop
        (nhds (cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e), ‖phi e (m : ZMod e)‖ ^ (2 * K))) := by
      unfold termX
      apply Tendsto.const_mul
      apply tendsto_finsetSum
      intro m _
      exact (((continuous_norm.tendsto _).comp (tendsto_phiT he.1 _)).pow _).comp (tendsto_HX K hK)
    have hmin := hterm.min (tendsto_const_nhds (x := ww e / ordTwo e))
    have hdt : deltaTerm K e = min (cc e * ∑ m ∈ (range e).filter (fun m => Nat.Coprime m e),
        ‖phi e (m : ZMod e)‖ ^ (2 * K)) (ww e / ordTwo e) := by
      have := deltaTerm_le K e hK
      rw [if_pos ⟨he.1, he.2.1⟩] at this
      unfold deltaTerm at this ⊢
      rw [if_pos he] at this ⊢
      exact (min_eq_left this).symm
    rw [hdt]
    refine hmin.congr' ?_
    filter_upwards [eventually_dvd he.1 he.2.1] with X hX
    simp only [gX, hX, he.2.2, and_self, if_true]
  · have h0 : deltaTerm K e = 0 := by unfold deltaTerm; rw [if_neg he]
    rw [h0]
    refine tendsto_const_nhds.congr' (Eventually.of_forall (fun X => ?_))
    show (0 : ℝ) = gX K X e
    unfold gX
    rw [if_neg]
    intro h
    exact he ⟨(dvd_PP_odd_sqfree h.1).1, (dvd_PP_odd_sqfree h.1).2, h.2⟩

lemma summable_gX (K : ℕ) (X : ℝ) : Summable (gX K X) :=
  Summable.of_nonneg_of_le (gX_nonneg K X) (gX_le K X) romanoff_summable

/-- **The box-model variance.** `E_r D² - 1 ≤ Δ_K + o(1)` (exponents uniform in `[0, H)^K`,
`P` the product of the odd primes up to `(log X)³`). -/
theorem boxVar_le (K : ℕ) (hK : 1 ≤ K) :
    ∀ ε > 0, ∀ᶠ X in atTop, boxM2 K X - 1 ≤ DeltaK K + ε := by
  intro ε hε
  have h1 : Tendsto (fun X => ∑' e, gX K X e) atTop (nhds (DeltaK K)) :=
    tendsto_tsum_of_dominated_convergence romanoff_summable (tendsto_gX K hK)
      (Eventually.of_forall (fun X e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (gX_nonneg K X e)]; exact gX_le K X e))
  filter_upwards [h1.eventually (ge_mem_nhds (show DeltaK K < DeltaK K + ε / 2 by linarith)),
    sum_ww_div_HX_tendsto K hK (ε / 2) (by positivity), (tendsto_HX K hK).eventually_ge_atTop 1]
    with X hX1 hX2 hX3
  have hH : 0 < HX K X := hX3
  have hHr : (0 : ℝ) < HX K X := by exact_mod_cast hH
  have hvar := (box_variance (QX X) (Qy_odd _) K (HX K X) hH).2
  have hb : boxM2 K X - 1 = ∑ e ∈ (PP (QX X)).divisors.filter (1 < ·), termX K X e := by
    rw [boxM2, hvar]; rfl
  rw [hb]
  set S := (PP (QX X)).divisors.filter (1 < ·)
  have hterm : ∀ e ∈ S, termX K X e ≤ gX K X e + ww e / HX K X := by
    intro e he
    simp only [S, mem_filter, Nat.mem_divisors] at he
    have hos := dvd_PP_odd_sqfree he.1.1
    have hb := eterm_box_le hos.1 hos.2 K (HX K X) hK hH
    have hg : gX K X e = min (termX K X e) (ww e / ordTwo e) := by simp [gX, he.1.1, he.2]
    rw [hg]
    have hw : 0 ≤ ww e / HX K X := div_nonneg (ww_nonneg hos.1) hHr.le
    rcases le_total (termX K X e) (ww e / ordTwo e) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]
      have : termX K X e ≤ ww e * (1 / ordTwo e + 1 / HX K X) := hb
      have e1 : ww e * (1 / ordTwo e + 1 / HX K X) = ww e / ordTwo e + ww e / HX K X := by ring
      linarith
  have hsum1 : ∑ e ∈ S, gX K X e ≤ ∑' e, gX K X e :=
    (summable_gX K X).sum_le_tsum _ (fun e _ => gX_nonneg K X e)
  have hsum2 : ∑ e ∈ S, ww e / HX K X ≤ (∑ e ∈ (PP (QX X)).divisors, ww e) / HX K X := by
    rw [sum_div]
    apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    intro e he _
    exact div_nonneg (ww_nonneg ((odd_PP _ (Qy_odd _)).of_dvd_nat (Nat.dvd_of_mem_divisors he))) hHr.le
  calc ∑ e ∈ S, termX K X e ≤ ∑ e ∈ S, (gX K X e + ww e / HX K X) := sum_le_sum hterm
    _ = ∑ e ∈ S, gX K X e + ∑ e ∈ S, ww e / HX K X := sum_add_distrib
    _ ≤ (DeltaK K + ε / 2) + ε / 2 := add_le_add (hsum1.trans hX1) (hsum2.trans hX2)
    _ = DeltaK K + ε := by ring

/-! ## Chebyshev -/

/-- **Corollary 8.13, first part, deduction modulo the fundamental lemma.**
`#{n ∈ [X, 2X] : D_X(n) < 1/2} ≤ (4Δ_K + o(1)) X`. -/
theorem cor_fixed_actual (K : ℕ) (hK : 1 ≤ K) (hFL : FundamentalLemmaInput K) :
    ∀ ε > 0, ∀ᶠ X in atTop,
      (((ints X).filter fun n => DX K X n < 1 / 2).card : ℝ) ≤ (4 * DeltaK K + ε) * X := by
  intro ε hε
  have hΔ := DeltaK_nonneg K
  set η := min 1 (ε / (16 * (5 + DeltaK K)))
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη2 : η ≤ ε / (16 * (5 + DeltaK K)) := min_le_right _ _
  filter_upwards [hFL η hη0, boxVar_le K hK η hη0, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (8 * DeltaK K / ε)] with X hX hV hX1 hX8
  obtain ⟨hm1, hm2⟩ := hX
  set N := ((ints X).card : ℝ)
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hN := card_ints_le (show (0 : ℝ) ≤ X by linarith)
  set M2 := boxM2 K X
  -- second moment of D - 1
  have hdev : ∑ n ∈ ints X, (DX K X n - 1) ^ 2 =
      ∑ n ∈ ints X, DX K X n ^ 2 - 2 * ∑ n ∈ ints X, DX K X n + N := by
    have : ∀ n, (DX K X n - 1) ^ 2 = DX K X n ^ 2 - 2 * DX K X n + 1 := fun n => by ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one, N]
  have hM2 : M2 ≤ 1 + DeltaK K + η := by linarith
  have hM2' : 0 ≤ M2 := by
    unfold M2 boxM2
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => sq_nonneg _))
  have hdev_le : ∑ n ∈ ints X, (DX K X n - 1) ^ 2 ≤ N * (DeltaK K + η * (5 + DeltaK K)) := by
    rw [hdev]
    have h1 : (1 + η) * N * M2 ≤ (1 + η) * N * (1 + DeltaK K + η) :=
      mul_le_mul_of_nonneg_left hM2 (by positivity)
    have key : (1 + η) * N * (1 + DeltaK K + η) - 2 * ((1 - η) * N) + N =
        N * (DeltaK K + η * (5 + DeltaK K)) + N * (η ^ 2 - η) := by ring
    have hneg : N * (η ^ 2 - η) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN0 (by nlinarith)
    linarith
  -- Markov
  have hmarkov : (((ints X).filter fun n => DX K X n < 1 / 2).card : ℝ) / 4 ≤
      ∑ n ∈ ints X, (DX K X n - 1) ^ 2 := by
    calc (((ints X).filter fun n => DX K X n < 1 / 2).card : ℝ) / 4
        = ∑ n ∈ (ints X).filter (fun n => DX K X n < 1 / 2), (1 / 4 : ℝ) := by
          rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ ∑ n ∈ (ints X).filter (fun n => DX K X n < 1 / 2), (DX K X n - 1) ^ 2 := by
          apply sum_le_sum
          intro n hn
          have := (mem_filter.1 hn).2
          nlinarith
      _ ≤ ∑ n ∈ ints X, (DX K X n - 1) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hεX : 8 * DeltaK K ≤ ε * X := by rw [div_le_iff₀ hε] at hX8; linarith
  have hηX : 4 * (X + 1) * η * (5 + DeltaK K) ≤ ε * X / 2 := by
    have : η * (5 + DeltaK K) ≤ ε / 16 := by
      calc η * (5 + DeltaK K) ≤ ε / (16 * (5 + DeltaK K)) * (5 + DeltaK K) :=
            mul_le_mul_of_nonneg_right hη2 (by linarith)
        _ = ε / 16 := by field_simp
    nlinarith
  have hfinal : 4 * (N * (DeltaK K + η * (5 + DeltaK K))) ≤ (4 * DeltaK K + ε) * X := by
    have h1 : N * (DeltaK K + η * (5 + DeltaK K)) ≤ (X + 1) * (DeltaK K + η * (5 + DeltaK K)) :=
      mul_le_mul_of_nonneg_right hN (by positivity)
    nlinarith
  linarith

/-! ## The extension to primes above `(log X)³` (modulo the atom-lemma cost estimate) -/

/-- The shifts `a ∈ [0, H)^K` for which `n - s(a)` has an odd prime factor `q > (log X)³` with
`ord_q(2) ≤ ⌈log₂ n⌉`. -/
noncomputable def badLarge (K : ℕ) (X : ℝ) (n : ℕ) : Finset (Fin K → Fin (HX K X)) :=
  univ.filter fun a => ∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ zX X < q ∧ orderOf (2 : ZMod q) ≤ Nat.clog 2 n ∧
    (q : ℤ) ∣ (n : ℤ) - (∑ i, (2 : ℤ) ^ (a i : ℕ))

/-- The shifts whose `n - s(a)` is free of every odd prime of order at most `⌈log₂ n⌉`. -/
noncomputable def goodShifts (K : ℕ) (X : ℝ) (n : ℕ) : Finset (Fin K → Fin (HX K X)) :=
  univ.filter fun a => ∀ q : ℕ, q.Prime → q ≠ 2 → orderOf (2 : ZMod q) ≤ Nat.clog 2 n →
    ¬ (q : ℤ) ∣ (n : ℤ) - (∑ i, (2 : ℤ) ^ (a i : ℕ))

/-- **Named input (atom-lemma cost estimate).** Paper, proof of Cor. 8.13: "the atom lemma with
`A > 4` makes the primes `q > (log X)³` of order at most `⌈log₂ n⌉` cost `o(V)` for every `n`,
uniformly" (from Lemma 9.1, `lem:atom`). The reduction from Lemma 9.1 is not formalized here. -/
def AtomCostInput (K : ℕ) : Prop :=
  ∀ ε > 0, ∀ᶠ X in atTop, ∀ n ∈ ints X,
    ((badLarge K X n).card : ℝ) ≤ ε * VV (QX X) * (HX K X : ℝ) ^ K

/-- **Corollary 8.13, second part, deduction.** Eventually every `n ∈ [X, 2X]` with
`D_X(n) ≥ 1/2` keeps at least `V/4` of its shifts free of every odd prime of order at most
`⌈log₂ n⌉`. -/
theorem cor_fixed_actual_ext (K : ℕ) (hAtom : AtomCostInput K) :
    ∀ᶠ X in atTop, ∀ n ∈ ints X, 1 / 2 ≤ DX K X n →
      VV (QX X) / 4 * (HX K X : ℝ) ^ K ≤ ((goodShifts K X n).card : ℝ) := by
  filter_upwards [hAtom (1 / 4) (by norm_num)] with X hX n hn hD
  have hV := VV_pos (QX X) (Qy_odd _)
  set H := HX K X
  -- coprime shifts
  set cop := univ.filter fun a : Fin K → Fin H => IsUnit ((n : ZMod (PP (QX X))) - shift (PP (QX X)) a)
  have hcop : VV (QX X) / 2 * (H : ℝ) ^ K ≤ cop.card := by
    by_cases hHK : (0 : ℝ) < (H : ℝ) ^ K
    · unfold DX Dens at hD
      have h1 : 1 / 2 ≤ (VV (QX X))⁻¹ * (((H : ℝ) ^ K)⁻¹ * cop.card) := hD
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ VV (QX X) * (H : ℝ) ^ K by positivity)
      have h3 : VV (QX X) * (H : ℝ) ^ K * ((VV (QX X))⁻¹ * (((H : ℝ) ^ K)⁻¹ * cop.card)) = cop.card := by
        field_simp
      rw [h3] at h2
      linarith
    · have : (H : ℝ) ^ K = 0 := le_antisymm (not_lt.1 hHK) (by positivity)
      rw [this, mul_zero]; exact Nat.cast_nonneg _
  -- cop ⊆ good ∪ badLarge
  have hsub : cop ⊆ goodShifts K X n ∪ badLarge K X n := by
    intro a ha
    simp only [cop, mem_filter, mem_univ, true_and] at ha
    by_cases hb : a ∈ badLarge K X n
    · exact mem_union_right _ hb
    · apply mem_union_left
      simp only [goodShifts, mem_filter, mem_univ, true_and]
      intro q hq hq2 hord hdvd
      by_cases hqz : zX X < q
      · exact hb (by simp only [badLarge, mem_filter, mem_univ, true_and]; exact ⟨q, hq, hq2, hqz, hord, hdvd⟩)
      · -- q ∈ QX X divides P, contradicting the unit condition
        have hqQ : q ∈ QX X := by
          simp only [QX, Qy, mem_filter, mem_range]; exact ⟨by omega, hq, hq2⟩
        have hqP : q ∣ PP (QX X) := Finset.dvd_prod_of_mem (fun q => q) hqQ
        have hmap := (ZMod.castHom hqP (ZMod q)).isUnit_map ha
        rw [map_sub, map_natCast, shift_cast_hom hqP] at hmap
        have hz : (((n : ℤ) - ∑ i, (2 : ℤ) ^ (a i : ℕ) : ℤ) : ZMod q) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
        simp only [Int.cast_sub, Int.cast_natCast, Int.cast_sum, Int.cast_pow, Int.cast_ofNat] at hz hmap
        rw [hz] at hmap
        haveI : Fact q.Prime := ⟨hq⟩
        exact not_isUnit_zero hmap
  have h1 := (card_le_card hsub).trans (card_union_le _ _)
  have h2 := hX n hn
  have h1' : (cop.card : ℝ) ≤ (goodShifts K X n).card + (badLarge K X n).card := by exact_mod_cast h1
  nlinarith
where
  shift_cast_hom {n e : ℕ} {K T : ℕ} (he : e ∣ n) (a : Fin K → Fin T) :
      ZMod.castHom he (ZMod e) (shift n a) = ((∑ i, (2 : ℤ) ^ (a i : ℕ) : ℤ) : ZMod e) := by
    rw [ZMod.castHom_apply, shift_cast he]
    simp [shift]

end Erdos10.Actual
