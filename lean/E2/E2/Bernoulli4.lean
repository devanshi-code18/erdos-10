import E2.Bernoulli3

/-!
# Theorem 10.22, Bernoulli sharpness, part 4: many `k` with `|S| ≥ T^{1−η}/8`

`good_count` (finite form): for `T ≥ 4`, `0 < ε ≤ 1/4`, `λ² ≥ T/ε`, `π/(4e) ≤ ε/2`, the set
`G = {w : |w| ≥ pT − λ, |S(w)| ≥ εT/8}` (`p = 1/2 − ε`) has
`#G ≥ (ε/8) exp(T log 2 − 4Tε² − 8λε)`: the mean `|E_p S| ≥ εT/2`, the atypical words carry
`≤ T²/(4λ²) ≤ εT/4` of it (Chebyshev), so `μ_p(G) ≥ ε/8`, and each typical word has
`μ_p(w) ≤ exp(−T H(p) + λ log((1−p)/p))` with `H(p) ≥ log 2 − 4ε²`, `log((1−p)/p) ≤ 8ε`.
`bernoulli_sharp`: with `ε = T^{−η}`, `λ = T^{(1+η)/2}`, `0 < η ≤ 1/3`, eventually
`#{k mod 2^T − 1 : |S| ≥ T^{1−η}/8} ≥ 2^T exp(−14 T^{1−2η})`.
-/

open Finset Complex Filter

namespace Erdos10.E2.Bernoulli

open Erdos10.E2.Blocks

theorem norm_S_le (k : ℤ) (e T : ℕ) : ‖S k e T‖ ≤ T := by
  unfold S
  calc ‖∑ a ∈ range T, ee ((2 : ℝ) ^ a * (k / e))‖ ≤ ∑ a ∈ range T, ‖ee ((2 : ℝ) ^ a * (k / e))‖ :=
        norm_sum_le _ _
    _ = T := by simp [norm_ee]

/-- `kw` is injective (it is `finFunctionFinEquiv` through `Bool ≃ Fin 2`). -/
theorem kw_injective (T : ℕ) : Function.Injective (kw (T := T)) := by
  intro w w' h
  have e : ∀ v : Fin T → Bool, kw v = ((finFunctionFinEquiv (fun i => if v i then (1 : Fin 2) else 0)) : ℕ) := by
    intro v
    rw [finFunctionFinEquiv_apply, kw]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs <;> simp
  rw [e, e] at h
  have h2 := finFunctionFinEquiv.injective (Fin.ext h)
  funext i
  have := congrFun h2 i
  cases hw : w i <;> cases hw' : w' i <;> simp_all

theorem entropy_ge (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.log 2 - 4 * ε ^ 2 ≤
      -((1 / 2 - ε) * Real.log (1 / 2 - ε)) - (1 / 2 + ε) * Real.log (1 / 2 + ε) := by
  have h1 : Real.log (1 / 2 - ε) = Real.log (1 - 2 * ε) - Real.log 2 := by
    rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; ring
  have h2 : Real.log (1 / 2 + ε) = Real.log (1 + 2 * ε) - Real.log 2 := by
    rw [← Real.log_div (by linarith) (by norm_num)]; congr 1; ring
  have h3 : Real.log (1 - 2 * ε) ≤ -2 * ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 - 2 * ε by linarith); linarith
  have h4 : Real.log (1 + 2 * ε) ≤ 2 * ε := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 2 * ε by linarith); linarith
  rw [h1, h2]
  nlinarith

theorem logratio_le (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    Real.log ((1 / 2 + ε) / (1 / 2 - ε)) ≤ 8 * ε := by
  have := Real.log_le_sub_one_of_pos (show 0 < (1 / 2 + ε) / (1 / 2 - ε) by
    apply div_pos <;> linarith)
  have h : (1 / 2 + ε) / (1 / 2 - ε) - 1 ≤ 8 * ε := by
    rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- **The finite count.** -/
theorem good_count (T : ℕ) (hT : 4 ≤ T) (ε lam : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 4) (hlam : 0 < lam)
    (hlam2 : (T : ℝ) / ε ≤ lam ^ 2) (he : Real.pi / (4 * ((2 ^ T - 1 : ℕ) : ℝ)) ≤ ε / 2) :
    ε / 8 * Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε) ≤
      ((univ.filter fun w : Fin T → Bool => (1 / 2 - ε) * T - lam ≤ (wt w : ℝ) ∧
        T * ε / 8 ≤ ‖S ((kw w : ℕ) : ℤ) (2 ^ T - 1) T‖).card : ℝ) := by
  classical
  set p : ℝ := 1 / 2 - ε with hpdef
  have hp0 : 0 < p := by linarith
  have hp1 : p ≤ 1 := by linarith
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set Sw : (Fin T → Bool) → ℂ := fun w => S ((kw w : ℕ) : ℤ) (2 ^ T - 1) T
  have hSw : ∀ w, ‖Sw w‖ ≤ T := fun w => norm_S_le _ _ _
  have hmu : ∀ w : Fin T → Bool, 0 ≤ mu p w := fun w => mu_nonneg p hp0.le hp1 w
  -- the mean
  have hZ : T * ε / 2 ≤ ‖∑ w : Fin T → Bool, ((mu p w : ℝ) : ℂ) * Sw w‖ := by
    rw [expect_S T (by omega) p, norm_mul, Complex.norm_natCast]
    have := norm_prod_ge T hT ε hε (by linarith)
    rw [← hpdef] at this
    have h2 : ε / 2 ≤ ε - Real.pi / (4 * ((2 ^ T - 1 : ℕ) : ℝ)) := by linarith
    nlinarith
  -- split into typical and atypical words
  set Typ := univ.filter fun w : Fin T → Bool => p * T - lam ≤ (wt w : ℝ)
  set Atyp := univ.filter fun w : Fin T → Bool => (wt w : ℝ) < p * T - lam
  have hsplit : ∑ w : Fin T → Bool, ((mu p w : ℝ) : ℂ) * Sw w =
      ∑ w ∈ Typ, ((mu p w : ℝ) : ℂ) * Sw w + ∑ w ∈ Atyp, ((mu p w : ℝ) : ℂ) * Sw w := by
    rw [← Finset.sum_filter_add_sum_filter_not univ (fun w : Fin T → Bool => p * T - lam ≤ (wt w : ℝ))]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext w; simp only [Atyp, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hAt : ‖∑ w ∈ Atyp, ((mu p w : ℝ) : ℂ) * Sw w‖ ≤ T * ε / 4 := by
    have h1 : ‖∑ w ∈ Atyp, ((mu p w : ℝ) : ℂ) * Sw w‖ ≤ ∑ w ∈ Atyp, mu p w * T := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmu w)]
      exact mul_le_mul_of_nonneg_left (hSw w) (hmu w)
    have h2 := lower_tail p hp0.le hp1 T lam hlam
    rw [← Finset.sum_mul] at h1
    have h3 : T * p * (1 - p) / lam ^ 2 ≤ T / (4 * lam ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hq : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
      have hTl : 0 ≤ (T : ℝ) * lam ^ 2 := by positivity
      calc (T : ℝ) * p * (1 - p) * (4 * lam ^ 2) = 4 * (p * (1 - p)) * (T * lam ^ 2) := by ring
        _ ≤ 4 * (1 / 4) * (T * lam ^ 2) := by gcongr
        _ = T * lam ^ 2 := by ring
    have h4 : (T : ℝ) / (4 * lam ^ 2) * T ≤ T * ε / 4 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (T : ℝ) ≤ ε * lam ^ 2 := by rwa [div_le_iff₀ hε, mul_comm] at hlam2
      nlinarith
    calc ‖∑ w ∈ Atyp, ((mu p w : ℝ) : ℂ) * Sw w‖ ≤ (∑ w ∈ Atyp, mu p w) * T := h1
      _ ≤ T / (4 * lam ^ 2) * T := mul_le_mul_of_nonneg_right (h2.trans h3) hT0.le
      _ ≤ T * ε / 4 := h4
  have hTyp : T * ε / 4 ≤ ‖∑ w ∈ Typ, ((mu p w : ℝ) : ℂ) * Sw w‖ := by
    have := norm_add_le (∑ w ∈ Typ, ((mu p w : ℝ) : ℂ) * Sw w) (∑ w ∈ Atyp, ((mu p w : ℝ) : ℂ) * Sw w)
    rw [← hsplit] at this
    linarith
  -- the good set has mass `≥ ε/8`
  set G := univ.filter fun w : Fin T → Bool => p * T - lam ≤ (wt w : ℝ) ∧ T * ε / 8 ≤ ‖Sw w‖
  have hGmass : ε / 8 ≤ ∑ w ∈ G, mu p w := by
    have h1 : ‖∑ w ∈ Typ, ((mu p w : ℝ) : ℂ) * Sw w‖ ≤
        ∑ w ∈ Typ, mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun w _ => ?_))
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hmu w)]
      apply mul_le_mul_of_nonneg_left _ (hmu w)
      split_ifs with h
      · exact hSw w
      · push Not at h; exact h.le
    have h2 : ∑ w ∈ Typ, mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8) ≤
        T * ∑ w ∈ G, mu p w + T * ε / 8 := by
      have hG : G = Typ.filter (fun w => T * ε / 8 ≤ ‖Sw w‖) := by
        ext w; simp [G, Typ]
      rw [hG, Finset.mul_sum]
      have hsum := Finset.sum_filter_add_sum_filter_not Typ (fun w => T * ε / 8 ≤ ‖Sw w‖)
        (fun w => mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8))
      rw [← hsum]
      have hA : ∑ w ∈ Typ.filter (fun w => T * ε / 8 ≤ ‖Sw w‖),
          mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8) =
          ∑ w ∈ Typ.filter (fun w => T * ε / 8 ≤ ‖Sw w‖), T * mu p w := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [Finset.mem_filter] at hw
        rw [if_pos hw.2]; ring
      have hB : ∑ w ∈ Typ.filter (fun w => ¬ T * ε / 8 ≤ ‖Sw w‖),
          mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8) ≤ T * ε / 8 := by
        have : ∑ w ∈ Typ.filter (fun w => ¬ T * ε / 8 ≤ ‖Sw w‖),
            mu p w * (if T * ε / 8 ≤ ‖Sw w‖ then (T : ℝ) else T * ε / 8) =
            (∑ w ∈ Typ.filter (fun w => ¬ T * ε / 8 ≤ ‖Sw w‖), mu p w) * (T * ε / 8) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro w hw
          rw [Finset.mem_filter] at hw
          rw [if_neg hw.2]
        rw [this]
        have hle : ∑ w ∈ Typ.filter (fun w => ¬ T * ε / 8 ≤ ‖Sw w‖), mu p w ≤ 1 := by
          rw [← total_mass p T]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun w _ _ => hmu w)
        have : 0 ≤ (T : ℝ) * ε / 8 := by positivity
        nlinarith [Finset.sum_nonneg (fun w (_ : w ∈ Typ.filter (fun w => ¬ T * ε / 8 ≤ ‖Sw w‖)) => hmu w)]
      rw [hA]
      linarith
    have : T * ε / 4 ≤ T * ∑ w ∈ G, mu p w + T * ε / 8 := le_trans hTyp (h1.trans h2)
    have : (T : ℝ) * (ε / 8) ≤ T * ∑ w ∈ G, mu p w := by linarith
    exact le_of_mul_le_mul_left this hT0
  -- each good word is light
  set Hn : ℝ := -(p * Real.log p) - (1 - p) * Real.log (1 - p)
  set L : ℝ := Real.log ((1 - p) / p)
  have hLpos : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hp0]; linarith)
  have hlight : ∀ w ∈ G, mu p w ≤ Real.exp (-(T * Hn) + lam * L) := by
    intro w hw
    simp only [G, mem_filter, mem_univ, true_and] at hw
    have hpos : 0 < mu p w := by
      rw [mu_eq]; exact mul_pos (pow_pos hp0 _) (pow_pos (by linarith) _)
    rw [← Real.exp_log hpos, Real.exp_le_exp, mu_eq, Real.log_mul (by positivity) (by
      have : 0 < 1 - p := by linarith
      positivity), Real.log_pow, Real.log_pow]
    have hwt : wt w ≤ T := by
      unfold wt; exact (Finset.card_filter_le _ _).trans (by simp)
    rw [Nat.cast_sub hwt]
    have hL : L = Real.log (1 - p) - Real.log p := by
      simp only [L]; rw [Real.log_div (by linarith) hp0.ne']
    have : (wt w : ℝ) * Real.log p + (T - wt w) * Real.log (1 - p) =
        T * Real.log (1 - p) - wt w * L := by rw [hL]; ring
    rw [this]
    have h1 : (p * T - lam) * L ≤ wt w * L := mul_le_mul_of_nonneg_right hw.1 hLpos
    simp only [Hn]
    rw [hL] at h1 ⊢
    nlinarith
  have hGcard : ε / 8 ≤ G.card * Real.exp (-(T * Hn) + lam * L) := by
    calc ε / 8 ≤ ∑ w ∈ G, mu p w := hGmass
      _ ≤ ∑ _w ∈ G, Real.exp (-(T * Hn) + lam * L) := Finset.sum_le_sum hlight
      _ = G.card * Real.exp (-(T * Hn) + lam * L) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hH := entropy_ge ε hε hε1
  have hLle : L ≤ 8 * ε := by
    have := logratio_le ε hε hε1
    simp only [L, hpdef]
    rw [show 1 - (1 / 2 - ε) = 1 / 2 + ε by ring]
    exact this
  have hHn : Real.log 2 - 4 * ε ^ 2 ≤ Hn := by
    simp only [Hn, hpdef]
    rw [show 1 - (1 / 2 - ε) = 1 / 2 + ε by ring]
    exact hH
  have hexp : Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε) * Real.exp (-(T * Hn) + lam * L) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]
    have h1 : (T : ℝ) * (Real.log 2 - 4 * ε ^ 2) ≤ T * Hn := mul_le_mul_of_nonneg_left hHn hT0.le
    have h2 : lam * L ≤ lam * (8 * ε) := mul_le_mul_of_nonneg_left hLle hlam.le
    nlinarith
  have hpos : 0 < Real.exp (-(T * Hn) + lam * L) := Real.exp_pos _
  calc ε / 8 * Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε)
      ≤ G.card * Real.exp (-(T * Hn) + lam * L) * Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε) :=
        mul_le_mul_of_nonneg_right hGcard (Real.exp_pos _).le
    _ = G.card * (Real.exp (T * Real.log 2 - 4 * T * ε ^ 2 - 8 * lam * ε) * Real.exp (-(T * Hn) + lam * L)) := by
        ring
    _ ≤ G.card * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = G.card := mul_one _

end Erdos10.E2.Bernoulli
