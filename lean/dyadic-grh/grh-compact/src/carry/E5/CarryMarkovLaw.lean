import E5.CarryMarkovStat
import E5.CarryMarkovPair

/-!
# `SourceLaw` from a stationary binary Markov source

`sourceLaw_of_binarySource`: for `0 ≤ e < entropy` (nats), `outputRate ≤ v` and `η > 0`, the word law
of the source started at register `0`, conditioned on the atoms of mass `≤ e^{−e r}`, has collision
`≤ 2 e^{−e r}`, and the pair-sum weight exceeds `(v + η) r` with probability `≤ 4 A e^{−κ r}`.
* The conditioning event has probability `≥ 1/2` eventually: lower tail of the surprisal
  (`lower_tail_of_stationary` for `inChain`, stationary mean `entropy / G`).
* The pair weight: `pair_iter` and the upper tail of the output bits (`jChain`, stationary mean
  `outputRate`).
-/

namespace E5.Carry.Markov

open Finset Real Filter

noncomputable section

theorem sourceLaw_of_binarySource {d : ℕ} (S : BinarySource d) {e v η : ℝ} (he : 0 ≤ e)
    (hH : e < S.entropy) (hv : S.outputRate ≤ v) (hη : 0 < η) : SourceLaw E4.wt e v η := by
  have hd := S.depth_pos
  have h0d : (0 : ℕ) < 2 ^ d := by positivity
  haveI : Nonempty (Fin (2 ^ d)) := ⟨⟨0, h0d⟩⟩
  set G := surpScale S with hGdef
  have hG := surpScale_pos S
  -- lower tail of the surprisal
  have hθ1 : e / G < (inChain S).statMean (surpReward S) (piIn S) := by
    rw [statMean_surp]; exact div_lt_div_of_pos_right hH hG
  obtain ⟨A1, κ1, hA1, hκ1, hlow⟩ := (inChain S).lower_tail_of_stationary (surpReward_unit S) 0
    (Real.exp (-G)) (Real.exp_pos _) (fun s => emit_ge_exp S s 0) d ⟨0, h0d⟩ (in_atom S)
    (piIn S) (inChain_stationary S) (e / G) hθ1
  -- upper tail of the output weight
  have hθ2 : (jChain S).statMean outReward (piJ S) < v + η := by rw [statMean_out]; linarith
  obtain ⟨A2, κ2, hA2, hκ2, hup⟩ := (jChain S).upper_tail_of_stationary outReward_unit (0, 0)
    (Real.exp (-G) * Real.exp (-G)) (by positivity)
    (fun q => mul_le_mul (emit_ge_exp S q.1 0) (emit_ge_exp S q.2.1 0) (Real.exp_pos _).le
      (emit_nonneg S q.1.2 _))
    d _ (j_atom S) (piJ S) (jChain_stationary S) (v + η) hθ2
  refine ⟨2, 4 * A2, κ2, by norm_num, by positivity, hκ2, ?_⟩
  -- eventually `A1 e^{−κ1 r} ≤ 1/2`
  have hev : ∀ᶠ r : ℕ in atTop, A1 * Real.exp (-κ1 * r) ≤ 1 / 2 := by
    refine Filter.eventually_atTop.2 ⟨⌈Real.log (2 * A1 + 1) / κ1⌉₊, fun r hr => ?_⟩
    have h1 : Real.log (2 * A1 + 1) / κ1 ≤ r :=
      (Nat.le_ceil _).trans (by exact_mod_cast hr)
    have h2 : Real.log (2 * A1 + 1) ≤ κ1 * r := by rw [div_le_iff₀ hκ1] at h1; linarith
    have h3 : 2 * A1 + 1 ≤ Real.exp (κ1 * r) := by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 * A1 + 1)]; exact Real.exp_le_exp.2 h2
    have h4 : Real.exp (-κ1 * r) * Real.exp (κ1 * r) = 1 := by
      rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-κ1 * r) := Real.exp_pos _
    nlinarith
  filter_upwards [hev] with r hr
  set s0 : Fin (2 ^ d) := ⟨0, h0d⟩
  set lam : ℕ → ℝ := fun w => pm S 0 r w with hlam
  have hlam0 : ∀ w, 0 ≤ lam w := fun w => pm_nonneg S r 0 w h0d
  have hlam1 : ∑ w ∈ range (2 ^ r), lam w = 1 := sum_pm S r 0 h0d
  set th := Real.exp (-e * r) with hth
  set Good := (range (2 ^ r)).filter (fun w => lam w ≤ th)
  set lG := ∑ w ∈ Good, lam w with hlG
  -- the conditioning event has mass at least `1/2`
  have hbad : ∑ w ∈ range (2 ^ r), (if lam w ≤ th then 0 else lam w) ≤ 1 / 2 := by
    have hs := surp_iter S (fun x => if x ≤ e / G * r then 1 else 0) r 0 s0
    have hl := hlow r s0
    refine le_trans ?_ (hr.trans' (le_trans (le_of_eq hs) hl))
    refine Finset.sum_le_sum fun w _ => ?_
    have hp := pm_pos S r 0 w h0d
    show (if lam w ≤ th then 0 else lam w) ≤
      pm S 0 r w * (if 0 - Real.log (pm S 0 r w) / G ≤ e / G * r then 1 else 0)
    by_cases h1 : lam w ≤ th
    · rw [if_pos h1]; split_ifs <;> simp [hp.le]
    · rw [if_neg h1]
      have hc : 0 - Real.log (pm S 0 r w) / G ≤ e / G * r := by
        push_neg at h1
        have hlog : -e * r < Real.log (pm S 0 r w) := by
          rw [← Real.log_exp (-e * r)]; exact Real.log_lt_log (Real.exp_pos _) h1
        have e0 : 0 - Real.log (pm S 0 r w) / G = (-Real.log (pm S 0 r w)) / G := by ring
        rw [e0, div_le_iff₀ hG]
        have e1 : e / G * r * G = e * r := by
          rw [mul_comm (e / G) r, mul_assoc, div_mul_cancel₀ e hG.ne']; ring
        rw [e1]; linarith
      rw [if_pos hc, mul_one]
  have hsplit : ∑ w ∈ range (2 ^ r), lam w = lG + ∑ w ∈ range (2 ^ r), (if lam w ≤ th then 0 else lam w) := by
    rw [hlG, Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun w _ => by split_ifs <;> ring
  have hlG2 : 1 / 2 ≤ lG := by linarith
  have hlGpos : 0 < lG := by linarith
  -- the conditioned law
  let μ : WordLaw r :=
    { mass := fun w => if lam w ≤ th then lam w / lG else 0
      nonneg := fun w _ => by
        split_ifs
        · exact div_nonneg (hlam0 w) hlGpos.le
        · exact le_rfl
      total := by
        rw [← Finset.sum_filter, ← Finset.sum_div]
        exact div_self hlGpos.ne' }
  have hmass_le : ∀ w, μ.mass w ≤ lam w / lG := fun w => by
    show (if lam w ≤ th then lam w / lG else 0) ≤ lam w / lG
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hlam0 w) hlGpos.le
  have hmass_th : ∀ w, μ.mass w ≤ th / lG := fun w => by
    show (if lam w ≤ th then lam w / lG else 0) ≤ th / lG
    split_ifs with h
    · exact div_le_div_of_nonneg_right h hlGpos.le
    · exact div_nonneg (Real.exp_pos _).le hlGpos.le
  have hmass0 : ∀ w ∈ range (2 ^ r), 0 ≤ μ.mass w := μ.nonneg
  have hinv : 1 / lG ≤ 2 := by
    rw [div_le_iff₀ hlGpos]; linarith
  refine ⟨μ, ?_, ?_⟩
  · -- collision
    unfold collision
    calc ∑ w ∈ range (2 ^ r), μ.mass w ^ 2 ≤ ∑ w ∈ range (2 ^ r), μ.mass w * (th / lG) := by
          refine Finset.sum_le_sum fun w hw => ?_
          rw [sq]; exact mul_le_mul_of_nonneg_left (hmass_th w) (hmass0 w hw)
      _ = th / lG := by rw [← Finset.sum_mul, μ.total, one_mul]
      _ = th * (1 / lG) := by ring
      _ ≤ th * 2 := mul_le_mul_of_nonneg_left hinv (Real.exp_pos _).le
      _ = 2 * Real.exp (-e * r) := by ring
  · -- pair tail
    unfold pairAvg
    set φ : ℝ → ℝ := fun x => if (v + η) * r < x then 1 else 0 with hφ
    have hφ0 : ∀ x, 0 ≤ φ x := fun x => by simp only [hφ]; split_ifs <;> norm_num
    have hpair := pair_iter S φ r 0 (s0, s0, 0)
    have hiter : (jChain S).iter outReward r (fun x _ => φ x) 0 (s0, s0, 0) ≤ A2 * Real.exp (-κ2 * r) := by
      refine le_trans ?_ (hup r (s0, s0, 0))
      apply LChain.iter_mono
      intro x _
      simp only [hφ]
      split_ifs with h1 h2 <;> first | exact le_rfl | (exfalso; linarith) | norm_num
    calc ∑ s ∈ range (2 ^ r), ∑ t ∈ range (2 ^ r), μ.mass s * μ.mass t *
          (if (v + η) * r < (E4.wt ((s + t) % 2 ^ r) : ℝ) then 1 else 0)
        ≤ ∑ s ∈ range (2 ^ r), ∑ t ∈ range (2 ^ r), (lam s / lG) * (lam t / lG) *
          φ (0 + (E4.wt ((s + t + ((0 : Fin 2) : ℕ)) % 2 ^ r) : ℝ)) := by
          refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun t ht => ?_
          have e1 : φ (0 + (E4.wt ((s + t + ((0 : Fin 2) : ℕ)) % 2 ^ r) : ℝ)) =
              (if (v + η) * r < (E4.wt ((s + t) % 2 ^ r) : ℝ) then 1 else 0) := by
            simp only [hφ, zero_add, Fin.val_zero, add_zero]
          rw [e1]
          apply mul_le_mul_of_nonneg_right _ (by split_ifs <;> norm_num)
          exact mul_le_mul (hmass_le s) (hmass_le t) (hmass0 t ht)
            (div_nonneg (hlam0 s) hlGpos.le)
      _ = (1 / lG) ^ 2 * ∑ s ∈ range (2 ^ r), ∑ t ∈ range (2 ^ r), lam s * lam t *
          φ (0 + (E4.wt ((s + t + ((0 : Fin 2) : ℕ)) % 2 ^ r) : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun t _ => by ring
      _ = (1 / lG) ^ 2 * (jChain S).iter outReward r (fun x _ => φ x) 0 (s0, s0, 0) := by
          rw [← hpair]
      _ ≤ 2 ^ 2 * (A2 * Real.exp (-κ2 * r)) := by
          apply mul_le_mul (pow_le_pow_left₀ (by positivity) hinv 2) hiter
            ((jChain S).iter_nonneg outReward r (fun x _ => hφ0 x) 0 _) (by positivity)
      _ = 4 * A2 * Real.exp (-κ2 * r) := by ring

end

end E5.Carry.Markov
