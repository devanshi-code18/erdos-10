import ErdosE0.Transfer

/-!
# Theorem 9.4 and the survival bound (5) (= (9.3), `eq:cong-survival`), with one `K`
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

/-- The constants of Theorem 9.4 and the distorted law, uniformly in `P` and `r`. -/
theorem main_setup (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG)
    (hMert : Erdos10.E1.MertensReciprocal) :
    ∃ K Q D : ℕ, ∃ ρ B1 : ℝ, Even K ∧ 16 ≤ Q ∧ 0 < ρ ∧ 0 ≤ B1 ∧
      (∀ (p : ℕ) [NeZero p], p.Prime → ∀ H : Subgroup (ZMod p)ˣ,
        (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H → ∀ c : ZMod p,
          (cnt H (fun _ : Fin K => (1 : ZMod p)) c : ℝ) / (Nat.card H : ℝ) ^ K ≤ B1 / p) ∧
      ∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) → ∀ [NeZero (bigM (P ∪ FD Q D))],
        (G0 (P ∪ FD Q D) P Q K r).Nonempty ∧ cdom (P ∪ FD Q D) P Q K r 0 ≤ 2 / ρ ∧
        ∑ j ∈ Finset.Icc 1 (nb (P ∪ FD Q D) Q),
            Enu (S (P ∪ FD Q D) Q K) (κ (P ∪ FD Q D) P Q K r) (nb (P ∪ FD Q D) Q + 1)
              (liftD (badInd (P ∪ FD Q D) P Q K r j)) +
          ∑ p ∈ sparseSet P Q, Enu (S (P ∪ FD Q D) Q K) (κ (P ∪ FD Q D) P Q K r) (nb (P ∪ FD Q D) Q + 1)
              (fun ω => if Ev r p ω then 1 else 0) ≤ 1 / 2 := by
  obtain ⟨K4, C4, hC4, hatom⟩ := atomAt_of hBGK hBSG
  obtain ⟨K1, -, B1, hB1, hsing⟩ := dense_single hBGK
  obtain ⟨K2, -, B2, hB2, hpr⟩ := dense_pair hBGK hBC
  obtain ⟨c, hc, hrho⟩ := rho_bound hMert
  obtain ⟨CW, hCW, hWb⟩ := W_bound hMert
  set KA := B2 * CW ^ 2 + B1 * CW + B1 * C4 * CW
  have hKA : 0 ≤ KA := by positivity
  set M0 : ℝ := 16 ^ 4 * (8 * KA * 136 ^ 34 + 2 * C4) / c
  have hM0 : 0 ≤ M0 := by positivity
  set Q : ℕ := max 16 ⌈(2 * M0 + 1) ^ 4⌉₊
  have hQ16 : 16 ≤ Q := le_max_left _ _
  have hQR : (16 : ℝ) ≤ Q := by exact_mod_cast hQ16
  have hQ0 : (0 : ℝ) < Q := by linarith
  set lQ := Real.log Q
  have hlQ0 : 0 < lQ := Real.log_pos (by linarith)
  set ρ := c / lQ ^ 4
  have hρ : 0 < ρ := by positivity
  obtain ⟨D, hD⟩ := tail_D Q hC4 (show 0 < ρ / 4 by positivity)
  set F := FD Q D
  have hF := FD_props Q D
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_lam F hF
  have hNF : (0 : ℝ) < NF F := by exact_mod_cast NF_pos (fun p hp => (hF p hp).1)
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 4 / (NF F) by positivity) hlam1
  set K := 2 * (K4 + K1 + K2 + K0 + 1)
  have hK1' : K1 ≤ K := by simp only [K]; omega
  refine ⟨K, Q, D, ρ, B1, even_two_mul _, hQ16, hρ, hB1,
    fun p _ hp H hH c => hsing p hp H hH K hK1' c, ?_⟩
  intro P r hP0 _
  -- the structure set
  set P' := P ∪ F
  have hP' : OddPrimes P' := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hP0 p h
    · exact hF p h
  have hPc : P ⊆ P' := Finset.subset_union_left
  have hFP : F ⊆ P' := Finset.subset_union_right
  have hK4 : K4 ≤ K := by simp only [K]; omega
  have hK1 : K1 ≤ K := by simp only [K]; omega
  have hK2 : K2 ≤ K := by simp only [K]; omega
  have hatomK : AtomAt K C4 := hatom K hK4 (even_two_mul _)
  have hsingK := fun (p : ℕ) [NeZero p] (hp : p.Prime) (H : Subgroup (ZMod p)ˣ)
      (hH : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H) (c : ZMod p) => hsing p hp H hH K hK1 c
  have hprK := fun (p p' : ℕ) [NeZero p] [NeZero p'] (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
      (H : Subgroup (ZMod p × ZMod p')ˣ)
      (h1 : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H)) (h2 : (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H))
      (c1 : ZMod p) (c2 : ZMod p') => hpr p p' hp hp' hpp' H h1 h2 K hK2 c1 c2
  -- Step 1
  have hFsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q := fun p hp => (Finset.mem_filter.1 hp).2.2.2.1
  have hFall : ∀ p ∈ P, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F :=
    fun p hp hsm hd => mem_FD (hP0 p hp).1 (hP0 p hp).2 hsm hd
  have hρT : ρ ≤ ∏ p ∈ (smoothSet P Q).filter (fun p => ordTwo p ≤ D), (1 - 1 / (p : ℝ)) := by
    apply hrho Q hQ16
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpP, hsm⟩ := Finset.mem_filter.1 hp1
    exact ⟨(hP0 p hpP).1, (hP0 p hpP).2, hsm⟩
  have hmix : (NF F : ℝ) * lam ^ K ≤ ρ / 4 := by
    have h1 : lam ^ K ≤ lam ^ K0 := pow_le_pow_of_le_one hlam0 hlam1.le (by simp only [K]; omega)
    have h2 : (NF F : ℝ) * lam ^ K0 ≤ ρ / 4 := by
      have := hK0.le
      rw [le_div_iff₀ hNF] at this; linarith
    nlinarith
  have htail : ∑ p ∈ (smoothSet P Q).filter (fun p => ¬ ordTwo p ≤ D),
      (1 / (p : ℝ) + C4 * (ordTwo p : ℝ) ^ (-(4 : ℝ))) ≤ ρ / 4 := by
    apply hD
    intro p hp
    obtain ⟨hp1, hpD⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpP, hsm⟩ := Finset.mem_filter.1 hp1
    exact ⟨(hP0 p hpP).1, two_le_ordTwo hP' (hPc hpP), hsm, by omega⟩
  have hG0 := G0_large (K := K) (r := r) hP' hPc hF hFP hFsm hFall hatomK lam ρ hlam0 hlam hρT hmix htail
  have hS0 : (0 : ℝ) < (S P' Q K 0).card := by exact_mod_cast (S_nonempty 0).card_pos
  have hGpos : (0 : ℝ) < (G0 P' P Q K r).card := by
    have : 0 < ((G0 P' P Q K r).card : ℝ) / (S P' Q K 0).card := lt_of_lt_of_le (by positivity) hG0
    exact (div_pos_iff_of_pos_right hS0).1 this
  have hGne : (G0 P' P Q K r).Nonempty := Finset.card_pos.1 (by exact_mod_cast hGpos)
  set c0 := cdom P' P Q K r 0
  have hc0 : c0 ≤ 2 / ρ := by
    simp only [c0, cdom, if_true]
    rw [div_le_div_iff₀ hGpos hρ]
    rw [le_div_iff₀ hS0] at hG0
    linarith
  have hc0nn : 0 ≤ c0 := le_trans zero_le_one (cdom_ge_one hQ16 hGne 0)
  -- leak totals
  have hlayer := layer_total (Pc := P) hP' hPc hQ16 hCW hc0nn hB1 hB2 hC4
    (fun q hq hQq L hL => hWb Q hQ16 q hq hQq L hL)
  have hsparse := sparse_total (P := P') hP' hPc hQ16 hc0nn hC4
  have hbound : ∑ j ∈ Finset.Icc 1 (nb P' Q),
        Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (liftD (badInd P' P Q K r j)) +
      ∑ p ∈ sparseSet P Q, Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (fun ω => if Ev r p ω then 1 else 0)
        ≤ 1 / 2 := by
    have h1 : ∑ j ∈ Finset.Icc 1 (nb P' Q),
        Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) (liftD (badInd P' P Q K r j)) ≤
        4 * c0 * KA * 136 ^ 34 / Real.sqrt Q := by
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) hlayer
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      exact layer_leak hP' hPc hQ16 hGne hC4 hB1 hB2 hatomK hsingK hprK j hj1 hjn
    have h2 : ∑ p ∈ sparseSet P Q, Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1)
        (fun ω => if Ev r p ω then 1 else 0) ≤ c0 * C4 / Q := by
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) hsparse
      exact sparse_leak hP' hPc hQ16 hGne hatomK hp
    -- numerics
    have hsq : (0 : ℝ) < Real.sqrt Q := Real.sqrt_pos.2 hQ0
    have hsqQ : Real.sqrt Q ≤ Q := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have hlog4 : lQ ^ 4 ≤ 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := log_le_rpow_div hQ0 (show (0 : ℝ) < 1 / 16 by norm_num)
      have h2 : lQ ≤ 16 * (Q : ℝ) ^ (1 / 16 : ℝ) := by
        have : (Q : ℝ) ^ (1 / 16 : ℝ) / (1 / 16) = 16 * (Q : ℝ) ^ (1 / 16 : ℝ) := by ring
        linarith
      calc lQ ^ 4 ≤ (16 * (Q : ℝ) ^ (1 / 16 : ℝ)) ^ 4 := pow_le_pow_left₀ hlQ0.le h2 4
        _ = 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) := by
            rw [mul_pow]; congr 1
            rw [← Real.rpow_natCast ((Q : ℝ) ^ (1 / 16 : ℝ)) 4, ← Real.rpow_mul hQ0.le]; norm_num
    have hinvρ : 2 / ρ ≤ 2 * 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) / c := by
      simp only [ρ]
      rw [div_div_eq_mul_div, div_le_div_iff₀ hc hc]
      nlinarith
    have hQq : 2 * M0 + 1 ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 : (2 * M0 + 1) ^ 4 ≤ (Q : ℝ) := by
        have : ((2 * M0 + 1) ^ 4 : ℝ) ≤ ⌈(2 * M0 + 1) ^ 4⌉₊ := Nat.le_ceil _
        have hceil : ⌈(2 * M0 + 1) ^ 4⌉₊ ≤ Q := le_max_right _ _
        exact this.trans (by exact_mod_cast hceil)
      calc 2 * M0 + 1 = ((2 * M0 + 1) ^ 4) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ (Q : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
    have hsqrt_eq : Real.sqrt Q = (Q : ℝ) ^ (1 / 4 : ℝ) * (Q : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_add hQ0, Real.sqrt_eq_rpow]; norm_num
    have hq4pos : 0 < (Q : ℝ) ^ (1 / 4 : ℝ) := by positivity
    have htot : 4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Q ≤
        c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by
      have : c0 * C4 / Q ≤ c0 * C4 / Real.sqrt Q := by
        apply div_le_div_of_nonneg_left (by positivity) hsq hsqQ
      calc 4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Q ≤
          4 * c0 * KA * 136 ^ 34 / Real.sqrt Q + c0 * C4 / Real.sqrt Q := by linarith
        _ = c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by ring
    have hfin : c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q ≤ 1 / 2 := by
      have hA : 0 ≤ 4 * KA * 136 ^ 34 + C4 := by positivity
      calc c0 * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q
          ≤ (2 * 16 ^ 4 * (Q : ℝ) ^ (1 / 4 : ℝ) / c) * (4 * KA * 136 ^ 34 + C4) / Real.sqrt Q := by
            gcongr; exact hc0.trans hinvρ
        _ = M0 / (Q : ℝ) ^ (1 / 4 : ℝ) := by
            rw [hsqrt_eq]; simp only [M0]; field_simp; ring
        _ ≤ M0 / (2 * M0 + 1) := div_le_div_of_nonneg_left hM0 (by positivity) hQq
        _ ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  exact ⟨hGne, hc0, hbound⟩

theorem thetaP_ge_one {Q q : ℕ} (hq : 1 < q) : 1 ≤ thetaP Q q := by
  unfold thetaP
  split_ifs
  · have h1 : (q : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq) (by norm_num)
    have h0 : 0 ≤ (q : ℝ) ^ (-(1 / 4 : ℝ)) := by positivity
    rw [one_le_inv₀ (by linarith)]; linarith
  · exact le_rfl

theorem theta_mono {Q d m : ℕ} (hdm : d ∣ m) (hm : m ≠ 0) : theta Q d ≤ theta Q m := by
  rw [theta_eq_prod, theta_eq_prod]
  exact prod_le_prod_of_subset_real (Nat.primeFactors_mono hdm hm) _
    (fun q hq => thetaP_ge_one (Nat.prime_of_mem_primeFactors hq).one_lt)

theorem pow_two_castHom {p M L : ℕ} [NeZero M] [NeZero L] (hL : L ∣ M) (hdL : ordTwo p ∣ L)
    (x : ZMod M) : (2 : ZMod p) ^ (ZMod.castHom hL (ZMod L) x).val = (2 : ZMod p) ^ x.val := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  exact pow_mod_of_orderOf_dvd hdL _

/-- `Fin L ≃ ZMod L` preserving `val`. -/
def finZModEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun i := (i.val : ZMod L)
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.2)
  right_inv x := ZMod.natCast_zmod_val x

theorem val_finZModEquiv {L : ℕ} [NeZero L] (i : Fin L) : (finZModEquiv L i).val = i.val :=
  ZMod.val_cast_of_lt i.2

theorem log_log_nine_pos : 0 < Real.log (Real.log 9) := by
  apply Real.log_pos
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

theorem natLog_pow_le (Z : ℕ) (hZ : 3 ≤ Z) :
    Real.log (Nat.log 2 (Z ^ 10)) ≤ Real.log 15 + Real.log (Real.log (3 * Z)) := by
  have hZR : (3 : ℝ) ≤ Z := by exact_mod_cast hZ
  have hl3 : 1 < Real.log (3 * Z) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]; have := Real.exp_one_lt_d9; nlinarith
  have hpos : 0 < Real.log 15 + Real.log (Real.log (3 * Z)) := by
    have := Real.log_pos (show (1 : ℝ) < 15 by norm_num)
    have := Real.log_pos hl3
    linarith
  rcases Nat.eq_zero_or_pos (Nat.log 2 (Z ^ 10)) with h0 | h0
  · rw [h0]; simp; linarith
  have h2pow : 2 ^ Nat.log 2 (Z ^ 10) ≤ Z ^ 10 := Nat.pow_log_le_self 2 (by positivity)
  have hlog2 : (Nat.log 2 (Z ^ 10) : ℝ) * Real.log 2 ≤ 10 * Real.log Z := by
    have := Real.log_le_log (by positivity) (show ((2 ^ Nat.log 2 (Z ^ 10) : ℕ) : ℝ) ≤ ((Z ^ 10 : ℕ) : ℝ) by
      exact_mod_cast h2pow)
    push_cast at this
    rwa [Real.log_pow, Real.log_pow] at this
  have hl2 := Real.log_two_gt_d9
  have hlZ : Real.log Z ≤ Real.log (3 * Z) := Real.log_le_log (by positivity) (by linarith)
  have hle : (Nat.log 2 (Z ^ 10) : ℝ) ≤ 15 * Real.log (3 * Z) := by
    have hlZ0 : 0 ≤ Real.log Z := Real.log_nonneg (by linarith)
    have : (Nat.log 2 (Z ^ 10) : ℝ) * Real.log 2 ≤ 15 * Real.log (3 * Z) * Real.log 2 := by nlinarith
    exact le_of_mul_le_mul_right this (by linarith)
  calc Real.log (Nat.log 2 (Z ^ 10)) ≤ Real.log (15 * Real.log (3 * Z)) :=
        Real.log_le_log (by exact_mod_cast h0) hle
    _ = Real.log 15 + Real.log (Real.log (3 * Z)) := Real.log_mul (by norm_num) (by linarith)

/-- **Theorem 9.4 and the survival bound (9.3)** (`thm:uniform`, `eq:cong-survival`), with one `K`.
Part 1: uniform avoidance with distinct positive exponents. Part 2: for `Z ≥ 3`, odd primes `P` with
`d(p) ≤ Z` and any residues, the uniform law on exponent residues modulo `L = lcm_{p ∈ P} d(p)`
avoids every forbidden residue with probability `≥ (log 3Z)^{-C₀}`. -/
theorem uniform_avoidance_survival (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG)
    (hMert : Erdos10.E1.MertensReciprocal) (hBT : BrunTitchmarsh) :
    ∃ K : ℕ, Even K ∧
      (∀ (P : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) →
        ∃ a : Fin K → ℕ, Function.Injective a ∧ (∀ i, 0 < a i) ∧
          ∀ p ∈ P, ¬ (∑ i, 2 ^ a i ≡ r p [MOD p])) ∧
      ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ Z : ℕ, 3 ≤ Z → ∀ (P : Finset ℕ) (r : ℕ → ℕ),
        (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ ordTwo p ≤ Z) →
        Real.log (3 * Z) ^ (-C0) ≤
          ((Finset.univ.filter (fun a : Fin K → Fin (P.lcm ordTwo) =>
            ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p]))).card : ℝ) /
            ((P.lcm ordTwo : ℕ) : ℝ) ^ K := by
  obtain ⟨K, Q, D, ρ, B1, hKe, hQ16, hρ, hB1, hsing, hmain⟩ := main_setup hBGK hBC hBSG hMert
  refine ⟨K, hKe, ?_, ?_⟩
  · intro P r hP0
    set P' := P ∪ FD Q D
    have hP' : OddPrimes P' := by
      intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hP0 p h
      · exact FD_props Q D p h
    haveI : NeZero (bigM P') := ⟨bigM_ne_zero hP'⟩
    have hPc : P ⊆ P' := Finset.subset_union_left
    obtain ⟨hGne, -, hb⟩ := hmain P r hP0
    obtain ⟨ω, hω, hgood⟩ := core_avoid hP' hPc hQ16 hGne (by linarith)
    -- the exponents
    refine ⟨fun k => (expo ω k).val + (k.val + 1) * bigM P', ?_, ?_, ?_⟩
    · intro i j hij
      have hM0' : 0 < bigM P' := Nat.pos_of_ne_zero (bigM_ne_zero hP')
      have hi := ZMod.val_lt (expo ω i)
      have hj := ZMod.val_lt (expo ω j)
      simp only at hij
      apply Fin.ext
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have : (i.val + 1) * bigM P' + bigM P' ≤ (j.val + 1) * bigM P' := by nlinarith
        omega
      · have : (j.val + 1) * bigM P' + bigM P' ≤ (i.val + 1) * bigM P' := by nlinarith
        omega
    · intro i
      have hM0' : 0 < bigM P' := Nat.pos_of_ne_zero (bigM_ne_zero hP')
      positivity
    · intro p hp hcong
      apply hgood p hp
      haveI : Fact p.Prime := ⟨(hP0 p hp).1⟩
      have hdM : ordTwo p ∣ bigM P' := ordTwo_dvd_bigM (hPc hp)
      have h2M : (2 : ZMod p) ^ bigM P' = 1 := by
        rw [← orderOf_dvd_iff_pow_eq_one]; exact hdM
      unfold Ev
      have hc := (ZMod.natCast_eq_natCast_iff _ _ _).2 hcong
      push_cast at hc
      have e : ∀ k : Fin K, (2 : ZMod p) ^ ((expo ω k).val + (k.val + 1) * (bigM P')) = (2 : ZMod p) ^ (expo ω k).val := by
        intro k; rw [pow_add, mul_comm (k.val + 1) (bigM P'), pow_mul, h2M, one_pow, mul_one]
      simp only [e] at hc
      exact hc
  · set b1 := 2 / Real.log 2
    set b0 := 1 + 2 / Real.log 2 * (1 + Real.log 15)
    set A1 := 8 * B1 * Real.exp 16 / ρ
    set α0 := 2 * (|Real.log (2 / ρ)| + 1) + A1 * b0
    set α1 := A1 * b1
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hl15 : 0 < Real.log 15 := Real.log_pos (by norm_num)
    have hA1 : 0 ≤ A1 := by positivity
    have hb0 : 0 ≤ b0 := by positivity
    have hb1 : 0 ≤ b1 := by positivity
    have hα0 : 0 ≤ α0 := by positivity
    have hα1 : 0 ≤ α1 := by positivity
    have hLL9 := log_log_nine_pos
    set C0 := α1 + (α0 + Real.log 2) / Real.log (Real.log 9)
    refine ⟨C0, by positivity, ?_⟩
    intro Z hZ P r hP0
    have hPodd : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => ⟨(hP0 p hp).1, (hP0 p hp).2.1⟩
    set P' := P ∪ FD Q D
    have hP' : OddPrimes P' := by
      intro p hp
      rcases Finset.mem_union.1 hp with h | h
      · exact hPodd p h
      · exact FD_props Q D p h
    haveI : NeZero (bigM P') := ⟨bigM_ne_zero hP'⟩
    haveI : NeZero (bigM P) := ⟨bigM_ne_zero hPodd⟩
    have hPc : P ⊆ P' := Finset.subset_union_left
    obtain ⟨hGne, hc0, hb⟩ := hmain P r hPodd
    have hκ := isKernel (r := r) (Pc := P) (P := P') (K := K) hQ16 hGne
    have hS : ∀ j, (S P' Q K j).Nonempty := fun j => S_nonempty j
    -- ν(G) ≥ 1/2
    have hνG := core_nuG (r := r) hP' hPc hQ16 hGne
    set νG := Enu (S P' Q K) (κ P' P Q K r) (nb P' Q + 1)
      (fun ω => if ∀ p ∈ P, ¬ Ev r p ω then (1 : ℝ) else 0)
    have hνG2 : 1 / 2 ≤ νG := by linarith
    -- entropy
    have hent := ent_bound (Pc := P) (r := r) hP' hPc hQ16 hGne hB1 hsing
    set c0 := cdom P' P Q K r 0
    have hc01 : 1 ≤ c0 := cdom_ge_one hQ16 hGne 0
    set β := 1 + 2 / Real.log 2 * (1 + Real.log (Nat.log 2 (Z ^ 10)))
    have hβ0 : 0 ≤ β := by
      have : 0 ≤ Real.log (Nat.log 2 (Z ^ 10)) := Real.log_natCast_nonneg _
      positivity
    have hθ : ∑ p ∈ P.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)), theta Q (ordTwo p) / p ≤
        Real.exp 16 * β := by
      refine le_trans ?_ (theta_sum_bound hBT Q hQ16 (Z ^ 10))
      have hsub : P.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)) ⊆ Nat.primesLE (Z ^ 10) := by
        intro p hp
        obtain ⟨hpP, hd, -⟩ := Finset.mem_filter.1 hp
        obtain ⟨hpp, hp2, hdZ⟩ := hP0 p hpP
        refine Nat.mem_primesLE.2 ⟨?_, hpp⟩
        have hlt : p < ordTwo p ^ 10 := by unfold Dense at hd; exact_mod_cast hd
        have : ordTwo p ^ 10 ≤ Z ^ 10 := Nat.pow_le_pow_left hdZ 10
        omega
      refine le_trans (Finset.sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p _ _ => div_nonneg (theta_nonneg Q _) (Nat.cast_nonneg _)))
      obtain ⟨hpP, -, -⟩ := Finset.mem_filter.1 hp
      obtain ⟨hpp, hp2, -⟩ := hP0 p hpP
      haveI : Fact p.Prime := ⟨hpp⟩
      have hdvd : ordTwo p ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one (two_ne_zero_zmod hp2)
      have hp1 : p - 1 ≠ 0 := by have := hpp.two_le; omega
      exact div_le_div_of_nonneg_right (theta_mono hdvd hp1) (Nat.cast_nonneg _)
    set E := |Real.log (2 / ρ)| + 4 * B1 * Real.exp 16 / ρ * β
    have hE0 : 0 ≤ E := by positivity
    have hentE : ent (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) ≤ E := by
      refine hent.trans ?_
      have h1 : Real.log c0 ≤ |Real.log (2 / ρ)| :=
        (Real.log_le_log (by linarith) hc0).trans (le_abs_self _)
      have hθ0 : 0 ≤ ∑ p ∈ P.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)), theta Q (ordTwo p) / p :=
        Finset.sum_nonneg fun p _ => div_nonneg (theta_nonneg Q _) (Nat.cast_nonneg _)
      have h2 : 2 * c0 * B1 * ∑ p ∈ P.filter (fun p => Dense p ∧ ¬ Smooth Q (ordTwo p)),
          theta Q (ordTwo p) / p ≤ 2 * (2 / ρ) * B1 * (Real.exp 16 * β) := by
        apply mul_le_mul _ hθ hθ0 (by positivity)
        exact mul_le_mul_of_nonneg_right (by linarith) hB1
      have h3 : 2 * (2 / ρ) * B1 * (Real.exp 16 * β) = 4 * B1 * Real.exp 16 / ρ * β := by ring
      simp only [E]; linarith
    -- two outcome
    have h2o := two_outcome hκ hS (nb P' Q + 1) (fun ω => ∀ p ∈ P, ¬ Ev r p ω) (by linarith)
    have hlow : (1 / 2) * Real.exp (-(2 * (E + 1))) ≤
        (((Ω (S P' Q K) (nb P' Q + 1)).filter (fun ω => ∀ p ∈ P, ¬ Ev r p ω)).card : ℝ) /
          (Ω (S P' Q K) (nb P' Q + 1)).card := by
      refine le_trans ?_ h2o
      have hνpos : 0 < νG := by linarith
      have e1 : Real.exp (-(2 * (E + 1))) ≤ Real.exp (-(ent (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) + 1) / νG) := by
        apply Real.exp_le_exp.2
        rw [neg_div, neg_le_neg_iff, div_le_iff₀ hνpos]
        nlinarith
      calc (1 / 2) * Real.exp (-(2 * (E + 1))) ≤ νG * Real.exp (-(2 * (E + 1))) :=
            mul_le_mul_of_nonneg_right hνG2 (Real.exp_pos _).le
        _ ≤ νG * Real.exp (-(ent (S P' Q K) (κ P' P Q K r) (nb P' Q + 1) + 1) / νG) :=
            mul_le_mul_of_nonneg_left e1 hνpos.le
    -- transfer to the uniform law on (ZMod L)^K
    set L := bigM P
    have hLdvd : L ∣ bigM P' := Finset.lcm_mono Finset.subset_union_left
    set F : (Fin K → ZMod L) → ℝ := fun b =>
      if ∀ p ∈ P, ¬ (∑ k, (2 : ZMod p) ^ (b k).val = ((r p : ℕ) : ZMod p)) then 1 else 0
    have htr := EU_transfer (Q := Q) (K := K) hP' hLdvd F
    have hEU : EU (S P' Q K) (nb P' Q + 1) (fun ω => F (fun k => ZMod.castHom hLdvd (ZMod L) (expo ω k))) =
        (((Ω (S P' Q K) (nb P' Q + 1)).filter (fun ω => ∀ p ∈ P, ¬ Ev r p ω)).card : ℝ) /
          (Ω (S P' Q K) (nb P' Q + 1)).card := by
      unfold EU
      congr 1
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hiff : (∀ p ∈ P, ¬ (∑ k, (2 : ZMod p) ^ (ZMod.castHom hLdvd (ZMod L) (expo ω k)).val =
          ((r p : ℕ) : ZMod p))) ↔ ∀ p ∈ P, ¬ Ev r p ω := by
        apply forall₂_congr
        intro p hp
        unfold Ev
        rw [Finset.sum_congr rfl fun k _ => pow_two_castHom hLdvd (ordTwo_dvd_bigM hp) (expo ω k)]
      simp only [F]
      by_cases h : ∀ p ∈ P, ¬ Ev r p ω
      · rw [if_pos (hiff.2 h), if_pos h]; simp
      · rw [if_neg (fun h' => h (hiff.1 h')), if_neg h]; simp
    have hsumF : ∑ b : Fin K → ZMod L, F b =
        ((Finset.univ.filter (fun a : Fin K → Fin (P.lcm ordTwo) =>
          ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p]))).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]
      symm
      refine Fintype.sum_equiv (Equiv.piCongrRight fun _ => finZModEquiv L) _ _ (fun a => ?_)
      change _ = F (fun k => finZModEquiv L (a k))
      simp only [F, val_finZModEquiv]
      have hiff : (∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p])) ↔
          ∀ p ∈ P, ¬ (∑ k, (2 : ZMod p) ^ (a k).val = ((r p : ℕ) : ZMod p)) := by
        apply forall₂_congr
        intro p _
        rw [← ZMod.natCast_eq_natCast_iff]
        push_cast
        rfl
      by_cases h : ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p])
      · rw [if_pos (hiff.1 h)]
        split_ifs with h'
        · simp
        · exact absurd h h'
      · rw [if_neg (fun h' => h (hiff.2 h'))]
        split_ifs with h'
        · exact absurd h' h
        · simp
    have hU : (1 / 2) * Real.exp (-(2 * (E + 1))) ≤
        ((Finset.univ.filter (fun a : Fin K → Fin (P.lcm ordTwo) =>
          ∀ p ∈ P, ¬ (∑ k, 2 ^ (a k).val ≡ r p [MOD p]))).card : ℝ) / ((P.lcm ordTwo : ℕ) : ℝ) ^ K := by
      rw [← hsumF]
      have : ((P.lcm ordTwo : ℕ) : ℝ) = (L : ℝ) := rfl
      rw [this, ← htr, hEU]
      exact hlow
    -- numerics
    refine le_trans ?_ hU
    set LL := Real.log (Real.log (3 * Z))
    have hZR : (3 : ℝ) ≤ Z := by exact_mod_cast hZ
    have hl3 : Real.log 9 ≤ Real.log (3 * Z) := Real.log_le_log (by norm_num) (by linarith)
    have hl9 : 1 < Real.log 9 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]; have := Real.exp_one_lt_d9; linarith
    have hLL : Real.log (Real.log 9) ≤ LL := Real.log_le_log (by linarith) hl3
    have hβ : β ≤ b0 + b1 * LL := by
      have := natLog_pow_le Z hZ
      simp only [β, b0, b1]
      have : 2 / Real.log 2 * (1 + Real.log (Nat.log 2 (Z ^ 10))) ≤
          2 / Real.log 2 * (1 + Real.log 15 + LL) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
      nlinarith
    have hexpo : 2 * (E + 1) ≤ α0 + α1 * LL := by
      simp only [E, α0, α1, A1]
      have : 4 * B1 * Real.exp 16 / ρ * β ≤ 4 * B1 * Real.exp 16 / ρ * (b0 + b1 * LL) :=
        mul_le_mul_of_nonneg_left hβ (by positivity)
      have e : 8 * B1 * Real.exp 16 / ρ = 2 * (4 * B1 * Real.exp 16 / ρ) := by ring
      rw [e]; nlinarith
    have hlogpos : 0 < Real.log (3 * Z) := by linarith
    rw [Real.rpow_def_of_pos hlogpos]
    rw [show (1 / 2 : ℝ) * Real.exp (-(2 * (E + 1))) = Real.exp (-(2 * (E + 1)) - Real.log 2) by
      rw [Real.exp_sub, Real.exp_log (by norm_num)]; ring]
    apply Real.exp_le_exp.2
    have hC0 : (α0 + Real.log 2) ≤ (C0 - α1) * LL := by
      have : C0 - α1 = (α0 + Real.log 2) / Real.log (Real.log 9) := by simp only [C0]; ring
      rw [this, div_mul_eq_mul_div, le_div_iff₀ hLL9]
      exact mul_le_mul_of_nonneg_left hLL (by positivity)
    have e : LL * -C0 = -(α1 * LL) - (C0 - α1) * LL := by ring
    rw [e]
    linarith

end Erdos10.E0.Avoid
