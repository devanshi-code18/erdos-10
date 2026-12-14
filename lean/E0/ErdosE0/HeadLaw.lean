import ErdosE0.Final

/-!
# Theorem R's head law `ν` (paper Theorem 9.16, head inputs (H1)–(H2))

Generalization of `main_setup` (Theorem 9.4's distorted law): every even `K ≥ K₀`, and structure
sets `P ∪ F` with `F ⊆ F_D`.
-/

namespace Erdos10.E0.Avoid

open Finset Erdos10.E0.Distort
open Classical

theorem NF_eq (F : Finset ℕ) : NF F = ∏ i ∈ F, i := by
  unfold NF; exact Finset.prod_coe_sort F (fun i => i)

theorem NF_mono {F0 F : Finset ℕ} (hF0 : ∀ p ∈ F0, p.Prime ∧ p ≠ 2) (h : F ⊆ F0) : NF F ≤ NF F0 := by
  rw [NF_eq, NF_eq]
  apply Finset.prod_le_prod_of_subset_of_one_le' h
  intro i hi _
  exact (hF0 i hi).1.one_lt.le

/-- A uniform `λ < 1` for all subsets of a fixed set of odd primes. -/
theorem exists_lam_sub (F0 : Finset ℕ) (hF0 : ∀ p ∈ F0, p.Prime ∧ p ≠ 2) :
    ∃ lam : ℝ, 0 ≤ lam ∧ lam < 1 ∧ ∀ (F : Finset ℕ) (hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2), F ⊆ F0 →
      ∀ t : ZMod (NF F), t ≠ 0 →
        haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (hF p hp).1).ne'⟩
        muHat (Subgroup.zpowers (g2 hF)) t ≤ lam := by
  let lamF : Finset ℕ → ℝ := fun F =>
    if h : ∀ p ∈ F, p.Prime ∧ p ≠ 2 then Classical.choose (exists_lam F h) else 0
  have hspec : ∀ F (h : ∀ p ∈ F, p.Prime ∧ p ≠ 2), 0 ≤ lamF F ∧ lamF F < 1 ∧
      ∀ t : ZMod (NF F), t ≠ 0 →
        haveI : NeZero (NF F) := ⟨(NF_pos fun p hp => (h p hp).1).ne'⟩
        muHat (Subgroup.zpowers (g2 h)) t ≤ lamF F := by
    intro F h
    simp only [lamF, dif_pos h]
    exact Classical.choose_spec (exists_lam F h)
  obtain ⟨Fs, hFs, hmax⟩ := F0.powerset.exists_max_image lamF ⟨∅, Finset.empty_mem_powerset _⟩
  have hFsP : ∀ p ∈ Fs, p.Prime ∧ p ≠ 2 := fun p hp => hF0 p (Finset.mem_powerset.1 hFs hp)
  obtain ⟨h0, h1, -⟩ := hspec Fs hFsP
  refine ⟨lamF Fs, h0, h1, fun F hF hsub t ht => ?_⟩
  exact ((hspec F hF).2.2 t ht).trans (hmax F (Finset.mem_powerset.2 hsub))

/-- Theorem 9.4's distorted law, uniformly in every even `K ≥ K₀`, for any structure set `P ∪ F` with
`F ⊆ F_D` containing the constraint primes of small smooth order. -/
theorem main_setup2 (hBGK : BGK) (hBC : BourgainChangTwoPrime) (hBSG : PolyBSG)
    (hMert : Erdos10.E1.MertensReciprocal) :
    ∃ Q D : ℕ, ∃ ρ : ℝ, ∃ K₀ : ℕ, 16 ≤ Q ∧ 0 < ρ ∧ ∀ K : ℕ, K₀ ≤ K → Even K →
      ∀ (P F : Finset ℕ) (r : ℕ → ℕ), (∀ p ∈ P, p.Prime ∧ p ≠ 2) → F ⊆ FD Q D →
      (∀ p ∈ P, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F) → ∀ [NeZero (bigM (P ∪ F))],
        (G0 (P ∪ F) P Q K r).Nonempty ∧ cdom (P ∪ F) P Q K r 0 ≤ 2 / ρ ∧
        ∑ j ∈ Finset.Icc 1 (nb (P ∪ F) Q),
            Enu (S (P ∪ F) Q K) (κ (P ∪ F) P Q K r) (nb (P ∪ F) Q + 1)
              (liftD (badInd (P ∪ F) P Q K r j)) +
          ∑ p ∈ sparseSet P Q, Enu (S (P ∪ F) Q K) (κ (P ∪ F) P Q K r) (nb (P ∪ F) Q + 1)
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
  set F0 := FD Q D
  have hF0 := FD_props Q D
  obtain ⟨lam, hlam0, hlam1, hlamS⟩ := exists_lam_sub F0 hF0
  have hNF0 : (0 : ℝ) < NF F0 := by exact_mod_cast NF_pos (fun p hp => (hF0 p hp).1)
  obtain ⟨K0, hK0⟩ := exists_pow_lt_of_lt_one (show 0 < ρ / 4 / (NF F0) by positivity) hlam1
  refine ⟨Q, D, ρ, K4 + K1 + K2 + K0, hQ16, hρ, ?_⟩
  intro K hK hKe P F r hP0 hFsub hFall0 _
  have hF : ∀ p ∈ F, p.Prime ∧ p ≠ 2 := fun p hp => hF0 p (hFsub hp)
  have hlam := hlamS F hF hFsub
  -- the structure set
  set P' := P ∪ F
  have hP' : OddPrimes P' := by
    intro p hp
    rcases Finset.mem_union.1 hp with h | h
    · exact hP0 p h
    · exact hF p h
  have hPc : P ⊆ P' := Finset.subset_union_left
  have hFP : F ⊆ P' := Finset.subset_union_right
  have hK4 : K4 ≤ K := by omega
  have hK1 : K1 ≤ K := by omega
  have hK2 : K2 ≤ K := by omega
  have hatomK : AtomAt K C4 := hatom K hK4 hKe
  have hsingK := fun (p : ℕ) [NeZero p] (hp : p.Prime) (H : Subgroup (ZMod p)ˣ)
      (hH : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card H) (c : ZMod p) => hsing p hp H hH K hK1 c
  have hprK := fun (p p' : ℕ) [NeZero p] [NeZero p'] (hp : p.Prime) (hp' : p'.Prime) (hpp' : p ≠ p')
      (H : Subgroup (ZMod p × ZMod p')ˣ)
      (h1 : (p : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₁ H)) (h2 : (p' : ℝ) ^ (1 / 10 : ℝ) ≤ Nat.card (proj₂ H))
      (c1 : ZMod p) (c2 : ZMod p') => hpr p p' hp hp' hpp' H h1 h2 K hK2 c1 c2
  -- Step 1
  have hFsm : ∀ p ∈ F, ∀ q, q.Prime → q ∣ ordTwo p → q ≤ Q := fun p hp =>
    (Finset.mem_filter.1 (hFsub hp)).2.2.2.1
  have hFall : ∀ p ∈ P, Smooth Q (ordTwo p) → ordTwo p ≤ D → p ∈ F := hFall0
  have hρT : ρ ≤ ∏ p ∈ (smoothSet P Q).filter (fun p => ordTwo p ≤ D), (1 - 1 / (p : ℝ)) := by
    apply hrho Q hQ16
    intro p hp
    obtain ⟨hp1, -⟩ := Finset.mem_filter.1 hp
    obtain ⟨hpP, hsm⟩ := Finset.mem_filter.1 hp1
    exact ⟨(hP0 p hpP).1, (hP0 p hpP).2, hsm⟩
  have hmix : (NF F : ℝ) * lam ^ K ≤ ρ / 4 := by
    have h1 : lam ^ K ≤ lam ^ K0 := pow_le_pow_of_le_one hlam0 hlam1.le (by omega)
    have h2 : (NF F0 : ℝ) * lam ^ K0 ≤ ρ / 4 := by
      have := hK0.le
      rw [le_div_iff₀ hNF0] at this; linarith
    have h3 : (NF F : ℝ) ≤ NF F0 := by exact_mod_cast NF_mono hF0 hFsub
    have h4 : 0 ≤ lam ^ K := pow_nonneg hlam0 K
    have h5 : (0 : ℝ) ≤ NF F := Nat.cast_nonneg _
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

end Erdos10.E0.Avoid
