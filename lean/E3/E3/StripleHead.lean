import E3.StripleHeadFinite

/-! # The head and periodic middle in the box (Theorem S‴) -/

namespace E3.S3

open Finset HeadSandwich Filter Real

/-- A fixed constant times a power saving is negligible relative to the required log error. -/
private lemma const_rpow_le_log_error {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, C*(N:ℝ)^(-s) ≤ Real.log (N:ℝ)^(-3:ℝ)/4 := by
  let D : ℝ := 4*(C+1)
  have hD : 0 < D := by dsimp [D]; linarith
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hsmall := hNat.eventually ((isLittleO_log_rpow_rpow_atTop 3 hs).bound (inv_pos.mpr hD))
  filter_upwards [hsmall, (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 1,
    eventually_ge_atTop (1:ℕ)] with N h hlog hN
  have hNpos : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hlpos : 0 < Real.log (N:ℝ) := zero_lt_one.trans_le hlog
  have hP : 0 < (N:ℝ)^s := Real.rpow_pos_of_pos hNpos _
  have hL : 0 < Real.log (N:ℝ)^(3:ℝ) := Real.rpow_pos_of_pos hlpos _
  change ‖Real.log (N:ℝ)^(3:ℝ)‖ ≤ D⁻¹ * ‖(N:ℝ)^s‖ at h
  simp only [Real.norm_of_nonneg hP.le, Real.norm_of_nonneg hL.le, inv_mul_eq_div] at h
  have h' : 4*C*(Real.log (N:ℝ)^(3:ℝ)) ≤ (N:ℝ)^s := by
    have h'' := (le_div_iff₀ hD).1 h
    dsimp only [D] at h''
    nlinarith only [h'',hL.le]
  rw [Real.rpow_neg hNpos.le, Real.rpow_neg hlpos.le]
  calc
    _ ≤ 1/(4*Real.log (N:ℝ)^(3:ℝ)) := by
      rw [← div_eq_mul_inv]
      apply (div_le_div_iff₀ hP (by positivity : (0:ℝ) < 4*Real.log (N:ℝ)^(3:ℝ))).2
      nlinarith only [h']
    _ = _ := by ring

/-- All numerical budgets are uniform in both prime sets and the shared middle modulus. -/
private lemma headMid_budgets (K r Z₀ : ℕ) {c ε θ C A₁ : ℝ}
    (hc : 0 < c) (hc' : c < 1/3) (hε : 0 < ε) (hε' : ε < 1)
    (hθ : 0 < θ) (hC : 0 ≤ C) (hA : 1 ≤ A₁) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      let Z := MS.sandwichZ c N
      let B := MS.sandwichB C c N
      let e := Real.log (N:ℝ)^(-3:ℝ)
      1 ≤ N ∧ Z₀ ≤ Z ∧ B ≤ (N:ℝ)^θ ∧ 4/(Z:ℝ) ≤ e/4 ∧
      B*(2*(K:ℝ)*B*((N:ℝ)^(1-ε))/N) ≤ e/4 ∧
      B*(N:ℝ)^(-((r:ℝ)+3))*(A₁*(N:ℝ))^r ≤ e/4 := by
  have hNat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlog := (Real.tendsto_log_atTop.comp hNat).eventually_ge_atTop 32
  have hB₁ := MS.sandwichB_eventually_le_rpow hC hc hc' (by linarith : 0 < ε/4)
  have hB₂ := MS.sandwichB_eventually_le_rpow hC hc hc' (by norm_num : (0:ℝ) < 1)
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1:ℕ), MS.sandwichZ_eventually_ge hc Z₀,
    MS.sandwichB_eventually_le_rpow hC hc hc' hθ, MS.sandwichZ_inv_eventually hc,
    MS.Z1_inv_eventually_le_log_rpow hc (by norm_num : (0:ℝ)<4), hlog, hB₁, hB₂,
    const_rpow_le_log_error (s := ε/2) (C := 2*(K:ℝ)) (by linarith) (by positivity),
    const_rpow_le_log_error (s := 2) (C := A₁^r) (by norm_num) (by positivity)] with
    N hN hZ hB hinv hinvlog hl hBsmall hBmedium htransport htail
  change 32 ≤ Real.log (N:ℝ) at hl
  dsimp only
  refine ⟨hN,hZ,hB,?_,?_,?_⟩
  · have hlp : 0 < Real.log (N:ℝ) := by linarith
    calc
      _ = 4*(1/(MS.sandwichZ c N:ℝ)) := by ring
      _ ≤ 4*(2/MS.Z1 c N) := mul_le_mul_of_nonneg_left hinv (by norm_num)
      _ = 8*(1/MS.Z1 c N) := by ring
      _ ≤ 8*Real.log (N:ℝ)^(-4:ℝ) := mul_le_mul_of_nonneg_left hinvlog (by norm_num)
      _ = 8/(Real.log (N:ℝ)^(4:ℝ)) := by rw [Real.rpow_neg hlp.le, div_eq_mul_inv]
      _ ≤ 1/(4*Real.log (N:ℝ)^(3:ℝ)) := by
        rw [show (4:ℝ) = 3+1 by norm_num, Real.rpow_add hlp, Real.rpow_one]
        apply (div_le_div_iff₀ (by positivity) (by positivity)).2
        have ht := mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg hlp.le (3:ℝ))
        nlinarith only [ht]
      _ = Real.log (N:ℝ)^(-3:ℝ)/4 := by rw [Real.rpow_neg hlp.le]; ring
  · have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    let B := MS.sandwichB C c N
    have hB0 : 0 ≤ B := by unfold B MS.sandwichB; positivity
    have hm : B*(2*(K:ℝ)*B*(N:ℝ)^(1-ε)/N) ≤
        (N:ℝ)^(ε/4)*(2*(K:ℝ)*(N:ℝ)^(ε/4)*(N:ℝ)^(1-ε)/N) := by gcongr
    refine hm.trans ?_
    calc
      _ = (2*(K:ℝ))*(((N:ℝ)^(ε/4)*(N:ℝ)^(ε/4)*(N:ℝ)^(1-ε))/N) := by ring
      _ = (2*(K:ℝ))*(N:ℝ)^(-(ε/2)) := by
        congr 1
        rw [← Real.rpow_add hNp, ← Real.rpow_add hNp]
        conv_lhs => arg 2; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_sub hNp]
        congr 1
        ring
      _ ≤ _ := htransport
  · have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from hN)
    rw [Real.rpow_one] at hBmedium
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBmedium (by positivity))
      (by positivity : 0 ≤ (A₁*(N:ℝ))^r)).trans ?_
    calc
      _ = A₁^r*((N:ℝ)*(N:ℝ)^(-((r:ℝ)+3))*(N:ℝ)^r) := by rw [mul_pow]; ring
      _ = A₁^r*(N:ℝ)^(-2:ℝ) := by
        congr 1
        conv_lhs => arg 1; arg 1; rw [← Real.rpow_one (N:ℝ)]
        rw [← Real.rpow_natCast, ← Real.rpow_add hNp, ← Real.rpow_add hNp]
        congr 1
        ring
      _ ≤ _ := htail

/-- The exact shared head-and-middle estimate, from the published Boolean sandwich and the
cellwise tail estimate. The exponent budget is chosen before `A₁` enters the proof. -/
theorem headMidBox_of_inputs (hBazzi : BazziRazborov) (hMidTail : MidTail) : HeadMidBox := by
  intro c η ε hc hc' hη hη' hε hε' r
  obtain ⟨K₀,hK₀⟩ := hMidTail η ε hη hη' hε hε' r ((r:ℝ)+3)
  refine ⟨K₀,fun K hK hKe A₁ hA => ?_⟩
  obtain ⟨θ,hθ,hMT⟩ := hK₀ K hK hKe
  obtain ⟨N₁,hN₁⟩ := hMT A₁ hA
  obtain ⟨C,hC,Z₀,hSand⟩ := quantHeadSandwich_of_bazzi hBazzi K
  obtain ⟨N₂,hN₂⟩ := headMid_budgets K r Z₀ hc hc' hε hε' hθ (by linarith : 0 ≤ C) hA
  refine ⟨max N₁ (N₂:ℝ),fun N hN P₀ M J Pmid t tJ hPmid hPmid' hP₀ hM hJr hJ => ?_⟩
  have hN₁' := (le_max_left N₁ (N₂:ℝ)).trans hN
  have hN₂' : N₂ ≤ N := by exact_mod_cast (le_max_right N₁ (N₂:ℝ)).trans hN
  let Z := MS.sandwichZ c N
  let B := MS.sandwichB C c N
  let e := Real.log (N:ℝ)^(-3:ℝ)
  let ξ := (N:ℝ)^(-((r:ℝ)+3))
  obtain ⟨hN0,hZ,hB,hδ,htr,htail⟩ := hN₂ N hN₂'
  have hP (p : ℕ) (hp : p ∈ P₀) : p.Prime ∧ p ≠ 2 ∧ ord2 p ≤ Z :=
    ⟨(hP₀ p hp).1,(hP₀ p hp).2.1,Nat.le_floor (hP₀ p hp).2.2⟩
  obtain ⟨D,hD,⟨F⟩⟩ := hSand Z hZ P₀ t hP
  have hM' (q : ℕ) (hq : q ∈ M) : q.Prime ∧ q ≠ 2 := ⟨(hM q hq).1,(hM q hq).2.1⟩
  have hMd (q : ℕ) (hq : q ∈ M) : ord2 q ∣ Pmid := (hM q hq).2.2.2.2
  have hdis : Disjoint P₀ M := Finset.disjoint_left.mpr fun p hp hmp =>
    (not_lt_of_ge (hP₀ p hp).2.2) (hM p hmp).2.2.1
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hNpos : (0:ℝ) < N := by linarith
  obtain ⟨hd,hd'⟩ := tailNJ_le (η := η) hN1 hA J hJr
    (fun p hp => ⟨(hJ p hp).1,(hJ p hp).2.1,(hJ p hp).2.2.1⟩)
  have hξ : 0 ≤ ξ := Real.rpow_nonneg hNpos.le _
  have hB0 : 0 ≤ B := by unfold B MS.sandwichB; positivity
  have hcell (m bv : Fin K → ℕ) (hm : ∀ j, 0 < m j ∧ m j ≤ D)
      (hn : (MS.cellBox K N (fun j => (m j).lcm Pmid) bv).Nonempty) :
      |MS.cellBoxMean K N (fun j => (m j).lcm Pmid) bv (xS J tJ) - 1/MS.NJ J| ≤ ξ :=
    hN₁ N hN₁' J tJ Pmid m bv hPmid hPmid' hJr hJ
      (fun j => ⟨(hm j).1,(show (m j:ℝ) ≤ D by exact_mod_cast (hm j).2).trans (hD.trans hB)⟩) hn
  have hh := headMid_finite (K := K) (B := B) (δ := 4/(Z:ℝ)) (show 0 < N from hN0)
    (show 0 < Pmid from hPmid) P₀ M J t tJ (fun p hp => ⟨(hP₀ p hp).1,(hP₀ p hp).2.1⟩)
    hM' hMd hdis hd hξ F hcell
  dsimp only at hh
  let τ := B*(2*(K:ℝ)*((D*lcmOrd M:ℕ):ℝ)/N)
  have hRR : (lcmOrd M:ℝ) ≤ (N:ℝ)^(1-ε) := by
    have hn : lcmOrd M ≤ Pmid := Nat.le_of_dvd (show 0 < Pmid from hPmid) (Finset.lcm_dvd hMd)
    exact (show (lcmOrd M:ℝ) ≤ Pmid by exact_mod_cast hn).trans hPmid'
  have hτ : τ ≤ e/4 := by
    refine le_trans ?_ htr
    change B * (2*(K:ℝ)*((D*lcmOrd M:ℕ):ℝ)/N) ≤ B*(2*(K:ℝ)*B*(N:ℝ)^(1-ε)/N)
    push_cast
    rw [mul_assoc (2*(K:ℝ)) B ((N:ℝ)^(1-ε))]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul (show (D:ℝ) ≤ B from hD) hRR (by positivity) hB0)
        (by positivity)) hNpos.le) hB0
  have hξ' : B*ξ ≤ (e/4)/MS.NJ J := by
    apply (le_div_iff₀ hd).2
    exact (mul_le_mul_of_nonneg_left hd' (mul_nonneg hB0 hξ)).trans htail
  have he : 0 ≤ e := by unfold e; positivity
  refine ⟨hh.1.trans (by linarith only [hδ,hτ,he]),hh.2.trans ?_⟩
  calc
    _ ≤ ((e/4)+2*(e/4))/MS.NJ J + (e/4)/MS.NJ J := by
      apply add_le_add _ hξ'
      exact div_le_div_of_nonneg_right (add_le_add hδ (mul_le_mul_of_nonneg_left hτ (by norm_num))) hd.le
    _ = _ := by ring

end E3.S3
