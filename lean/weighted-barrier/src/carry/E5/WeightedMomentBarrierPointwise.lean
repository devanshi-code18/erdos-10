import E5.WeightedMomentBarrierBandCover

/-! # Pointwise prime-only stability from the single partial cell -/

namespace Erdos10.WeightedBarrier
open Filter Finset
open scoped Classical Topology
noncomputable section

lemma cell_mass_eq_prefix_sub (J : Cell) {w : Weights} (hlo : 1≤J.lo) :
    J.mass w=mass w 0 ((J.hi:ℝ)-1)-mass w 0 ((J.lo:ℝ)-1) := by
  let a : ℝ := (J.lo:ℝ)-1
  let b : ℝ := (J.hi:ℝ)-1
  have hLo : (1:ℝ)≤J.lo := by exact_mod_cast hlo
  have hHi : (J.lo:ℝ)<J.hi := by exact_mod_cast J.lo_lt_hi
  have ha : 0≤a := by dsimp [a]; linarith
  have hb : 0≤b := by dsimp [b]; linarith
  change J.mass w=mass w 0 b-mass w 0 a
  simp only [Cell.mass_eq_prime_sum,mass_eq_sum]
  have hsub : windowPrimes 0 a⊆windowPrimes 0 b := by
    intro p hp
    obtain ⟨hP,h₀,h₁⟩ := (mem_windowPrimes ha).mp hp
    apply (mem_windowPrimes hb).mpr
    exact ⟨hP,h₀,by dsimp [a,b] at *; linarith⟩
  have hJ : J.primes=windowPrimes 0 b\windowPrimes 0 a := by
    ext p
    simp only [Cell.primes,Cell.points,mem_filter,mem_Ico,Finset.mem_sdiff,mem_windowPrimes ha,mem_windowPrimes hb]
    have hlo' : J.lo≤p ↔ a<(p:ℝ) := by
      have hh : J.lo≤p ↔ J.lo<p+1 := by omega
      rw [hh]
      dsimp [a]
      have H : ((J.lo:ℝ)<(p:ℝ)+1) ↔ J.lo<p+1 := by exact_mod_cast (Iff.rfl : J.lo<p+1↔J.lo<p+1)
      rw [← H,sub_lt_iff_lt_add]
    have hhi' : p<J.hi ↔ (p:ℝ)≤b := by
      have hh : p<J.hi ↔ p+1≤J.hi := by omega
      rw [hh]
      dsimp [b]
      have H : ((p:ℝ)+1≤(J.hi:ℝ)) ↔ p+1≤J.hi := by exact_mod_cast (Iff.rfl : p+1≤J.hi↔p+1≤J.hi)
      rw [← H,le_sub_iff_add_le]
    rw [hlo',hhi']
    by_cases hP : p.Prime
    · have hp : 0<(p:ℝ) := by exact_mod_cast hP.pos
      simp [hP,hp,not_le]
      tauto
    · simp [hP]
  rw [hJ]
  exact eq_sub_iff_add_eq.mpr (sum_sdiff hsub)

lemma pointwise_envelope_le {t x : ℝ} (ht : 1≤t) (hx : 1≤x) (hu : t≤2*x) :
    Real.sqrt t*(Real.log (2*t))^2≤8*Real.sqrt x*(Real.log (2*x))^2 := by
  have hx₀ : 0<x := by linarith
  have ht₀ : 0<t := by linarith
  have hs : Real.sqrt t≤2*Real.sqrt x := by
    have h := Real.sqrt_le_sqrt hu
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at h
    have h2 : Real.sqrt 2≤2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    exact h.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hlog : Real.log (2*t)≤2*Real.log (2*x) := by
    have H := Real.log_le_log (show 0<2*t by positivity) (show 2*t≤2*(2*x) by linarith)
    rw [Real.log_mul (x := 2) (y := 2*x) (by norm_num) (by positivity)] at H
    linarith only [H,Real.log_le_log (by norm_num : (0:ℝ)<2) (show 2≤2*x by linarith)]
  have hlog₀ : 0≤Real.log (2*t) := Real.log_nonneg (by linarith)
  have H := mul_le_mul hs (pow_le_pow_left₀ hlog₀ hlog 2) (sq_nonneg _) (show 0≤2*Real.sqrt x by positivity)
  nlinarith only [H]

lemma cell_mass_le_len_add_pointwise {A X : ℝ} (hX : 1≤X) (hA : 0≤A) (J : Cell)
    (ha : 1≤(J.lo:ℝ)-1) (hb : (J.hi:ℝ)-1≤2*X)
    (hp : ∀ t : ℝ, (J.lo:ℝ)-1≤t → |mass unitWeights 0 t - t| ≤ A*Real.sqrt t*(Real.log (2*t))^2) :
    J.mass unitWeights≤(J.len:ℝ)+16*A*Real.sqrt X*(Real.log (2*X))^2 := by
  let a : ℝ := (J.lo:ℝ)-1
  let b : ℝ := (J.hi:ℝ)-1
  have hJ : (J.lo:ℝ)≤J.hi := by exact_mod_cast J.lo_lt_hi.le
  have hab : a≤b := by dsimp [a,b]; linarith
  have hdelta : b-a=(J.len:ℝ) := by
    dsimp [a,b]
    rw [J.hi_eq,Nat.cast_add]
    ring
  have h1 := mul_le_mul_of_nonneg_left (pointwise_envelope_le ha hX (hab.trans hb)) hA
  have h2 := mul_le_mul_of_nonneg_left (pointwise_envelope_le (ha.trans hab) hX hb) hA
  have ha' := (abs_le.mp (hp a le_rfl)).1
  have hb' := (abs_le.mp (hp b hab)).2
  have hlo : 1≤J.lo := by exact_mod_cast (show (1:ℝ)≤J.lo by linarith)
  rw [cell_mass_eq_prefix_sub J hlo]
  change mass unitWeights 0 b-mass unitWeights 0 a≤_
  nlinarith only [hdelta,h1,h2,ha',hb']

lemma prefix_family_eq_one_cell_or_zero {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w)
    {x : ℝ} (hx : 1≤x) :
    mass w 0 x-mass unitWeights 0 x=0 ∨
      ∃ J∈S (bandLevel x), x∈J.span ∧ mass w 0 x-mass unitWeights 0 x=J.prefixErr w x := by
  let F := cellFamily S (prefixBands x)
  have hδ := prefix_mass_difference hw hx
  change mass w 0 x-mass unitWeights 0 x=∑ J∈F,J.prefixErr w x at hδ
  by_cases hF : ∃ J∈F,x∈J.span
  · obtain ⟨J,hJ,hxJ⟩ := hF
    obtain ⟨L,hL,hJL⟩ := mem_biUnion.mp hJ
    have hM : L=bandLevel x := by
      have hu := (mem_Icc.mp hL).2
      by_contra hn
      have hD : (2:ℝ)^L≤(bandBase (bandLevel x):ℝ) := by
        simp only [bandBase,Nat.cast_pow,Nat.cast_ofNat]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact (not_lt_of_ge (hD.trans (bandLevel_bounds hx).1)) (band_bounds_of_span ((hw.valid L).inside J hJL) hxJ).2
    subst L
    right
    refine ⟨J,hJL,hxJ,?_⟩
    rw [hδ,sum_eq_single_of_mem J hJ]
    intro K hK hne
    apply K.prefixErr_eq_zero_of_outside w (family_conserves hw _ K hK)
    exact fun hxK => Set.disjoint_left.mp (family_disjoint hw.valid _ hK hJ hne) hxK hxJ
  · left
    rw [hδ]
    exact sum_eq_zero (fun J hJ=>J.prefixErr_eq_zero_of_outside w (family_conserves hw _ J hJ) (fun hxJ=>hF ⟨J,hJ,hxJ⟩))

/-- The repaired pointwise estimate has the same prime-only `sqrt x log²(2x)` error. -/
theorem pointwise_of_compensation {c : ℝ} {S : ℕ→Finset Cell} {w : Weights} (hw : Compensation c S w)
    (hc : CellCount S) (hp : PointwiseInput unitWeights) : PointwiseInput w := by
  obtain ⟨A,hA,hp⟩ := hp
  obtain ⟨B,hB,hc⟩ := hc
  obtain ⟨T,hT⟩ := eventually_atTop.mp hp
  let M := Real.sqrt B + 17*A
  refine ⟨M,by dsimp [M]; positivity,?_⟩
  have hb := bandLevel_tendsto.eventually hc
  have ht := (bandBase_tendsto.comp bandLevel_tendsto).eventually_ge_atTop (max (T+1) 2)
  filter_upwards [hb,ht,eventually_ge_atTop (max T 2),eventually_ge_atTop (Real.exp 1)] with x hcx htx hX hExp
  have hX₂ : 2≤x := (le_max_right _ _).trans hX
  have hX₁ : 1≤x := by linarith
  have hbase := hT x ((le_max_left _ _).trans hX)
  rcases prefix_family_eq_one_cell_or_zero hw hX₁ with h₀|⟨J,hJ,hspan,hδ⟩
  · have he : mass w 0 x=mass unitWeights 0 x := sub_eq_zero.mp h₀
    rw [he]
    refine hbase.trans ?_
    gcongr
    dsimp [M]
    linarith [Real.sqrt_nonneg B]
  · let L := bandLevel x
    let N : ℝ := bandBase L
    have hL : 0<L := band_level_pos _
    have hxN : N≤x := (bandLevel_bounds hX₁).1
    have hN₂ : 2≤N := (le_max_right _ _).trans htx
    have hN₀ : 0≤N := by linarith
    have hcell := (hw.valid L).inside J hJ
    have hlo : N≤(J.lo:ℝ) := by dsimp [N]; exact_mod_cast hcell.2.1
    have hhi₀ : (J.hi:ℝ)≤(2:ℝ)^L := by exact_mod_cast hcell.2.2
    have hhi : (J.hi:ℝ)-1≤2*x := by
      rw [← bandBase_cast_twice hL] at hhi₀
      change (J.hi:ℝ)≤2*N at hhi₀
      linarith
    have hTN : T+1≤N := (le_max_left (T+1) 2).trans htx
    have hT' : T≤(J.lo:ℝ)-1 := by linarith only [hTN,hlo]
    have hm := cell_mass_le_len_add_pointwise hX₁ hA J (by linarith) hhi (fun t ht=>hT t (hT'.trans ht))
    have hlen := member_len_sq_le_of_count hcx hJ
    change (J.len:ℝ)^2≤B*N*(Real.log N)^2 at hlen
    have hs : (J.len:ℝ)≤Real.sqrt B*Real.sqrt x*(Real.log (2*x))^2 := by
      have hl : 0≤Real.log N := Real.log_nonneg (by linarith)
      have hE : 1≤Real.log (2*x) := by
        have h := Real.log_le_log (Real.exp_pos 1) (show Real.exp 1≤2*x by linarith)
        simpa using h
      have hLog : Real.log N≤(Real.log (2*x))^2 := by
        have hh := Real.log_le_log (show 0<N by linarith) (show N≤2*x by linarith)
        nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hE) (show 0≤Real.log (2*x) by linarith)]
      have hs' := pow_le_pow_left₀ hl hLog 2
      have hr : (Real.sqrt B*Real.sqrt x*(Real.log (2*x))^2)^2=B*x*((Real.log (2*x))^2)^2 := by
        rw [mul_pow,mul_pow,Real.sq_sqrt hB,Real.sq_sqrt (by linarith)]
      apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by positivity) (n := 2)
      rw [hr]
      exact hlen.trans (mul_le_mul (mul_le_mul_of_nonneg_left hxN hB) hs' (sq_nonneg _) (by positivity))
    have ha := J.abs_prefixErr_le hw.bounded x
    have he := (abs_add_le (mass w 0 x-mass unitWeights 0 x) (mass unitWeights 0 x-x)).trans
      (add_le_add (hδ.symm ▸ ha) hbase)
    have hE : mass w 0 x-mass unitWeights 0 x+(mass unitWeights 0 x-x)=mass w 0 x-x := by ring
    rw [hE] at he
    dsimp [M]
    nlinarith only [he,hm,hs]

end
end Erdos10.WeightedBarrier
