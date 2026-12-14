import E8.HighGrid
import E8.LowBlock
import E8.Romanoff

/-! # Paper-scale versions of Lemmas 6.3 and 6.4 -/
namespace E8
open Set Finset MeasureTheory

/-- No inputs beyond elementary binary arithmetic are needed to select the blocks. -/
theorem highGrid_log (β : ℝ) (L q d v : ℕ) (hL : 1400 ≤ L) (hq : 0 < q)
    (he : q = d*2^v) (hd : 1 < d) (ho : Odd d) (hsize : q ≤ 2^(L/2)) :
    (((range q).filter (fun a : ℕ => 1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖)).card : ℝ) / q ≤
      4*(d:ℝ)^(-1+binaryEntropy (4/175)) := by
  let B := Nat.log 2 d
  let J := (L-v)/B
  have hB : 0 < B := Nat.log_pos (by decide) (by omega)
  have hBd : 2^B ≤ d := Nat.pow_log_le_self _ (by omega)
  have hdB : d ≤ 2^(B+1) := (Nat.lt_pow_succ_log_self (by decide : 1<(2:ℕ)) d).le
  have hsmall : v+B ≤ L/2 := by
    have hh : (2:ℕ)^(v+B) ≤ 2^(L/2) := by
      rw [pow_add]
      exact (Nat.mul_le_mul_left (2^v) hBd).trans (by simpa [he,mul_comm] using hsize)
    by_contra! hlt
    exact (not_lt_of_ge hh) (Nat.pow_lt_pow_right (by decide) hlt)
  have hsum : v + J*B ≤ L := by
    have h : J*B ≤ L-v := Nat.div_mul_le_self (L-v) B
    omega
  have hprod : L ≤ 2*J*B := by
    have hrem := Nat.mod_lt (L-v) hB
    have h := Nat.mod_add_div (L-v) B
    change _ + B * J = _ at h
    rw [mul_comm B J] at h
    rw [mul_assoc]
    omega
  have hJ : 0 < J := by
    by_contra! h
    have hzero : J=0 := Nat.eq_zero_of_le_zero h
    rw [hzero,mul_zero,zero_mul] at hprod
    omega
  exact highGrid_card β L q d v v B J hL hq he hd ho (by omega) hB hBd hdB hJ hsum hprod

/-- Lemma 6.4, with its high-set fraction now provided by Lemma 6.3(ii),
including the case of a pure power-of-two denominator. -/
theorem lowBlock_highGrid (Y P β : ℝ) (L H q d v : ℕ)
    (hL : 1400 ≤ L) (hH : 0<H) (hq : 2<q) (he : q=d*2^v) (hd : 0<d) (ho : Odd d)
    (hsize : q ≤ 2^(L/2)) (hY : 0<Y) (hP : 0≤P) (hY8 : 8*P≤Y)
    (hβ : |β| ≤ 2*P/((q:ℝ)*Y)) :
    let R := (range q).filter (fun a : ℕ => Nat.Coprime a q ∧
      1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖)
    (∑ a ∈ R, ‖LowBlock.Q₀ H ((a:ℝ)/q+β)‖^2) / (q:ℝ) ≤
      Real.sqrt 12 * (H:ℝ)^(-(1/4:ℝ)) * (d:ℝ)^(-(1-binaryEntropy (4/175))/2) := by
  classical
  intro R
  have hqR : 0 < (q:ℝ) := by positivity
  have hb : |β| ≤ 1/(4*(q:ℝ)) := by
    refine hβ.trans ((div_le_div_iff₀ (by positivity) (by positivity)).2 ?_)
    nlinarith [mul_le_mul_of_nonneg_right hY8 hqR.le]
  have hsub : R ⊆ range q := filter_subset _ _
  have hr : ∀ a ∈ R, Nat.Coprime a q := fun a ha => (mem_filter.mp ha).2.1
  rw [show (12:ℝ)=3*4 by norm_num]
  apply LowBlock.lowBlock_bound hH hq hb hd (by norm_num) R hsub hr
  by_cases hd1 : d=1
  · rw [hd1]
    push_cast
    rw [Real.one_rpow,mul_one]
    have hcard : (R.card:ℝ) ≤ q := by exact_mod_cast (Finset.card_le_card hsub).trans_eq (card_range _)
    apply (div_le_iff₀ hqR).mpr
    linarith
  · have h₁ := highGrid_log β L q d v hL (by omega) he (by omega) ho hsize
    rw [show -(1-binaryEntropy (4/175)) = -1+binaryEntropy (4/175) by ring]
    have hs : R ⊆ (range q).filter (fun a : ℕ => 1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖) :=
      fun a ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
    have hc : (R.card:ℝ) ≤ (((range q).filter (fun a : ℕ =>
      1-digitEta ≤ ‖lacunary ((a:ℝ)/q+β) L‖)).card:ℝ) := by
      exact_mod_cast Finset.card_le_card hs
    exact (div_le_div_of_nonneg_right hc hqR.le).trans h₁

/-- Lemma 6.3(i) at the specified scale; the two powers of two are the
floor inequalities for `L = ⌊log₂(Y/(16h))⌋`. -/
theorem highSet_volume_scale (Y : ℝ) (h L : ℕ) (hL : 1400≤L)
    (hY : 0<Y) (hh : 0<h) (hlower : Y/(32*(h:ℝ)) ≤ (2:ℝ)^L) (hupper : (2:ℝ)^L ≤ Y) :
    volume {α : ℝ | α ∈ Set.Ico 0 1 ∧ 1-digitEta ≤ ‖lacunary α L‖} ≤
      ENNReal.ofReal (64*(h:ℝ)*Y^(-1+(9/175:ℝ))) := by
  refine (highSet_volume L hL).trans (ENNReal.ofReal_le_ofReal ?_)
  have hhR : 0<(h:ℝ) := by exact_mod_cast hh
  have hrec : (1/(2:ℝ)^L) ≤ (32*(h:ℝ))/Y := by
    simpa [one_div_div] using
      (one_div_le_one_div_of_le (show 0<Y/(32*(h:ℝ)) by positivity) hlower)
  have hp : (2:ℝ)^((9/175:ℝ)*L) ≤ Y^(9/175:ℝ) := by
    rw [mul_comm,Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2)]
    exact Real.rpow_le_rpow (by positivity) hupper (by norm_num)
  rw [Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_neg (by norm_num : (0:ℝ)≤2),
    Real.rpow_natCast,Real.rpow_add hY,Real.rpow_neg_one]
  calc
    _ ≤ 2*((32*(h:ℝ))/Y*Y^(9/175:ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact mul_le_mul (by simpa [one_div] using hrec) hp (by positivity) (by positivity)
    _ = _ := by ring

/-- The exact paper length makes all the finite digit bounds applicable once the
logarithmic budget is in the large-block regime. -/
theorem paper_digit_parameters (Y : ℝ) (h : ℕ) (hY : 3≤Y) (hh : 0<h)
    (hsmall : (16*(h:ℝ))^2 ≤ Y) (hlog : 4000 ≤ Real.log Y) :
    let L := Romanoff.paperLength Y h
    1400≤L ∧ Y/(32*(h:ℝ)) ≤ (2:ℝ)^L ∧ (2:ℝ)^L ≤ Y ∧
      (∀ q : ℕ, 0<q → (q:ℝ)≤Y^(3/50:ℝ) → q≤2^(L/2)) := by
  intro L
  let R : ℝ := Y/(16*(h:ℝ))
  have hY' : 0<Y := by linarith
  have hh' : 0<(h:ℝ) := by exact_mod_cast hh
  have hh₁ : (1:ℝ)≤h := by exact_mod_cast hh
  have hd : 0<16*(h:ℝ) := by positivity
  have hR : 0<R := by dsimp [R]; positivity
  have hRY : R ≤ Y := by
    dsimp [R]
    apply (div_le_iff₀ hd).2
    nlinarith [mul_nonneg hY'.le (show 0≤(h:ℝ)-1 by linarith)]
  have hRlarge : Y ≤ R^2 := by
    dsimp [R]
    rw [div_pow]
    apply (le_div_iff₀ (by positivity : 0<(16*(h:ℝ))^2)).2
    simpa only [pow_two Y] using mul_le_mul_of_nonneg_left hsmall hY'.le
  have hlg : Real.log Y ≤ 2*Real.log R := by
    have hh := Real.log_le_log hY' hRlarge
    simpa only [Real.log_pow,Nat.cast_ofNat] using hh
  have hcentral : (1:ℝ) ≤ R := by
    by_contra! h
    have hw := Real.log_nonpos hR.le h.le
    linarith
  have hlog2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    have h : Real.log (2:ℝ) ≤ (2:ℝ)-1 := Real.log_le_sub_one_of_pos (by norm_num)
    norm_num at h
    exact h
  have hdef : L = ⌊Real.log R / Real.log 2⌋₊ := rfl
  have hfloor : (L:ℝ) ≤ Real.log R/Real.log 2 := hdef ▸ Nat.floor_le
    (div_nonneg (Real.log_nonneg hcentral) hlog2.le)
  have hfloor' : Real.log R/Real.log 2 < (L:ℝ)+1 := hdef ▸ Nat.lt_floor_add_one _
  have hL1 := (le_div_iff₀ hlog2).1 hfloor
  have hL2 := (div_lt_iff₀ hlog2).1 hfloor'
  have hLr : (1400:ℝ)≤L := by
    have wh := mul_le_mul_of_nonneg_left hlog2' (show 0 ≤ (L:ℝ)+1 by positivity)
    linarith
  have hLb : 1400≤L := by exact_mod_cast hLr
  have hUpper : (2:ℝ)^L ≤ R := by
    apply (Real.log_le_log_iff (by positivity) hR).1
    rwa [Real.log_pow]
  have hLower : R ≤ 2*(2:ℝ)^L := by
    have hs := Real.log_lt_log_iff hR (by positivity : 0< (2:ℝ)*2^L)
    apply le_of_lt (hs.1 ?_)
    rw [Real.log_mul (by norm_num : (2:ℝ)≠0) (by positivity),Real.log_pow]
    linarith
  refine ⟨hLb,?_,hUpper.trans hRY,?_⟩
  · dsimp [R] at hLower
    have he : Y/(32*(h:ℝ)) = Y/(16*(h:ℝ))/2 := by ring
    rw [he]
    linarith
  · intro q hq hqY
    have hq' : 0<(q:ℝ) := by exact_mod_cast hq
    have hqlog := Real.log_le_log hq' hqY
    rw [Real.log_rpow hY'] at hqlog
    have hhalf : (L:ℝ)-1 ≤ 2*((L/2:ℕ):ℝ) := by
      have h : L ≤ 2*(L/2)+1 := by omega
      have h' : (L:ℝ) ≤ 2*((L/2:ℕ):ℝ)+1 := by exact_mod_cast h
      linarith
    have hstep : (3/50:ℝ)*(2*((L:ℝ)+1)) ≤ ((L/2:ℕ):ℝ) := by linarith
    have hscaled := mul_le_mul_of_nonneg_right hstep hlog2.le
    have hu : (q:ℝ)≤(2:ℝ)^(L/2) := by
      apply (Real.log_le_log_iff hq' (by positivity)).1
      rw [Real.log_pow]
      have hz : Real.log Y ≤ 2*((L:ℝ)+1)*Real.log 2 := by linarith
      linarith [mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ)≤3/50)]
    exact_mod_cast hu

end E8
