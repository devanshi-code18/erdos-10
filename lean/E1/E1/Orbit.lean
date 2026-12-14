module
public import Mathlib
@[expose] public section

namespace Erdos10.E1

/-- Numerator of the distance to zero on the real circle for a reduced residue. -/
def circleDist (N : ℕ) (x : ZMod N) : ℕ := min x.val (N - x.val)

lemma min_dist_double {N x : ℕ} (hx : x < N) (hs : 4 * min x (N-x) < N) :
    min ((2*x)%N) (N-(2*x)%N) = 2 * min x (N-x) := by
  have hm : 2*x < 2*N := by omega
  by_cases hl : x ≤ N-x
  · rw [min_eq_left hl] at hs ⊢
    rw [Nat.mod_eq_of_lt (show 2*x<N by omega), min_eq_left (by omega)]
  · rw [min_eq_right (by omega : N-x≤x)] at hs ⊢
    rw [Nat.mod_eq_sub_mod (show N≤2*x by omega), Nat.mod_eq_of_lt (show 2*x-N<N by omega), min_eq_right (by omega)]
    omega

/-- The distance assertion of EFFECTIVITY Lemma 2.1. It holds for any positive
period of the nonzero doubling orbit, not just its least period. -/
theorem doubling_orbit_hits_quarter {N T : ℕ} [NeZero N] (hT : 0<T) {x : ZMod N}
    (hx : x ≠ 0) (hper : (2:ZMod N)^T*x = x) :
    ∃ j<T, N ≤ 4 * circleDist N ((2:ZMod N)^j*x) := by
  have hN : 0 < N := NeZero.pos N
  by_contra! h
  let y (j : ℕ) := (2:ZMod N)^j*x
  have hstep {j : ℕ} (hj : j<T) : circleDist N (y (j+1)) = 2 * circleDist N (y j) := by
    have hsame : y (j+1) = 2*y j := by simp [y,pow_succ']; ring
    have hmul : (y (j+1)).val = (2*(y j).val)%N := by
      rw [hsame,ZMod.val_mul,← Nat.cast_two,ZMod.val_natCast,Nat.mod_mul_mod]
    simp only [circleDist,hmul]
    exact min_dist_double (ZMod.val_lt _) (h j hj)
  have hh (j) : j ≤ T → circleDist N (y j) = 2^j * circleDist N x := by
    induction j with
    | zero => intro _; simp [y]
    | succ j ih =>
        intro hj
        rw [hstep (by omega), ih (by omega),pow_succ']
        ring
  have hd : 0 < circleDist N x := by
    have hn : x.val ≠ 0 := fun he => hx ((ZMod.val_eq_zero _).mp he)
    have hlt := ZMod.val_lt x
    unfold circleDist
    omega
  have hdt := hh T le_rfl
  change circleDist N ((2:ZMod N)^T*x) = _ at hdt
  rw [hper] at hdt
  have htwo : 1<2^T := one_lt_pow₀ (by decide) hT.ne'
  exact (ne_of_lt (by simpa using (Nat.mul_lt_mul_of_pos_right htwo hd))) hdt

/-- Odd-modulus version; `orderOf` is the exact multiplicative order appearing in the paper. -/
theorem odd_doubling_orbit_hits_quarter {N : ℕ} (hN : Odd N) {x : ZMod N} (hx : x ≠ 0) :
    ∃ j<orderOf (2:ZMod N), N ≤ 4 * circleDist N ((2:ZMod N)^j*x) := by
  let _ : NeZero N := ⟨by obtain ⟨k,hk⟩ := hN; omega⟩
  have hu : IsUnit (2:ZMod N) := by
    rw [← Nat.cast_two, ZMod.isUnit_iff_coprime, Nat.prime_two.coprime_iff_not_dvd]
    obtain ⟨k,hk⟩ := hN
    omega
  obtain ⟨u,hu⟩ := hu
  have hp : 0 < orderOf (2:ZMod N) := by
    rw [← hu, orderOf_units]
    exact orderOf_pos u
  exact doubling_orbit_hits_quarter hp hx (by rw [pow_orderOf_eq_one,one_mul])

open scoped BigOperators Real

private lemma addChar_re_nonpos {N : ℕ} [NeZero N] (x : ZMod N) (hx : N ≤ 4*circleDist N x) :
    (ZMod.stdAddChar x).re ≤ 0 := by
  have hN : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have h₁ : N ≤ 4*x.val := hx.trans (Nat.mul_le_mul_left 4 (min_le_left _ _))
  have h₂ : N ≤ 4*(N-x.val) := hx.trans (Nat.mul_le_mul_left 4 (min_le_right _ _))
  have h₃ : (N:ℝ) ≤ 4*(x.val:ℝ) := by exact_mod_cast h₁
  have hv := ZMod.val_lt x
  have h₄ : 4*(x.val:ℝ) ≤ 3*N := by exact_mod_cast (show 4*x.val ≤ 3*N by omega)
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_eq_circleExp, Circle.coe_exp, Complex.exp_re]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, sub_zero, Real.exp_zero, one_mul,
    Complex.mul_im, mul_one, add_zero]
  apply Real.cos_nonpos_of_pi_div_two_le_of_le
  · have h := (le_div_iff₀ hN).mpr (show (1/4:ℝ)*N ≤ x.val by linarith only [h₃])
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2*π by positivity)]
  · have h := (div_le_iff₀ hN).mpr (show (x.val:ℝ) ≤ (3/4:ℝ)*N by linarith only [h₄])
    linarith only [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 2*π by positivity)]

private lemma unit_plus_square_le (a : ℂ) (hna : ‖a‖=1) (hra : a.re≤0) : ‖a+a^2‖ ≤ (3/2:ℝ) := by
  have hx : a+a^2 = a*(1+a) := by ring
  rw [hx,norm_mul,hna,one_mul]
  have hnorm : a.re^2+a.im^2=1 := by
    have h := Complex.sq_norm a
    rw [hna,Complex.normSq_apply] at h
    nlinarith only [h]
  have hs := Complex.sq_norm (1+a)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im,zero_add] at hs
  have hsq : ‖(1:ℂ)+a‖^2 ≤ 2 := by nlinarith only [hnorm,hra,hs]
  by_contra! h
  have hbad := mul_lt_mul_of_pos_right h (show 0 < ‖(1:ℂ)+a‖ by linarith)
  nlinarith only [hbad,hsq,h]

private lemma norm_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) : ‖ZMod.stdAddChar x‖=1 := by
  rw [ZMod.stdAddChar_apply]
  exact (ZMod.toCircle x).norm_coe

/-- Fourier assertion in EFFECTIVITY Lemma 2.1, with the stronger loss `1/(2T)`.
The pair of terms at consecutive phases has norm at most `3/2`, so the bound
uses the triangle inequality directly and does not choose a rotation. -/
theorem doubling_fourier_strong {N T : ℕ} [NeZero N] (hT : 0<T) {x : ZMod N}
    (hx : x ≠ 0) (hper : (2:ZMod N)^T*x = x) :
    ‖(∑ j ∈ Finset.range T, ZMod.stdAddChar ((2:ZMod N)^j*x))/(T:ℂ)‖ ≤ 1-(1/2:ℝ)/T := by
  classical
  let y (j : ℕ) := (2:ZMod N)^j*x
  let f (j : ℕ) : ℂ := ZMod.stdAddChar (y j)
  obtain ⟨j,hj,hDist⟩ := doubling_orbit_hits_quarter hT hx hper
  let l := if j+1<T then j+1 else 0
  have hl : l<T := by dsimp [l]; split <;> omega
  have hnext : y l = y j+y j := by
    have hs : y (j+1) = y j+y j := by simp only [y,pow_succ']; ring
    by_cases h : j+1<T
    · simpa [l,h] using hs
    · have ht : j+1=T := by omega
      rw [ht] at hs
      simpa [l,h,y,hper] using hs
  have hne : l≠j := by
    intro h
    have hh : y j=0 := by rw [h] at hnext; exact add_left_cancel (a := y j) (by rw [add_zero]; exact hnext.symm)
    simp [y,hh,circleDist] at hDist
    exact (NeZero.ne N) hDist
  have hf (i : ℕ) : ‖f i‖=1 := norm_stdAddChar _
  have hsq : f l=(f j)^2 := by
    change ZMod.stdAddChar (y l) = _
    rw [hnext, AddChar.map_add_eq_mul,pow_two]
  have hjl : j ∈ Finset.range T := Finset.mem_range.mpr hj
  have hll : l ∈ (Finset.range T).erase j := Finset.mem_erase.mpr ⟨hne,Finset.mem_range.mpr hl⟩
  let rest := ((Finset.range T).erase j).erase l
  have hcard : rest.card = T-2 := by
    simp [rest,Finset.card_erase_of_mem hll,Finset.card_erase_of_mem hjl,Nat.sub_sub]
  have hrest : ‖∑ i∈rest,f i‖ ≤ (T-2:ℕ) := by
    refine (norm_sum_le _ _).trans ?_
    simp [hf,hcard]
  have hpair : ‖f l+f j‖ ≤ (3/2:ℝ) := by
    rw [hsq,add_comm]
    exact unit_plus_square_le _ (hf j) (addChar_re_nonpos _ hDist)
  have hsum : (∑ i∈Finset.range T,f i) = (∑ i∈rest,f i)+(f l+f j) := by
    unfold rest
    rw [← add_assoc,Finset.sum_erase_add _ _ hll,Finset.sum_erase_add _ _ hjl]
  have htwo : 2≤T := by omega
  have hnorm : ‖∑ i∈Finset.range T,f i‖ ≤ (T:ℝ)-1/2 := by
    rw [hsum]
    have h := (norm_add_le _ _).trans (add_le_add hrest hpair)
    rw [Nat.cast_sub htwo] at h
    linarith only [h]
  change ‖(∑ j∈Finset.range T,f j)/(T:ℂ)‖ ≤ _
  rw [norm_div,Complex.norm_natCast]
  have ht : 0<(T:ℝ) := by exact_mod_cast hT
  apply (div_le_iff₀ ht).mpr
  have he : (1-(1/2:ℝ)/(T:ℝ))*(T:ℝ) = (T:ℝ)-1/2 := by field_simp
  rwa [he]

/-- Paper Lemma `lem:fixed-orbit`: the distance and `0.2928/T` Fourier gap for
any nonzero residue modulo odd `N`, at the exact order of two. -/
theorem fixed_orbit {N : ℕ} [NeZero N] (hN : Odd N) {x : ZMod N} (hx : x ≠ 0) :
    let T := orderOf (2:ZMod N)
    (∃ j<T, N ≤ 4 * circleDist N ((2:ZMod N)^j*x)) ∧
      ‖(∑ j ∈ Finset.range T, ZMod.stdAddChar ((2:ZMod N)^j*x))/(T:ℂ)‖ ≤ 1-(2928/10000:ℝ)/T := by
  dsimp only
  have hhit := odd_doubling_orbit_hits_quarter hN hx
  obtain ⟨j,hj,_⟩ := hhit
  have hpos : 0 < orderOf (2:ZMod N) := Nat.zero_lt_of_lt hj
  refine ⟨⟨j,hj,by assumption⟩,(doubling_fourier_strong hpos hx (by rw [pow_orderOf_eq_one,one_mul])).trans ?_⟩
  exact sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num : (2928/10000:ℝ) ≤ 1/2) (by positivity)) _

end Erdos10.E1
