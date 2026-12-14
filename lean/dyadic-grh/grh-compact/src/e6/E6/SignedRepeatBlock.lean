import E6.SignedCompactFreeze
import E6.Actual

/-! # The local contraction of the repeated signed block on doubling orbits -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Variance Erdos10.Uncond
open scoped Topology Classical
noncomputable section

def repeatQ (z : ℂ) : ℂ := z^8*(2*z-1)

def repeatWitness (m r : ℕ) (z : ℂ) : ℂ := z^(1+r)*(repeatQ z)^m

lemma repeatWitness_one (m r : ℕ) : repeatWitness m r 1=1 := by norm_num [repeatWitness,repeatQ]

lemma complex_dist_sq (u z : ℂ) :
    ‖u-z‖^2=‖u‖^2+‖z‖^2-2*(u.re*z.re+u.im*z.im) := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- For a finite, nonempty orbit of unit phases whose successor squares the phase,
its mean lies in the disk-cap `Re z ≥ 2|z|²−1`. -/
lemma orbit_real_ge {ι : Type*} [Fintype ι] [Nonempty ι] (e : ι ≃ ι) (u : ι→ℂ) (z : ℂ)
    (hu : ∀ i, ‖u i‖=1) (he : ∀ i, u (e i) = (u i)^2)
    (hz : (∑ i, u i)=((Fintype.card ι:ℕ):ℂ)*z) : 2*‖z‖^2-1≤z.re := by
  let N : ℝ := Fintype.card ι
  have hN : 0<N := by
    change 0<(Fintype.card ι:ℝ)
    exact_mod_cast (Fintype.card_pos : 0<Fintype.card ι)
  have hRe : (∑ i, (u i).re)=N*z.re := by
    have h := congrArg Complex.re hz
    simpa [N, Complex.add_re,Complex.mul_re, Complex.re_sum] using h
  have hIm : (∑ i, (u i).im)=N*z.im := by
    have h := congrArg Complex.im hz
    simpa [N, Complex.add_im,Complex.mul_im, Complex.im_sum] using h
  have hD : (∑ i, ‖u i-z‖^2)=N*(1-‖z‖^2) := by
    simp_rw [complex_dist_sq, hu, one_pow]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, card_univ, ← Finset.mul_sum,
      Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hRe, hIm]
    change N*(1+‖z‖^2)-2*(N*z.re*z.re+N*z.im*z.im)=_
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    ring
  have heq (i : ι) : ‖u (e i)-u i‖^2=2*(1-(u i).re) := by
    rw [he,show (u i)^2-u i=u i*(u i-1) by ring,norm_mul,hu,one_mul,complex_dist_sq,hu]
    norm_num
    ring
  have hpair (i : ι) : ‖u (e i)-u i‖^2≤2*‖u (e i)-z‖^2+2*‖u i-z‖^2 := by
    have h := norm_sub_le (u (e i)-z) (u i-z)
    rw [sub_sub_sub_cancel_right] at h
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    nlinarith only [h',sq_nonneg (‖u (e i)-z‖-‖u i-z‖)]
  have hleft : (∑ i, ‖u (e i)-u i‖^2)=2*N*(1-z.re) := by
    simp_rw [heq]
    rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,card_univ,hRe]
    change 2*(N*1-N*z.re)=_
    ring
  have hright : (∑ i, (2*‖u (e i)-z‖^2+2*‖u i-z‖^2))=4*N*(1-‖z‖^2) := by
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    rw [e.sum_comp (fun i=>‖u i-z‖^2),hD]
    ring
  have h := sum_le_sum (s := (univ : Finset ι)) (fun i _ => hpair i)
  rw [hleft,hright] at h
  apply le_of_mul_le_mul_left _ hN
  nlinarith only [h]

lemma repeatQ_sq_le {z : ℂ} (hz : ‖z‖≤1) (hRe : 2*‖z‖^2-1≤z.re) :
    ‖repeatQ z‖^2≤‖z‖^8 := by
  let w := ‖z‖^2
  have hw : 0≤w := sq_nonneg _
  have hw' : w≤1 := pow_le_one₀ (norm_nonneg _) hz
  have hlin : ‖2*z-1‖^2≤5-4*w := by
    rw [complex_dist_sq,norm_mul,show ‖(2:ℂ)‖=(2:ℝ) by norm_num,mul_pow]
    simp only [Complex.mul_re,Complex.mul_im,Complex.one_re,Complex.one_im,
      show (2:ℂ).re=2 by norm_num, show (2:ℂ).im=0 by norm_num]
    change 2^2*‖z‖^2+‖(1:ℂ)‖^2-2*((2*z.re-0*z.im)*1+(2*z.im+0*z.re)*0)≤_
    rw [norm_one]
    nlinarith only [hRe]
  have hpoly : w^4*(5-4*w)≤1 := by
    have hh : 0≤(1-w)^2*(1+2*w+3*w^2+4*w^3) := by positivity
    nlinarith only [hh]
  unfold repeatQ
  rw [norm_mul,mul_pow,norm_pow,← pow_mul,show (8*2:ℕ)=2*8 by decide,pow_mul]
  change w^8*‖2*z-1‖^2≤‖z‖^8
  calc
    _ ≤ w^8*(5-4*w) := mul_le_mul_of_nonneg_left hlin (by positivity)
    _ ≤ w^4 := by nlinarith only [mul_le_mul_of_nonneg_left hpoly (show 0≤w^4 by positivity)]
    _ = _ := by unfold w; rw [← pow_mul]

lemma repeatWitness_local {z : ℂ} (hz : ‖z‖≤1) (hRe : 2*‖z‖^2-1≤z.re) (m r : ℕ) :
    ‖repeatWitness m r z‖^2 ≤ ‖z‖^(2*(1+r+4*m)) := by
  unfold repeatWitness
  rw [norm_mul,mul_pow,norm_pow,norm_pow,← pow_mul (‖z‖),pow_right_comm (‖repeatQ z‖),
    show (2*(1+r+4*m))= (1+r)*2+8*m by omega,pow_add,pow_mul (‖z‖) 8]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) (repeatQ_sq_le hz hRe) m) (by positivity)

lemma repeatWitness_minor {z : ℂ} {R b : ℝ} (hR : ‖z‖≤R) (hQ : ‖repeatQ z‖^2≤b^9) (m r : ℕ) :
    ‖repeatWitness m r z‖^2 ≤ (R^(2*r)*(b^9)^m)*‖z‖^2 := by
  unfold repeatWitness
  rw [norm_mul,mul_pow,norm_pow,norm_pow,← pow_mul (‖z‖),pow_right_comm (‖repeatQ z‖),
    show (1+r)*2=2+2*r by omega,pow_add]
  calc
    _ ≤ (‖z‖^2*R^(2*r))*(b^9)^m := mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hR _) (sq_nonneg _))
      (pow_le_pow_left₀ (sq_nonneg _) hQ _) (by positivity) (by have := (norm_nonneg z).trans hR; positivity)
    _ = _ := by ring

end
end Erdos10.Explicit.Signed
