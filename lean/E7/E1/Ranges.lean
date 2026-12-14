module
public import E1.Obstruction
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
noncomputable section
namespace Erdos10.E1

/-- Uniform divisor-moment estimate (E3), an explicit remaining arithmetic
obligation. G2 derives it from Mertens and the prime-power Euler product. -/
def HeadDivisorMoment : Prop := ∃ C : ℝ, 0≤C ∧ ∀ Y : ℕ, 8≤Y → ∀ a : ℝ, 0≤a →
  (∑ g∈(headPeriod Y).divisors, (g:ℝ)^((Real.log Y)⁻¹-1)*(a+Real.log g)) ≤
    C*(a+Real.log Y)*Real.log Y

lemma tailOrder_gcd_spec {Y q : ℕ} (hq : TailPrime Y q) :
    let g := Nat.gcd (ordTwo q) (headPeriod Y)
    ordTwo q = tailOrder Y q*g ∧ g∈(headPeriod Y).divisors ∧ (tailOrder Y q).Coprime (headPeriod Y/g) := by
  dsimp only
  rw [tailOrder_eq_div hq]
  refine ⟨(Nat.div_mul_cancel (Nat.gcd_dvd_left ..)).symm,?_,?_⟩
  · exact Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,Nat.lcmUpto_ne_zero _⟩
  · exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (ordTwo_pos hq.1 hq.2.1))

/-- Prime-power saturation forced by the head/tail split. -/
theorem head_prime_power_dvd_gcd {Y q p : ℕ} (hq : TailPrime Y q) (hp : p.Prime)
    (hs : p∣tailOrder Y q) : p^(Nat.log p Y) ∣ Nat.gcd (ordTwo q) (headPeriod Y) := by
  obtain ⟨_,hG,hC⟩ := tailOrder_gcd_spec hq
  let g := Nat.gcd (ordTwo q) (headPeriod Y)
  have hg : g∣headPeriod Y := Nat.dvd_of_mem_divisors hG
  have hg0 : g≠0 := (Nat.pos_of_dvd_of_pos hg (Nat.lcmUpto_pos Y)).ne'
  have hq0 : headPeriod Y/g ≠ 0 := by
    intro h
    have hh := Nat.div_mul_cancel hg
    rw [h,zero_mul] at hh
    exact Nat.lcmUpto_ne_zero Y hh.symm
  have hh : ¬p∣headPeriod Y/g := by
    intro h
    have hd := Nat.dvd_gcd hs h
    change (tailOrder Y q).Coprime (headPeriod Y/g) at hC
    rw [hC.gcd_eq_one] at hd
    exact hp.not_dvd_one hd
  have hF : (headPeriod Y/g).factorization p=0 := by
    have hD := mt (hp.dvd_iff_one_le_factorization hq0).mpr hh
    omega
  rw [hp.pow_dvd_iff_le_factorization hg0]
  rw [Nat.factorization_div hg] at hF
  change (headPeriod Y).factorization p-g.factorization p=0 at hF
  rw [Nat.factorization_lcmUpto _ hp] at hF
  omega

private def orderProduct (M τ : ℕ) : ℕ := ∏ s∈Finset.Icc 1 τ, (2^(M*s)-1)

private lemma orderProduct_pos (M τ : ℕ) (hM : 0<M) : 0<orderProduct M τ := by
  unfold orderProduct
  apply Finset.prod_pos
  intro s hs
  have hp : 0<M*s := Nat.mul_pos hM (Finset.mem_Icc.mp hs).1
  have hpow : 1<(2:ℕ)^(M*s) := one_lt_pow₀ (by decide) hp.ne'
  omega

private lemma orderProduct_log_le (M τ : ℕ) (hM : 0<M) :
    Real.log (orderProduct M τ) ≤ (M:ℝ)*(τ:ℝ)^2 := by
  have hlog : Real.log 2≤1 := by have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); norm_num at h; exact h
  unfold orderProduct
  rw [Nat.cast_prod, Real.log_prod]
  · calc
      _ ≤ ∑ _s∈Finset.Icc 1 τ,(M:ℝ)*(τ:ℝ) := by
        apply Finset.sum_le_sum
        intro s hs
        have hs' := Finset.mem_Icc.mp hs
        have hpow : 1 < (2:ℕ)^(M*s) := one_lt_pow₀ (by decide) (Nat.mul_pos hM hs'.1).ne'
        have hpos : 0 < (↑((2:ℕ)^(M*s)-1):ℝ) := by exact_mod_cast (show 0<(2:ℕ)^(M*s)-1 by omega)
        have h := Real.log_le_log hpos (show (↑((2:ℕ)^(M*s)-1):ℝ) ≤ (2:ℝ)^(M*s) by exact_mod_cast Nat.sub_le ((2:ℕ)^(M*s)) 1)
        rw [Real.log_pow,Nat.cast_mul] at h
        have hh := mul_le_mul_of_nonneg_left hlog (show 0≤(M:ℝ)*(s:ℝ) by positivity)
        exact h.trans ((hh.trans_eq (mul_one _)).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs'.2) (by positivity)))
      _ = _ := by simp [Nat.card_Icc,pow_two]; ring
  · intro s hs
    have hp : 1 < (2:ℕ)^(M*s) := one_lt_pow₀ (by decide) (Nat.mul_pos hM (Finset.mem_Icc.mp hs).1).ne'
    exact_mod_cast (show (2:ℕ)^(M*s)-1 ≠ 0 by omega)

/-- All short-order tail primes divide a single finite `orderProduct`. -/
theorem shortPrimeWeight_le_cumulative (hE2 : CumulativePrimeFactors) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y τ : ℕ, 8≤Y →
      shortPrimeWeight Y τ ≤ 3*(Real.log (Real.log ((Y:ℝ)+(headPeriod Y:ℝ)*(τ:ℝ)^2)/Real.log Y)+C) := by
  obtain ⟨C,hC,hE2⟩ := hE2
  refine ⟨C,hC,?_⟩
  intro Y τ hY
  let M := headPeriod Y
  let N := orderProduct M τ
  let Q := tailPrimesBelow Y τ
  have hMp := Nat.lcmUpto_pos Y
  have hNp : 0<N := orderProduct_pos M τ hMp
  have hY' : (8:ℝ)≤Y := by exact_mod_cast hY
  have hLog : 0<Real.log (Y:ℝ) := Real.log_pos (by linarith)
  have hA : (Y:ℝ) ≤ (Y:ℝ)+(M:ℝ)*(τ:ℝ)^2 := le_add_of_nonneg_right (by positivity)
  have hR : 1≤Real.log ((Y:ℝ)+(M:ℝ)*(τ:ℝ)^2)/Real.log Y :=
    (one_le_div hLog).mpr (Real.log_le_log (by positivity) hA)
  by_cases hN : 2≤N
  · have hsubset : Q ⊆ N.primeFactors.filter (fun q : ℕ => (Y:ℝ)<(q:ℝ)) := by
      intro q hq
      obtain ⟨hTail,ho⟩ := mem_tailPrimesBelow.mp hq
      have ho' := tailOrder_ge_two hTail
      have hd : q ∣ N := (tail_prime_dvd hTail).trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega,ho.le⟩))
      exact Finset.mem_filter.mpr ⟨hTail.1.mem_primeFactors hd hNp.ne',by exact_mod_cast tail_prime_gt_cutoff hTail⟩
    have hlog : Real.log ((Y:ℝ)+Real.log N) ≤ Real.log ((Y:ℝ)+(M:ℝ)*(τ:ℝ)^2) := by
      apply Real.log_le_log
      · have h : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hNp)
        linarith
      · exact add_le_add_right (orderProduct_log_le M τ hMp) _
    have hh : Real.log (Real.log ((Y:ℝ)+Real.log N)/Real.log Y) ≤
        Real.log (Real.log ((Y:ℝ)+(M:ℝ)*(τ:ℝ)^2)/Real.log Y) := by
      apply Real.log_le_log
      · have h : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hNp)
        exact div_pos (Real.log_pos (by linarith)) hLog
      · exact div_le_div_of_nonneg_right hlog hLog.le
    unfold shortPrimeWeight
    calc
      _ ≤ ∑ q∈Q,3/(q:ℝ) := Finset.sum_le_sum (fun q hq => primeWeight_le_three (mem_tailPrimesBelow.mp hq).1.2.1)
      _ = 3*(∑ q∈Q,(1:ℝ)/q) := by rw [Finset.mul_sum]; congr 1; funext q; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => by positivity)).trans
          ((hE2 N hN Y (by linarith)).trans (add_le_add_left hh C))
  · have hQ : Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
      obtain ⟨hTail,ho⟩ := mem_tailPrimesBelow.mp hq
      have ho' := tailOrder_ge_two hTail
      have hd : q ∣ N := (tail_prime_dvd hTail).trans (Finset.dvd_prod_of_mem _ (Finset.mem_Icc.mpr ⟨by omega,ho.le⟩))
      have hq := Nat.le_of_dvd hNp hd
      have hq' := hTail.2.1
      omega)
    change (∑ q∈Q,primeWeight q) ≤ _
    rw [hQ,Finset.sum_empty]
    exact mul_nonneg (by norm_num) (add_nonneg (Real.log_nonneg hR) hC)

/-- Range (iii) of G2's lemma: large reduced-order cutoffs. The head modulus
bound is Mathlib's Chebyshev estimate; the sole input is classical (E2). -/
theorem large_order_bound (hE2 : CumulativePrimeFactors) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y τ : ℕ, 8≤Y → (Y:ℝ) ≤ Real.log τ →
      Real.exp (shortPrimeWeight Y τ) ≤ C*(Real.log τ)^3 := by
  obtain ⟨C,hC,hB⟩ := shortPrimeWeight_le_cumulative hE2
  refine ⟨Real.exp (3*C)*9^3,by positivity,?_⟩
  intro Y τ hY hτ
  let M := headPeriod Y
  let L := Real.log Y
  have hY8 : (8:ℝ) ≤ Y := by exact_mod_cast hY
  have hY0 : (0:ℝ)<Y := by linarith
  have hτ1 : (1:ℝ)≤τ := by
    by_contra! h
    have h' : τ<1 := by exact_mod_cast h
    have h0 : τ=0 := by omega
    simp [h0] at hτ
    linarith
  have hτ0 : (0:ℝ)<τ := by linarith
  have hL : 1≤L := by
    have hp : Real.exp 1 < 8 := Real.exp_one_lt_d9.trans (by norm_num)
    have hh := Real.log_lt_log (Real.exp_pos 1) hp
    rw [Real.log_exp] at hh
    exact hh.le.trans (Real.log_le_log (by norm_num) hY8)
  have h6 : Real.log (M:ℝ) ≤ 6*(Y:ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self hY0.le
    rw [Chebyshev.psi_eq_log_lcmUpto] at h
    have h4 := Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    have hl : Real.log (4:ℝ) ≤ 2 := by
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
      norm_num at h4 ⊢
      linarith
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hY0.le)
  have hM : (M:ℝ) ≤ Real.exp (6*(Y:ℝ)) := by
    have hp : (0:ℝ)<M := by exact_mod_cast Nat.lcmUpto_pos Y
    rw [← Real.exp_log hp]
    exact Real.exp_le_exp.mpr h6
  have hYe : (Y:ℝ) ≤ Real.exp (6*(Y:ℝ)) := by linarith only [Real.add_one_le_exp (6*(Y:ℝ)),hY0]
  have hP : (Y:ℝ)+(M:ℝ)*(τ:ℝ)^2 ≤ 2*Real.exp (6*(Y:ℝ))*(τ:ℝ)^2 := by
    have hb := one_le_pow₀ hτ1 (n := 2)
    have ht := mul_le_mul_of_nonneg_left hb (Real.exp_pos (6*(Y:ℝ))).le
    have hh := mul_le_mul_of_nonneg_right hM (by positivity : 0≤(τ:ℝ)^2)
    linarith only [ht,hh,hYe]
  let R := Real.log ((Y:ℝ)+(M:ℝ)*(τ:ℝ)^2)/L
  have hLg : Real.log ((Y:ℝ)+(M:ℝ)*(τ:ℝ)^2) ≤ 9*Real.log τ := by
    have h := Real.log_le_log (by positivity : 0<(Y:ℝ)+(M:ℝ)*(τ:ℝ)^2) hP
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp,Real.log_pow] at h
    have hlog := Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
    norm_num at h hlog
    nlinarith only [h,hτ,hlog,hY8]
  have hR : 0<R := div_pos (Real.log_pos (by nlinarith only [hY8,show 0≤(M:ℝ)*(τ:ℝ)^2 by positivity])) (by linarith)
  have hr3 : R ≤ 9*Real.log τ := by
    apply (div_le_iff₀ (by linarith : 0<L)).mpr
    exact hLg.trans (by nlinarith only [mul_le_mul_of_nonneg_left hL (show 0≤9*Real.log τ by linarith)])
  have hExp := Real.exp_le_exp.mpr (hB Y τ hY)
  change Real.exp (shortPrimeWeight Y τ) ≤ Real.exp (3*(Real.log R+C)) at hExp
  calc
    _ ≤ _ := hExp
    _ = Real.exp (3*C)*R^3 := by
      rw [show 3*(Real.log R+C)=3*C+3*Real.log R by ring,Real.exp_add]
      congr 1
      exact_mod_cast (show Real.exp ((3:ℕ)*Real.log R) = R^3 by rw [Real.exp_nat_mul,Real.exp_log hR])
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hr3 3) (Real.exp_pos (3*C)).le
      convert h using 1; ring

def orderCost (s g : ℕ) : ℝ := 3/(s:ℝ)*((1+Real.log s+Real.log g)/(g:ℝ))

private lemma orderCost_nonneg {s g : ℕ} (hs : 0<s) (hg : 0<g) : 0≤orderCost s g := by
  have h₁ : 0≤Real.log s := Real.log_nonneg (by exact_mod_cast hs)
  have h₂ : 0≤Real.log g := Real.log_nonneg (by exact_mod_cast hg)
  unfold orderCost
  positivity

/-- Finite grouping by the exact pair `(t_q, gcd(d_q,M))`. -/
theorem tail_weight_pair_bound (Y : ℕ) (P : Finset ℕ) (F : Finset (ℕ×ℕ))
    (hTail : ∀ q∈P,TailPrime Y q)
    (hPair : ∀ q∈P, (tailOrder Y q, Nat.gcd (ordTwo q) (headPeriod Y))∈F)
    (hPos : ∀ z∈F, 0<z.1 ∧ 0<z.2) :
    ∑ q∈P, primeWeight q ≤ ∑ z∈F, orderCost z.1 z.2 := by
  classical
  let f q := (tailOrder Y q, Nat.gcd (ordTwo q) (headPeriod Y))
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) hPair]
  apply Finset.sum_le_sum
  intro z hz
  have hs := (hPos z hz).1
  have hg := (hPos z hz).2
  let Q := P.filter (fun q => f q=z)
  have hSub : Q⊆orderBucket (z.1*z.2) := by
    intro q hq
    obtain ⟨hP,hf⟩ := Finset.mem_filter.mp hq
    have ht := hTail q hP
    have hid := (tailOrder_gcd_spec ht).1
    have hEq : (f q).1*(f q).2=z.1*z.2 := congrArg (fun a : ℕ×ℕ => a.1*a.2) hf
    exact mem_orderBucket.mpr ⟨ht.1,ht.2.1,hid.trans hEq⟩
  have hsp : 0 < (z.1:ℝ) := by exact_mod_cast hs
  have hgp : 0 < (z.2:ℝ) := by exact_mod_cast hg
  change (∑ q∈Q,primeWeight q) ≤ _
  calc
    _ ≤ ∑ q∈Q,3/(q:ℝ) := Finset.sum_le_sum fun q hq => primeWeight_le_three (hTail q (Finset.mem_filter.mp hq).1).2.1
    _ = 3*(∑ q∈Q,(1:ℝ)/q) := by rw [Finset.mul_sum]; congr 1; funext q; ring
    _ ≤ 3*((1+Real.log (z.1*z.2:ℕ))/(z.1*z.2:ℕ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => by positivity)).trans
        (reciprocal_order_bound _ (Nat.mul_pos hs hg))
    _ = _ := by rw [orderCost,Nat.cast_mul,Real.log_mul hsp.ne' hgp.ne']; ring

private lemma log_ge_one_of_eight {Y : ℕ} (hY : 8≤Y) : 1≤Real.log Y := by
  have hp : Real.exp 1 < 8 := Real.exp_one_lt_d9.trans (by norm_num)
  have hh := Real.log_lt_log (Real.exp_pos 1) hp
  rw [Real.log_exp] at hh
  exact hh.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))

private lemma head_plain_from_moment (hMom : HeadDivisorMoment) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y : ℕ, 8≤Y → ∀ a : ℝ, 0≤a →
    (∑ g∈(headPeriod Y).divisors, (a+Real.log g)/(g:ℝ)) ≤ C*(a+Real.log Y)*Real.log Y := by
  obtain ⟨C,hC,h⟩ := hMom
  refine ⟨C,hC,?_⟩
  intro Y hY a ha
  refine le_trans ?_ (h Y hY a ha)
  apply Finset.sum_le_sum
  intro g hg
  have hp := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hg) (Nat.lcmUpto_pos Y)
  have h1 : (1:ℝ)≤g := by exact_mod_cast hp
  have hL := log_ge_one_of_eight hY
  rw [div_eq_mul_inv,mul_comm (a+Real.log g),←Real.rpow_neg_one]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le h1 (by
      have h : 0≤(Real.log (Y:ℝ))⁻¹ := by positivity
      linarith))
    (add_nonneg ha (Real.log_nonneg h1))

private lemma minFac_sum_bound (τ : ℕ) (hτ : 2≤τ) :
    ∑ s∈Finset.Icc 2 τ,(s.minFac:ℝ)/(s:ℝ) ≤ 18*(τ:ℝ) := by
  classical
  let I := Finset.Icc 2 τ
  let P := Nat.primesLE τ
  have hMap (s : ℕ) (hs : s∈I) : s.minFac∈P := by
    have hs' := Finset.mem_Icc.mp hs
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd (by omega) (Nat.minFac_dvd s)).trans hs'.2,
      Nat.minFac_prime (by omega)⟩
  change (∑ s∈I,(s.minFac:ℝ)/(s:ℝ)) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g := Nat.minFac) hMap]
  have hb (p : ℕ) (hp : p∈P) : ∑ s∈I.filter (fun s => s.minFac=p), (s.minFac:ℝ)/(s:ℝ) ≤ 1+Real.log (τ:ℝ) := by
    let S := I.filter (fun s => s.minFac=p)
    have hp2 := (Nat.prime_of_mem_primesLE hp).two_le
    have heq (s : ℕ) (hs : s∈S) : p*(s/p)=s := by
      rw [Nat.mul_div_cancel']
      simpa only [(Finset.mem_filter.mp hs).2] using Nat.minFac_dvd s
    have hInj : (S:Set ℕ).InjOn (fun s => s/p) := by
      intro a ha b hb he
      change a/p=b/p at he
      rw [← heq a ha,← heq b hb,he]
    have hImage : S.image (fun s => s/p) ⊆ Finset.Icc 1 τ := by
      intro b hb
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hb
      have hsr := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
      have hh := heq s hs
      apply Finset.mem_Icc.mpr
      constructor
      · by_contra! h; have hz : s/p=0 := Nat.le_zero.mp (Nat.le_of_lt_succ h); rw [hz,mul_zero] at hh; omega
      · exact (Nat.div_le_self _ _).trans hsr.2
    calc
      _ ≤ ∑ b∈Finset.Icc 1 τ,(1:ℝ)/b := by
        apply Finset.sum_le_sum_of_injOn (fun s => s/p) hInj hImage
        · intro s hs
          have hEq := heq s hs
          have hz : 0 < s/p := by
            by_contra! h; have hh := heq s hs; rw [Nat.le_zero.mp h,mul_zero] at hh
            have ht := (Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1).1
            omega
          have hCast : (s:ℝ)=(p:ℝ)*((s/p:ℕ):ℝ) := by exact_mod_cast hEq.symm
          rw [(Finset.mem_filter.mp hs).2,hCast]
          have h₁ : (p:ℝ)≠0 := by positivity
          have h₂ : ((s/p:ℕ):ℝ)≠0 := by positivity
          field_simp
          exact le_rfl
        · intro _ _ _; positivity
      _ = (harmonic τ:ℝ) := by
        rw [show harmonic τ=∑ s∈Finset.Icc 1 τ,(1:ℚ)/s by
          unfold harmonic
          have hsum (f : ℕ → ℚ) : (∑ j ∈ Finset.Icc 1 τ, f j) = ∑ j ∈ Finset.range τ, f (j+1) := by
            apply Finset.sum_bij (fun j _ => j-1)
            · intro j hj; simp only [Finset.mem_Icc,Finset.mem_range] at hj ⊢; omega
            · intro j hj k hk h; simp only [Finset.mem_Icc] at hj hk; omega
            · intro j hj; refine ⟨j+1, by simp only [Finset.mem_Icc,Finset.mem_range] at hj ⊢; omega, by omega⟩
            · intro j hj; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
          rw [hsum]
          simp [one_div]]
        push_cast; rfl
      _ ≤ _ := harmonic_le_one_add_log τ
  have hCount : (P.card:ℝ)*(1+Real.log (τ:ℝ)) ≤ 18*(τ:ℝ) := by
    have hτ' : (2:ℝ)≤τ := by exact_mod_cast hτ
    have hτ0 : 0 < (τ:ℝ) := by linarith
    have hL : 0 < Real.log (τ:ℝ) := Real.log_pos (by linarith)
    have hL2 : 1/2≤Real.log (τ:ℝ) := by
      have h := Real.log_le_sub_one_of_pos (show 0<(1/2:ℝ) by norm_num)
      rw [one_div,Real.log_inv] at h
      exact (show (1/2:ℝ)≤Real.log 2 by linarith).trans (Real.log_le_log (by norm_num) hτ')
    have h4 : Real.log 4≤2 := by
      have h := Real.log_le_sub_one_of_pos (show 0<(2:ℝ) by norm_num)
      rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num at h ⊢; linarith
    have hS := Real.log_le_rpow_div hτ0.le (show 0<(1/2:ℝ) by norm_num)
    rw [← Real.sqrt_eq_rpow] at hS
    have hsqrt : Real.sqrt (τ:ℝ)*Real.log (τ:ℝ) ≤ 2*(τ:ℝ) := by
      have h := mul_le_mul_of_nonneg_left hS (Real.sqrt_nonneg (τ:ℝ))
      nlinarith only [h,Real.sq_sqrt hτ0.le]
    have hh := Chebyshev.pi_le_log4_mul_div (show 1<(τ:ℝ) by linarith)
    rw [Nat.floor_natCast,← Nat.primesLE_card_eq_primeCounting,Real.log_sqrt hτ0.le] at hh
    change (P.card:ℝ)≤_ at hh
    have h₁ := mul_le_mul_of_nonneg_right hh hL.le
    have hDen : ((Real.log 4*(τ:ℝ))/(Real.log (τ:ℝ)/2))*Real.log (τ:ℝ) = 2*Real.log 4*(τ:ℝ) := by field_simp
    rw [add_mul,hDen] at h₁
    have h₄ := mul_le_mul_of_nonneg_right h4 (show 0≤2*(τ:ℝ) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hL2 (show 0≤(P.card:ℝ) by positivity)
    nlinarith only [h₁,hsqrt,h₄,h₂]
  refine (Finset.sum_le_sum (fun p hp => hb p hp)).trans ?_
  simpa only [Finset.sum_const,nsmul_eq_mul] using hCount

/-- The small-order range, including the saturation of the complete p-part of
`M` and the least-prime-factor Chebyshev sum. -/
theorem small_order_from_moment (hMom : HeadDivisorMoment) : SmallOrderEstimate := by
  obtain ⟨C,hC,hB⟩ := head_plain_from_moment hMom
  refine ⟨216*C,by positivity,?_⟩
  intro Y τ hY hτY
  let L := Real.log Y
  let M := headPeriod Y
  have hL : 1≤L := log_ge_one_of_eight hY
  have hY0 : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  by_cases hτ : 2≤τ
  swap
  · have hQ : tailPrimesBelow Y τ=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun q hq => by
      obtain ⟨hq,hq'⟩ := mem_tailPrimesBelow.mp hq
      have := tailOrder_ge_two hq
      omega
    rw [shortPrimeWeight,hQ,Finset.sum_empty]
    positivity
  let I := Finset.Icc 2 τ
  let p (s : ℕ) := s.minFac
  let P (s : ℕ) := (p s)^(Nat.log (p s) Y)
  let G (s : ℕ) := M.divisors.filter (fun g => P s∣g)
  have hp (s : ℕ) (hs : s∈I) : (p s).Prime := Nat.minFac_prime (by have := (Finset.mem_Icc.mp hs).1; omega)
  let F := I.biUnion (fun s => (G s).image (fun g => (s,g)))
  have hPair : ∀ q∈tailPrimesBelow Y τ, (tailOrder Y q,Nat.gcd (ordTwo q) M)∈F := by
    intro q hq
    obtain ⟨hT,ht⟩ := mem_tailPrimesBelow.mp hq
    let s := tailOrder Y q
    have hs : s∈I := Finset.mem_Icc.mpr ⟨tailOrder_ge_two hT,ht.le⟩
    let g := Nat.gcd (ordTwo q) M
    have hg : g∈G s := Finset.mem_filter.mpr ⟨(tailOrder_gcd_spec hT).2.1,
      head_prime_power_dvd_gcd hT (hp s hs) (Nat.minFac_dvd s)⟩
    exact Finset.mem_biUnion.mpr ⟨s,hs,Finset.mem_image.mpr ⟨g,hg,rfl⟩⟩
  have hPos : ∀ z∈F, 0<z.1 ∧ 0<z.2 := by
    intro z hz
    obtain ⟨s,hs,hg⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨g,hgg,rfl⟩ := Finset.mem_image.mp hg
    exact ⟨by have := (Finset.mem_Icc.mp hs).1; omega,
      Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hgg).1) (Nat.lcmUpto_pos Y)⟩
  have hF : ∑ z∈F, orderCost z.1 z.2 = ∑ s∈I, ∑ g∈G s,orderCost s g := by
    unfold F
    rw [Finset.sum_biUnion]
    · apply Finset.sum_congr rfl
      intro s hs
      exact Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)
    · intro s hs t ht hst
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨g',hg',heq⟩ := Finset.mem_image.mp hz'
      exact hst (congrArg Prod.fst heq).symm
  have hGroup (s : ℕ) (hs : s∈I) : (∑ g∈G s,orderCost s g) ≤
      (12*C*L^2/(Y:ℝ))*((p s:ℝ)/(s:ℝ)) := by
    let P' := P s
    let Q := G s
    have hP0 : 0<P' := pow_pos (hp s hs).pos _
    have hs0 : 0<s := by have := (Finset.mem_Icc.mp hs).1; omega
    have hsY : s≤Y := (Finset.mem_Icc.mp hs).2.trans hτY
    have hP : P'≤Y := Nat.pow_log_le_self _ (by omega : Y≠0)
    have hNext : Y < P' * p s := by
      simpa only [P',P,pow_succ] using Nat.lt_pow_succ_log_self (hp s hs).one_lt Y
    have hPc : (Y:ℝ) ≤ (P':ℝ)*(p s:ℝ) := by exact_mod_cast hNext.le
    have hYc : 0<(P':ℝ) := by exact_mod_cast hP0
    have hsLog : Real.log s≤L := Real.log_le_log (by exact_mod_cast hs0) (by exact_mod_cast hsY)
    have hpLog : Real.log P'≤L := Real.log_le_log hYc (by exact_mod_cast hP)
    let a := 1+2*L
    have hA : 0≤a := by dsimp [a]; linarith
    have hMap (g : ℕ) (hg : g∈Q) : P'*(g/P')=g := Nat.mul_div_cancel' (Finset.mem_filter.mp hg).2
    have hInj : (Q:Set ℕ).InjOn (fun g => g/P') := by
      intro g hg q hq h
      change g/P'=q/P' at h
      rw [← hMap g hg,← hMap q hq,h]
    have hImage : Q.image (fun g => g/P') ⊆ M.divisors := by
      intro q hq
      obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hgm,hgp⟩ := Finset.mem_filter.mp hg
      exact Nat.mem_divisors.mpr ⟨(Nat.div_dvd_of_dvd hgp).trans (Nat.dvd_of_mem_divisors hgm),Nat.lcmUpto_ne_zero Y⟩
    let B := 3/(s:ℝ)/(P':ℝ)
    have hB0 : 0≤B := by dsimp [B]; positivity
    have hMass : (∑ g∈Q,orderCost s g) ≤ ∑ r∈M.divisors,B*((a+Real.log r)/(r:ℝ)) := by
      apply Finset.sum_le_sum_of_injOn (fun g => g/P') hInj hImage
      · intro g hg
        have hq : g/P'∈M.divisors := hImage (Finset.mem_image.mpr ⟨g,hg,rfl⟩)
        have hr : 0<g/P' := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hq) (Nat.lcmUpto_pos Y)
        have hr' : 0<((g/P':ℕ):ℝ) := by exact_mod_cast hr
        have heq : (g:ℝ)=(P':ℝ)*((g/P':ℕ):ℝ) := by exact_mod_cast (hMap g hg).symm
        rw [orderCost,heq,Real.log_mul hYc.ne' hr'.ne']
        have hle : 1+Real.log s + (Real.log (P':ℝ)+Real.log ((g/P':ℕ):ℝ))≤a+Real.log ((g/P':ℕ):ℝ) := by
          dsimp [a]; linarith only [hsLog,hpLog]
        have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hle (by positivity : 0≤(P':ℝ)*((g/P':ℕ):ℝ)))
          (show 0≤3/(s:ℝ) by positivity)
        convert h using 1
        dsimp [B]; ring
      · intro r hr _
        have h1 : (1:ℝ)≤r := by exact_mod_cast (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hr) (Nat.lcmUpto_pos Y))
        exact mul_nonneg hB0 (div_nonneg (add_nonneg hA (Real.log_nonneg h1)) (by positivity))
    rw [← Finset.mul_sum] at hMass
    have hSum := hB Y hY a hA
    have hSum' : C*(a+L)*L ≤ 4*C*L^2 := by
      dsimp [a]
      have h := mul_le_mul_of_nonneg_left hL (show 0≤C*L by positivity)
      nlinarith only [h]
    have hrec : (1:ℝ)/(P':ℝ) ≤ (p s:ℝ)/(Y:ℝ) := (div_le_div_iff₀ hYc hY0).mpr (by linarith only [hPc])
    have hMon := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrec (show 0≤4*C*L^2 by positivity))
      (show 0≤3/(s:ℝ) by positivity)
    calc
      _ ≤ B*(4*C*L^2) := hMass.trans (mul_le_mul_of_nonneg_left (hSum.trans hSum') hB0)
      _ ≤ _ := by convert hMon using 1 <;> (try dsimp [B]) <;> ring
  calc
    _ ≤ ∑ z∈F,orderCost z.1 z.2 := tail_weight_pair_bound Y _ F (fun q hq => (mem_tailPrimesBelow.mp hq).1) hPair hPos
    _ = ∑ s∈I,∑ g∈G s,orderCost s g := hF
    _ ≤ ∑ s∈I,(12*C*L^2/(Y:ℝ))*((p s:ℝ)/(s:ℝ)) := Finset.sum_le_sum hGroup
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (minFac_sum_bound τ hτ) (show 0≤12*C*L^2/(Y:ℝ) by positivity)
      have hh := mul_le_mul_of_nonneg_left hL (show 0≤216*C*(τ:ℝ)*L^2/(Y:ℝ) by positivity)
      calc
        _ ≤ _ := h
        _ ≤ _ := by convert hh using 1 <;> ring

private lemma sum_inv_Icc_le (τ : ℕ) : ∑ s∈Finset.Icc 2 τ,(1:ℝ)/s ≤ 1+Real.log τ := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (show Finset.Icc 2 τ ⊆ Finset.Icc 1 τ from fun s hs => Finset.mem_Icc.mpr
      ⟨(by omega : 1≤2).trans (Finset.mem_Icc.mp hs).1,(Finset.mem_Icc.mp hs).2⟩)
    (f := fun s : ℕ => (1:ℝ)/s) (fun _ _ _ => by positivity)
  have he : (∑ s∈Finset.Icc 1 τ, (1:ℝ)/s) = (harmonic τ:ℝ) := by
    rw [show harmonic τ=∑ s∈Finset.Icc 1 τ,(1:ℚ)/s by
      unfold harmonic
      have hsum (f : ℕ → ℚ) : (∑ j ∈ Finset.Icc 1 τ, f j) = ∑ j ∈ Finset.range τ, f (j+1) := by
        apply Finset.sum_bij (fun j _ => j-1)
        · intro j hj; simp only [Finset.mem_Icc,Finset.mem_range] at hj ⊢; omega
        · intro j hj k hk h; simp only [Finset.mem_Icc] at hj hk; omega
        · intro j hj; refine ⟨j+1, by simp only [Finset.mem_Icc,Finset.mem_range] at hj ⊢; omega, by omega⟩
        · intro j hj; rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1]
      rw [hsum]
      simp [one_div]]
    push_cast; rfl
  exact hs.trans (he ▸ harmonic_le_one_add_log τ)

private lemma head_tail_large_part (hMom : HeadDivisorMoment) : ∃ C : ℝ, 0≤C ∧ ∀ Y τ : ℕ,
    8≤Y → 2≤τ → Real.log τ≤Y →
    (∑ q∈(tailPrimesBelow Y τ).filter (fun q : ℕ => (τ:ℝ)*Real.exp (4*(Real.log Y)^2)<(ordTwo q:ℝ)),
      primeWeight q) ≤ 18*C := by
  obtain ⟨C,hC,hM⟩ := hMom
  refine ⟨C,hC,?_⟩
  intro Y τ hY hτ hτY
  let L := Real.log Y
  let M := headPeriod Y
  let Z := Real.exp (4*L^2)
  let σ := L⁻¹
  let X := (τ:ℝ)*Z
  let Q := (tailPrimesBelow Y τ).filter (fun q : ℕ => X < (ordTwo q:ℝ))
  let I := Finset.Icc 2 τ
  let J := M.divisors.filter (fun x : ℕ => Z<(x:ℝ))
  have hL : 1≤L := log_ge_one_of_eight hY
  have hY8 : (8:ℝ)≤Y := by exact_mod_cast hY
  have hY1 : 1≤(Y:ℝ) := by linarith
  have hY0 : (0:ℝ)<Y := by linarith
  have hLY : L≤Y := by have h := Real.log_le_sub_one_of_pos hY0; dsimp [L]; linarith only [h]
  have hZ : 0<Z := Real.exp_pos _
  have hσ : 0≤σ := by dsimp [σ]; positivity
  have hP (q : ℕ) (hq : q∈Q) : (tailOrder Y q, (ordTwo q).gcd M)∈I×ˢJ := by
    obtain ⟨hq,hX⟩ := Finset.mem_filter.mp hq
    obtain ⟨hT,ht⟩ := mem_tailPrimesBelow.mp hq
    obtain ⟨hFactor,hg,_⟩ := tailOrder_gcd_spec hT
    have hs2 := tailOrder_ge_two hT
    apply Finset.mem_product.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨hs2,ht.le⟩,Finset.mem_filter.mpr ⟨hg,?_⟩⟩
    by_contra! hG
    have hdiv : (ordTwo q:ℝ) = (tailOrder Y q:ℝ)*((ordTwo q).gcd M:ℝ) := by exact_mod_cast hFactor
    have h := mul_le_mul (show (tailOrder Y q:ℝ)≤τ by exact_mod_cast ht.le) hG (by positivity) (by positivity)
    exact (not_lt_of_ge (hdiv ▸ h)) hX
  have hPos (z : ℕ×ℕ) (hz : z∈I×ˢJ) : 0<z.1 ∧ 0<z.2 := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hz
    exact ⟨by have := (Finset.mem_Icc.mp h₁).1; omega,
      Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp h₂).1) (Nat.lcmUpto_pos Y)⟩
  let a := 1+Real.log τ
  have hτ0 : 0<(τ:ℝ) := by exact_mod_cast (show 0<τ by omega)
  have hτLog : 0≤Real.log τ := Real.log_nonneg (by exact_mod_cast (show 1≤τ by omega))
  have ha : 0≤a := by dsimp [a]; linarith
  have hRank := rankin_head_divisors Y σ Z a hσ hZ ha
  have hRank' : ∑ g∈J, (a+Real.log g)/(g:ℝ) ≤ Z^(-σ)*(C*(a+L)*L) :=
    hRank.trans (mul_le_mul_of_nonneg_left (hM Y hY a ha) (Real.rpow_nonneg hZ.le _))
  have he : Z^(-σ) = ((Y:ℝ)^4)⁻¹ := by
    rw [Real.rpow_def_of_pos hZ]
    have hL0 : 0<L := by linarith
    dsimp only [Z,σ]
    rw [Real.log_exp]
    have hp : (4*L^2)*(-(L⁻¹)) = -(4*L) := by field_simp
    rw [hp,Real.exp_neg]
    change (Real.exp (4*Real.log (Y:ℝ)))⁻¹ = _
    rw [show (4:ℝ)=(↑(4:ℕ):ℝ) by norm_num,Real.exp_nat_mul,Real.exp_log hY0]
  change (∑ q∈Q,primeWeight q) ≤ _
  calc
    _ ≤ ∑ z∈I×ˢJ, orderCost z.1 z.2 :=
      tail_weight_pair_bound Y Q _ (fun q hq => (mem_tailPrimesBelow.mp (Finset.mem_filter.mp hq).1).1) hP hPos
    _ = ∑ s∈I,∑ g∈J,orderCost s g := Finset.sum_product _ _ _
    _ ≤ ∑ s∈I,(3/(s:ℝ))*(Z^(-σ)*(C*(a+L)*L)) := by
      apply Finset.sum_le_sum
      intro s hs
      unfold orderCost
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (Finset.sum_le_sum (fun g hg => ?_)).trans hRank'
      apply div_le_div_of_nonneg_right _ (by positivity)
      have hs' := Finset.mem_Icc.mp hs
      have hh := Real.log_le_log (by exact_mod_cast (show 0<s by omega)) (show (s:ℝ)≤τ by exact_mod_cast hs'.2)
      dsimp [a]; linarith only [hh]
    _ = 3*(∑ s∈I,(1:ℝ)/s)*(Z^(-σ)*(C*(a+L)*L)) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ ≤ 18*C := by
      rw [he]
      have hs : (∑ s∈I,(1:ℝ)/s) ≤ 2*(Y:ℝ) := (sum_inv_Icc_le τ).trans (by linarith only [hY8,hτY])
      have hAL : a+L ≤ 3*(Y:ℝ) := by dsimp [a]; linarith only [hLY,hY8,hτY]
      have hE : C*(a+L)*L ≤ C*(3*(Y:ℝ))*Y :=
        mul_le_mul (mul_le_mul_of_nonneg_left hAL hC) hLY (by positivity) (by positivity)
      have hf := mul_le_mul (mul_le_mul_of_nonneg_left hs (show (0:ℝ)≤3 by norm_num))
        (mul_le_mul_of_nonneg_left hE (show 0≤((Y:ℝ)^4)⁻¹ by positivity)) (by positivity) (by positivity)
      refine hf.trans ?_
      have hh : (3*(2*(Y:ℝ)))*(((Y:ℝ)^4)⁻¹*(C*(3*(Y:ℝ))*Y)) = 18*C/(Y:ℝ) := by
        field_simp
        ring
      rw [hh]
      exact div_le_self (by positivity) hY1

private lemma head_tail_small_part (hE2 : CumulativePrimeFactors) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y τ : ℕ, 8≤Y → 2≤τ →
    (∑ q∈(tailPrimesBelow Y τ).filter (fun q : ℕ => (ordTwo q:ℝ)≤(τ:ℝ)*Real.exp (4*(Real.log Y)^2)),primeWeight q) ≤
      3*(Real.log (10*(Real.log Y+Real.log τ))+C) := by
  obtain ⟨C,hC,hE2⟩ := hE2
  refine ⟨C,hC,?_⟩
  intro Y τ hY hτ
  let L := Real.log Y
  let X := (τ:ℝ)*Real.exp (4*L^2)
  let D := ⌊X⌋₊
  let N := orderProduct 1 D
  let Q := (tailPrimesBelow Y τ).filter (fun q : ℕ => (ordTwo q:ℝ) ≤ X)
  have hY8 : (8:ℝ)≤Y := by exact_mod_cast hY
  have hτ2 : (2:ℝ)≤τ := by exact_mod_cast hτ
  have hτ0 : 0<(τ:ℝ) := by linarith
  have hY0 : 0<(Y:ℝ) := by linarith
  have hL : 1≤L := log_ge_one_of_eight hY
  have hX1 : 1≤X := by
    have he : 1 ≤ Real.exp (4*L^2) := by rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by positivity)
    dsimp [X]
    have h := mul_le_mul_of_nonneg_left he hτ0.le
    linarith only [h,hτ2]
  have hD : (D:ℝ)≤X := Nat.floor_le (by linarith)
  have hNpos : 0<N := orderProduct_pos 1 D Nat.zero_lt_one
  have hqDiv (q : ℕ) (hq : q∈Q) : q∣N := by
    obtain ⟨hq,hDq⟩ := Finset.mem_filter.mp hq
    have hT := (mem_tailPrimesBelow.mp hq).1
    have hP := ordTwo_pos hT.1 hT.2.1
    have hmem : ordTwo q∈Finset.Icc 1 D := Finset.mem_Icc.mpr ⟨hP,(Nat.le_floor_iff (by linarith)).mpr hDq⟩
    have hd := divides_power_minus_one hP (pow_orderOf_eq_one (2:ZMod q))
    simpa [N,orderProduct] using hd.trans (Finset.dvd_prod_of_mem (fun s : ℕ => (2:ℕ)^s-1) hmem)
  have hlogN : Real.log N≤X^2 := (by simpa [N] using orderProduct_log_le 1 D Nat.zero_lt_one : Real.log N ≤ (D:ℝ)^2).trans
    (pow_le_pow_left₀ (by positivity) hD _)
  have hlog2 : Real.log (2:ℝ)≤1 := by have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num); norm_num at h; exact h
  have hτlog : 0≤Real.log τ := Real.log_nonneg (by linarith)
  have hR1 : 1≤10*(L+Real.log τ) := by linarith
  by_cases hN : 2≤N
  · have hlN : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hNpos)
    have hqSub : Q ⊆ N.primeFactors.filter (fun q : ℕ => (Y:ℝ)<q) := by
      intro q hq
      have hT := (mem_tailPrimesBelow.mp (Finset.mem_filter.mp hq).1).1
      exact Finset.mem_filter.mpr ⟨hT.1.mem_primeFactors (hqDiv q hq) hNpos.ne',by exact_mod_cast tail_prime_gt_cutoff hT⟩
    have hB : (Y:ℝ)+Real.log N ≤ 2*(Y:ℝ)*X^2 := by
      have hX2 := one_le_pow₀ hX1 (n:=2)
      have h₁ := mul_le_mul_of_nonneg_left hX2 hY0.le
      have h₂ := mul_le_mul_of_nonneg_right (show (1:ℝ)≤Y by linarith) (show 0≤X^2 by positivity)
      linarith only [h₁,h₂,hlogN]
    have hR : Real.log ((Y:ℝ)+Real.log N)/L ≤ 10*(L+Real.log τ) := by
      have h := Real.log_le_log (show 0<(Y:ℝ)+Real.log N by linarith) hB
      rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) hY0.ne',
        Real.log_pow,Nat.cast_two] at h
      have hLogX : Real.log X=Real.log τ+4*L^2 := by
        dsimp [X]
        rw [Real.log_mul hτ0.ne' (Real.exp_pos _).ne',Real.log_exp]
      rw [hLogX] at h
      change Real.log ((Y:ℝ)+Real.log N) ≤ Real.log 2 + L + 2*(Real.log τ+4*L^2) at h
      apply (div_le_iff₀ (by linarith : 0<L)).mpr
      have h₁ := mul_le_mul_of_nonneg_left hL (show 0≤L by linarith)
      have h₂ := mul_le_mul_of_nonneg_left hL hτlog
      nlinarith only [h,h₁,h₂,hlog2,hL, mul_nonneg hτlog (show 0≤L by linarith)]
    have hLt : 0 < Real.log ((Y:ℝ)+Real.log N)/L := div_pos (Real.log_pos (by linarith)) (by linarith)
    have hh := Real.log_le_log hLt hR
    change (∑ q∈Q,primeWeight q) ≤ _
    calc
      _ ≤ ∑ q∈Q,3/(q:ℝ) := Finset.sum_le_sum (fun q hq => primeWeight_le_three ((mem_tailPrimesBelow.mp (Finset.mem_filter.mp hq).1).1.2.1))
      _ = 3*(∑ q∈Q,(1:ℝ)/q) := by rw [Finset.mul_sum]; congr 1; funext q; ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (Finset.sum_le_sum_of_subset_of_nonneg hqSub (fun _ _ _ => by positivity)).trans
          ((hE2 N hN Y (by linarith)).trans (add_le_add_left hh C))
  · have hQ : Q=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
      have ht := (mem_tailPrimesBelow.mp (Finset.mem_filter.mp hq).1).1.2.1
      have hh := Nat.le_of_dvd hNpos (hqDiv q hq)
      omega)
    change (∑ q∈Q,primeWeight q) ≤ _
    rw [hQ,Finset.sum_empty]
    exact mul_nonneg (by norm_num) (add_nonneg (Real.log_nonneg hR1) hC)

/-- G2 ranges (ii) and (iii), weakened to one global cubic envelope. -/
theorem global_order_from_moment (hE2 : CumulativePrimeFactors) (hMom : HeadDivisorMoment) : GlobalOrderEnvelope := by
  obtain ⟨C₀,hC₀,hSmall⟩ := head_tail_small_part hE2
  obtain ⟨C₁,hC₁,hBig⟩ := head_tail_large_part hMom
  obtain ⟨C₂,hC₂,hLarge⟩ := large_order_bound hE2
  let M := Real.exp (3*C₀+18*C₁)*10^3
  refine ⟨max M C₂,le_trans (by positivity [M]) (le_max_left _ _),?_⟩
  intro Y τ hY hτ
  let L := Real.log Y
  have hL : 1≤L := log_ge_one_of_eight hY
  have hτlog : 0≤Real.log τ := Real.log_nonneg (by exact_mod_cast (show 1≤τ by omega))
  have hBase : 0 ≤ (L+Real.log τ)^3 := pow_nonneg (by linarith) _
  by_cases hs : Real.log τ ≤ (Y:ℝ)
  · let Q := tailPrimesBelow Y τ
    let X := (τ:ℝ)*Real.exp (4*L^2)
    let f (q : ℕ) := (ordTwo q:ℝ)≤X
    have hSplit : shortPrimeWeight Y τ = (∑ q∈Q.filter f, primeWeight q) + ∑ q∈Q.filter (fun q => ¬ f q),primeWeight q := by
      unfold shortPrimeWeight
      exact (Finset.sum_filter_add_sum_filter_not Q f primeWeight).symm
    have h₀ := hSmall Y τ hY hτ
    have h₁ := hBig Y τ hY hτ hs
    change (∑ q∈Q.filter f,primeWeight q) ≤ 3*(Real.log (10*(L+Real.log τ))+C₀) at h₀
    have h₁' : (∑ q∈Q.filter (fun q => ¬f q),primeWeight q) ≤ 18*C₁ := by
      simpa only [f,not_le,X,L] using h₁
    have hExp : Real.exp (shortPrimeWeight Y τ) ≤ Real.exp (3*C₀+18*C₁+3*Real.log (10*(L+Real.log τ))) := by
      apply Real.exp_le_exp.mpr
      rw [hSplit]
      linarith only [h₀,h₁']
    have hb : 0<10*(L+Real.log τ) := by linarith
    rw [Real.exp_add,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hb] at hExp
    rw [mul_pow] at hExp
    have hEq : Real.exp (3*C₀+18*C₁)*(10^3*(L+Real.log τ)^3) = M*(L+Real.log τ)^3 := by dsimp [M]; ring
    exact (hExp.trans_eq hEq).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hBase)
  · have h := hLarge Y τ hY (le_of_lt (lt_of_not_ge hs))
    exact h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτlog (le_add_of_nonneg_left (by linarith : 0≤L)) _) hC₂).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hBase))

/-- `thm:fixed-SY` modulo exactly the classical prime reciprocal estimate
and its remaining head-divisor moment consequence (G2 E3). -/
theorem romanoff_bound_modulo_mertens_moment (hm : MertensReciprocal) (hMom : HeadDivisorMoment) :
    ∃ C : ℝ, 0≤C ∧ ∀ Y : ℕ, 8≤Y → Summable (RomanoffTerm Y) ∧ romanoff Y ≤ C*(Real.log Y)^7/Y :=
  romanoff_bound_from_order_estimates (small_order_from_moment hMom) (global_order_from_moment (cumulative_of_Mertens hm) hMom)

end Erdos10.E1
