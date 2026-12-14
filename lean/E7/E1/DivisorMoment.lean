module
public import E1.Ranges
@[expose] public section

open Filter Topology Finset
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

private def mass (s : ℝ) (d : ℕ) : ℝ := ∑ g∈d.divisors,(g:ℝ)^s
private def logMass (s : ℝ) (d : ℕ) : ℝ := ∑ g∈d.divisors,(g:ℝ)^s*Real.log g
private def logAvg (s : ℝ) (d : ℕ) : ℝ := logMass s d/mass s d

private lemma mass_pos (s : ℝ) {d : ℕ} (hd : d≠0) : 0 < mass s d := by
  unfold mass
  have h := Finset.single_le_sum (f := fun g : ℕ => (g:ℝ)^s) (fun g _ => by positivity)
    (Nat.mem_divisors.mpr ⟨one_dvd d,hd⟩)
  exact zero_lt_one.trans_le (by simpa using h)

private lemma logMass_nonneg (s : ℝ) {d : ℕ} : 0≤logMass s d := by
  apply Finset.sum_nonneg
  intro g hg
  have h : (1:ℝ)≤g := by
    exact_mod_cast Nat.pos_of_mem_divisors hg
  exact mul_nonneg (by positivity) (Real.log_nonneg h)

private lemma sum_coprime_divisors {m n : ℕ} (h : m.Coprime n) (f : ℕ → ℝ) :
    (∑ g∈(m*n).divisors,f g) = ∑ a∈m.divisors,∑ b∈n.divisors,f (a*b) := by
  rw [h.divisors_mul,Finset.sum_map]
  change (∑ z∈(m.divisors ×ˢ n.divisors).attach,f (z.val.1*z.val.2)) = _
  rw [Finset.sum_attach (f := fun z : ℕ×ℕ => f (z.1*z.2)),Finset.sum_product]

private lemma mass_mul (s : ℝ) {m n : ℕ} (h : m.Coprime n) : mass s (m*n)=mass s m*mass s n := by
  unfold mass
  rw [sum_coprime_divisors h]
  simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Finset.mul_sum, ← Finset.sum_mul]

private lemma logMass_mul (s : ℝ) {m n : ℕ} (h : m.Coprime n) :
    logMass s (m*n)=logMass s m*mass s n+mass s m*logMass s n := by
  unfold logMass mass
  rw [sum_coprime_divisors h]
  have hf (a b : ℕ) (ha : a∈m.divisors) (hb : b∈n.divisors) : (↑(a*b):ℝ)^s*Real.log (a*b:ℕ) =
      ((a:ℝ)^s*Real.log a)*((b:ℝ)^s) + (a:ℝ)^s*((b:ℝ)^s*Real.log b) := by
    have h₁ : (a:ℝ)≠0 := by exact_mod_cast (Nat.pos_of_mem_divisors ha).ne'
    have h₂ : (b:ℝ)≠0 := by exact_mod_cast (Nat.pos_of_mem_divisors hb).ne'
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Real.log_mul h₁ h₂]
    ring
  calc
    _ = ∑ a∈m.divisors,∑ b∈n.divisors, (((a:ℝ)^s*Real.log a)*((b:ℝ)^s) + (a:ℝ)^s*((b:ℝ)^s*Real.log b)) := by
      exact Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => hf a b ha hb))
    _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]

private lemma logAvg_mul (s : ℝ) {m n : ℕ} (hm : m≠0) (hn : n≠0) (h : m.Coprime n) :
    logAvg s (m*n)=logAvg s m+logAvg s n := by
  unfold logAvg
  rw [logMass_mul s h,mass_mul s h]
  have hm' := (mass_pos s hm).ne'
  have hn' := (mass_pos s hn).ne'
  field_simp

private lemma mass_pow (s : ℝ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    mass s (p^v) = ∑ i∈range (v+1), ((p:ℝ)^s)^i := by
  unfold mass
  rw [Nat.sum_divisors_prime_pow hp]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,← Real.rpow_natCast,← Real.rpow_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),Real.rpow_natCast]

private lemma logMass_pow (s : ℝ) {p : ℕ} (hp : p.Prime) (v : ℕ) :
    logMass s (p^v) = (Real.log p)*(∑ i∈range (v+1),(i:ℝ)*((p:ℝ)^s)^i) := by
  unfold logMass
  rw [Nat.sum_divisors_prime_pow hp, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.cast_pow,Real.log_pow]
  have h : ((p:ℝ)^i)^s = ((p:ℝ)^s)^i := by
    rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),mul_comm,Real.rpow_mul (by positivity),Real.rpow_natCast]
  rw [h]
  ring

private lemma power_series_bounds (t : ℝ) (ht0 : 0≤t) (ht : t<1) (v : ℕ) :
    (∑ i∈range (v+1),t^i) ≤ (1-t)⁻¹ ∧
    (∑ i∈range (v+1),(i:ℝ)*t^i) ≤ t/(1-t)^2 := by
  have hnorm : ‖t‖<1 := by rwa [Real.norm_eq_abs,abs_of_nonneg ht0]
  have h := (summable_geometric_of_norm_lt_one hnorm).sum_le_tsum (range (v+1)) (fun i _ => pow_nonneg ht0 i)
  rw [tsum_geometric_of_norm_lt_one hnorm] at h
  refine ⟨h,?_⟩
  have hs := (summable_pow_mul_geometric_of_norm_lt_one 1 hnorm).sum_le_tsum (range (v+1))
    (fun i _ => by positivity : ∀ i ∉ range (v+1), 0 ≤ (i:ℝ)^1*t^i)
  rw [tsum_pow_mul_geometric_of_norm_lt_one 1 hnorm] at hs
  norm_num [Finset.sum_range_succ, Nat.stirlingSecond] at hs
  simpa [Finset.sum_range_succ] using hs

private lemma pow_bounds (s : ℝ) {p : ℕ} (hp : p.Prime) (v : ℕ)
    (ht : (p:ℝ)^s<1) : mass s (p^v) ≤ (1-(p:ℝ)^s)⁻¹ ∧
      logAvg s (p^v) ≤ Real.log p*((p:ℝ)^s/(1-(p:ℝ)^s)^2) := by
  obtain ⟨h₁,h₂⟩ := power_series_bounds _ (by positivity) ht v
  constructor
  · rwa [mass_pow s hp]
  · have h₀ : 1 ≤ mass s (p^v) := by
      rw [mass_pow s hp]
      have h := Finset.single_le_sum (f := fun i : ℕ => ((p:ℝ)^s)^i)
        (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.zero_lt_succ v))
      simpa using h
    unfold logAvg
    refine (div_le_self (logMass_nonneg s) h₀).trans ?_
    rw [logMass_pow s hp]
    exact mul_le_mul_of_nonneg_left h₂ (Real.log_nonneg (by exact_mod_cast hp.one_le))

private lemma divisor_arrays (P : Finset ℕ) (hP : ∀ p∈P,p.Prime) (v : ℕ → ℕ) (s : ℝ) :
    mass s (∏ p∈P,p^v p) = ∏ p∈P,mass s (p^v p) ∧
      logAvg s (∏ p∈P,p^v p) = ∑ p∈P,logAvg s (p^v p) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [mass,logAvg,logMass,Nat.divisors_one]
  | insert a P ha ih =>
      have hp := hP a (Finset.mem_insert_self ..)
      have hPs p (h : p∈P) := hP p (Finset.mem_insert_of_mem h)
      have hn : (∏ p∈P,p^v p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p hm => pow_ne_zero _ (hPs p hm).ne_zero)
      have hc : (a^v a).Coprime (∏ p∈P,p^v p) := by
        apply Nat.Coprime.pow_left
        apply Nat.Coprime.prod_right
        intro p h
        apply Nat.Coprime.pow_right
        exact hp.coprime_iff_not_dvd.mpr (fun hd => ha (((Nat.prime_dvd_prime_iff_eq hp (hPs p h)).mp hd) ▸ h))
      rw [Finset.prod_insert ha,Finset.prod_insert ha,Finset.sum_insert ha,mass_mul s hc,
        logAvg_mul s (pow_ne_zero _ hp.ne_zero) hn hc,(ih hPs).1,(ih hPs).2]
      exact ⟨rfl,rfl⟩

private lemma exp_chord (x : ℝ) (hx : 0≤x) (hx' : x≤1) : Real.exp x≤1+2*x := by
  have h : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (1:ℝ))
    (show 0≤1-x by linarith) hx (show (1-x)+x=1 by ring)
  simp only [smul_eq_mul,mul_zero,mul_one,zero_add,Real.exp_zero] at hc
  nlinarith only [hc,mul_le_mul_of_nonneg_left h hx]

private lemma log8_gt_two : 2 < Real.log 8 := by
  have he : Real.exp 1 < 14/5 := Real.exp_one_lt_d9.trans (by norm_num)
  have hx := Real.exp_pos 1
  have h : Real.exp 2 < 8 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith only [he,hx,mul_lt_mul_of_pos_left he hx,mul_lt_mul_of_pos_right he (show (0:ℝ)<14/5 by norm_num)]
  have h' := Real.log_lt_log (Real.exp_pos 2) h
  rwa [Real.log_exp] at h'

private lemma local_bounds {Y p : ℕ} (hY : 8≤Y) (hp : p.Prime) (hpY : p≤Y) :
    let σ := (Real.log (Y:ℝ))⁻¹
    let t := (p:ℝ)^(σ-1)
    0 ≤ t ∧ t ≤ 3/4 ∧ t ≤ 3/(p:ℝ) ∧
      Real.log ((1-t)⁻¹) ≤ 1/(p:ℝ)+2*σ*(Real.log p/(p:ℝ))+36/(p:ℝ)^2 := by
  dsimp only
  let L := Real.log Y
  let σ := L⁻¹
  let t := (p:ℝ)^(σ-1)
  have hp2 : (2:ℝ)≤p := by exact_mod_cast hp.two_le
  have hp0 : 0<(p:ℝ) := by linarith
  have hL : 2≤L := log8_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))
  have hL0 : 0<L := by linarith
  have hσ : 0≤σ := inv_nonneg.mpr hL0.le
  have hσ2 : σ≤1/2 := by simpa [σ,one_div] using (inv_le_inv₀ hL0 (by norm_num : (0:ℝ)<2)).mpr hL
  have hpLog : Real.log p≤L := Real.log_le_log hp0 (by exact_mod_cast hpY)
  have hs : 0≤σ*Real.log p := mul_nonneg hσ (Real.log_nonneg (by linarith))
  have hs' : σ*Real.log p≤1 := by
    have h := mul_le_mul_of_nonneg_left hpLog hσ
    simpa [σ,hL0.ne'] using h
  have hform : t = Real.exp (σ*Real.log p)/(p:ℝ) := by
    dsimp [t]
    rw [Real.rpow_sub hp0,Real.rpow_one,Real.rpow_def_of_pos hp0,mul_comm (Real.log (p:ℝ)) σ]
  have ht0 : 0≤t := Real.rpow_nonneg hp0.le _
  have ht3 : t≤3/(p:ℝ) := by
    rw [hform]
    apply div_le_div_of_nonneg_right _ hp0.le
    exact (Real.exp_le_exp.mpr hs').trans (Real.exp_one_lt_d9.le.trans (by norm_num))
  have ht4 : t≤3/4 := by
    have h := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤p by linarith) (show σ-1≤(-1/2:ℝ) by linarith)
    have h' := Real.rpow_le_rpow_of_nonpos (show (0:ℝ)<2 by norm_num) hp2 (show (-1/2:ℝ)≤0 by norm_num)
    refine h.trans (h'.trans ?_)
    rw [show (-1/2:ℝ)= -(1/2) by ring,Real.rpow_neg (by norm_num : (0:ℝ)≤2),←Real.sqrt_eq_rpow]
    have h₀ : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    rw [← one_div]
    apply (div_le_iff₀ h₀).mpr
    by_contra! hn
    have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    have hb := mul_lt_mul_of_pos_right hn h₀
    nlinarith only [hn,hsq,hb]
  refine ⟨ht0,ht4,ht3,?_⟩
  have h₁ : t ≤ 1/(p:ℝ)+2*σ*(Real.log p/(p:ℝ)) := by
    rw [hform]
    have h := div_le_div_of_nonneg_right (exp_chord _ hs hs') hp0.le
    convert h using 1; ring
  have hh : 0<1-t := by linarith
  have h₂ : t^2/(1-t) ≤ 36/(p:ℝ)^2 := by
    have h₀ : (1-t)⁻¹ ≤ 4 := by rw [←one_div]; exact (div_le_iff₀ hh).mpr (by linarith)
    have h := mul_le_mul (pow_le_pow_left₀ ht0 ht3 2) h₀ (by positivity) (by positivity)
    convert h using 1 <;> ring
  have hlg := Real.log_le_sub_one_of_pos (inv_pos.mpr hh)
  have h₃ : (1-t)⁻¹-1 = t + t^2/(1-t) := by
    have hn : 1-t≠0 := hh.ne'
    field_simp
    ring
  rw [h₃] at hlg
  linarith only [h₁,h₂,hlg]

/-- The head-divisor estimate (E3), deduced from the two explicitly cited
Mertens estimates with the Euler-product and logarithmic moment proved in Lean. -/
theorem head_divisor_moment_of_mertens (hm : MertensReciprocal) (hl : MertensLogPrime) : HeadDivisorMoment := by
  obtain ⟨C₀,hC₀,hm⟩ := hm
  obtain ⟨C₁,hC₁,hl⟩ := hl
  let U := ∑' n : ℕ, (1:ℝ)/(n:ℝ)^2
  let A := Real.exp (C₀+2*(1+C₁)+36*U)
  let B := 48*(1+C₁)
  have hA : 0<A := Real.exp_pos _
  have hB : 0≤B := by dsimp [B]; positivity
  refine ⟨A*(1+B),by positivity,?_⟩
  intro Y hY a ha
  let L := Real.log Y
  let σ := L⁻¹
  let s := σ-1
  let M := headPeriod Y
  let P := Nat.primesLE Y
  let v (p : ℕ) := p.log Y
  let t (p : ℕ) := (p:ℝ)^s
  have hL : 1≤L := (show 2≤L by exact log8_gt_two.le.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hY))).trans' (by norm_num)
  have hL0 : 0<L := by linarith
  have hσ : 0≤σ := inv_nonneg.mpr hL0.le
  have hσ1 : σ≤1 := by dsimp [σ]; exact inv_le_one_of_one_le₀ hL
  have hp (p : ℕ) (hp : p∈P) : p.Prime := Nat.prime_of_mem_primesLE hp
  have hbounds (p : ℕ) (hp' : p∈P) : 0≤t p ∧ t p ≤ 3/4 ∧ t p≤3/(p:ℝ) ∧
      Real.log ((1-t p)⁻¹) ≤ 1/(p:ℝ)+2*σ*(Real.log p/(p:ℝ))+36/(p:ℝ)^2 :=
    local_bounds hY (hp p hp') (Nat.le_of_mem_primesLE hp')
  have hmertens₀ : (∑ p∈P,(1:ℝ)/p) ≤ Real.log L+C₀ := by
    have hh := (abs_le.mp (hm (Y:ℝ) (by exact_mod_cast (show 2≤Y by omega)))).2
    rw [Nat.floor_natCast] at hh
    dsimp [P,L]
    linarith only [hh]
  have hmertens₁ : (∑ p∈P,Real.log p/(p:ℝ))≤L+C₁ := by
    have hh := (abs_le.mp (hl (Y:ℝ) (by exact_mod_cast (show 2≤Y by omega)))).2
    rw [Nat.floor_natCast] at hh
    dsimp [P,L]
    linarith only [hh]
  have hSquare : (∑ p∈P,(1:ℝ)/(p:ℝ)^2) ≤ U :=
    ((Real.summable_one_div_nat_pow (p:=2)).mpr (by decide)).sum_le_tsum _ (fun _ _ => by positivity)
  have hM : M=∏ p∈P,p^v p := Nat.lcmUpto_eq_prod_pow_log Y
  have hs_mass : mass s M = ∏ p∈P, mass s (p^v p) := hM ▸ (divisor_arrays P hp v s).1
  have hs_avg : logAvg s M = ∑ p∈P, logAvg s (p^v p) := hM ▸ (divisor_arrays P hp v s).2
  have hPos (p : ℕ) (hp' : p∈P) : 0 < 1-t p := by have h := (hbounds p hp').2.1; linarith
  have hProduct : mass s M ≤ A*L := by
    rw [hs_mass]
    have h := Finset.prod_le_prod₀ (s := P) (f := fun p => mass s (p^v p)) (g := fun p => (1-t p)⁻¹)
      (fun p hp' => (mass_pos s (pow_ne_zero _ (hp p hp').ne_zero)).le)
      (fun p hp' => (pow_bounds s (hp p hp') _ (by have h := hPos p hp'; linarith)).1)
    refine h.trans ?_
    rw [← Real.exp_log (Finset.prod_pos (fun p hp' => inv_pos.mpr (hPos p hp'))),
      Real.log_prod (fun p hp' => (inv_pos.mpr (hPos p hp')).ne')]
    have hh := Finset.sum_le_sum (fun p hp' => (hbounds p hp').2.2.2)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hh
    have hσL : σ*L=1 := inv_mul_cancel₀ hL0.ne'
    have h₂ := mul_le_mul_of_nonneg_left hmertens₁ (show 0≤2*σ by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hσ1 hC₁
    have h₄ := mul_le_mul_of_nonneg_left hSquare (show 0≤(36:ℝ) by norm_num)
    dsimp [A]
    rw [← Real.exp_log hL0,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hNorm : (∑ p∈P, (36:ℝ)/(p:ℝ)^2) = 36*∑ p∈P,(1:ℝ)/(p:ℝ)^2 := by
      rw [Finset.mul_sum]
      congr 1
      funext p
      ring
    rw [hNorm] at hh
    nlinarith only [hh,hmertens₀,h₂,h₃,h₄,hσL]
  have hAvg : logAvg s M ≤ B*L := by
    rw [hs_avg]
    have hEach (p : ℕ) (hp' : p∈P) : logAvg s (p^v p)≤48*(Real.log p/(p:ℝ)) := by
      obtain ⟨ht,ht4,ht3,_⟩ := hbounds p hp'
      have hlt : t p<1 := by linarith
      have hU : (1-t p)⁻¹≤4 := by rw [←one_div]; exact (div_le_iff₀ (hPos p hp')).mpr (by linarith)
      have hp0 : 0<(p:ℝ) := by exact_mod_cast (hp p hp').pos
      have hlp := Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast (hp p hp').one_le)
      have h₀ := (pow_bounds s (hp p hp') (v p) hlt).2
      have hh := mul_le_mul ht3 (pow_le_pow_left₀ (inv_nonneg.mpr (hPos p hp').le) hU 2)
        (by positivity) (by positivity)
      calc
        _ ≤ Real.log p*(t p/(1-t p)^2) := h₀
        _ ≤ Real.log p*(3/(p:ℝ)*4^2) := by
          apply mul_le_mul_of_nonneg_left _ hlp
          rw [div_eq_mul_inv,← inv_pow]
          exact hh
        _ = _ := by ring
    have h := Finset.sum_le_sum hEach
    rw [← Finset.mul_sum] at h
    refine h.trans ((mul_le_mul_of_nonneg_left hmertens₁ (by norm_num)).trans ?_)
    dsimp [B]
    have h' := mul_le_mul_of_nonneg_left hL hC₁
    nlinarith only [h']
  change (∑ g∈M.divisors,(g:ℝ)^s*(a+Real.log g))≤_
  have hMass : 0 < mass s M := mass_pos s (Nat.lcmUpto_ne_zero Y)
  have hEq : (∑ g∈M.divisors,(g:ℝ)^s*(a+Real.log g)) = mass s M*(a+logAvg s M) := by
    have he : (∑ g∈M.divisors,(g:ℝ)^s*(a+Real.log g)) = mass s M*a+logMass s M := by
      simp [mass,logMass,mul_add,Finset.sum_add_distrib,Finset.sum_mul]
    rw [he,logAvg]
    field_simp
  rw [hEq]
  have hAvg0 : 0≤logAvg s M := div_nonneg (logMass_nonneg s) hMass.le
  refine (mul_le_mul hProduct (add_le_add_right hAvg a) (add_nonneg ha hAvg0) (by positivity)).trans ?_
  have h₁ : (a+B*L) ≤ (1+B)*(a+L) := by
    have h₂ := mul_nonneg hB ha
    nlinarith only [h₂,hL]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (show 0≤A*L by positivity)
  convert h₂ using 1; ring

/-- Paper Theorem 8.14, modulo the two stated classical Mertens estimates. -/
theorem fixed_SY (hm : MertensReciprocal) (hl : MertensLogPrime) :
    (∃ C : ℝ, 0≤C ∧ ∀ Y : ℕ, 8≤Y → Summable (RomanoffTerm Y) ∧ romanoff Y ≤ C*(Real.log Y)^7/Y) ∧
      Tendsto romanoff atTop (𝓝 0) := by
  let h := head_divisor_moment_of_mertens hm hl
  exact ⟨romanoff_bound_modulo_mertens_moment hm h,
    romanoff_tendsto_zero (small_order_from_moment h) (global_order_from_moment (cumulative_of_Mertens hm) h)⟩

end Erdos10.E1
