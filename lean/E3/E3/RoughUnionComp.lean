import E3.RoughUnionScales
import E3.HeadBT
import E3.HUAnalytic

/-! # The primes sharing a relative-period factor have small reciprocal mass -/

namespace E3.R

open Finset Filter

lemma tail_drop_touches {E p q : ℕ} {ε c : ℝ} (hY : 2 ≤ Ypar E) (hp : p ∈ UB E ε c)
    (hq : q ∈ Ptail E ε c \ Pprime E ε c p) : HU.touches (Ypar E:ℝ) p q := by
  classical
  let M := Mlcm (Ypar E)
  let u := tR M q
  let v := tR M p
  obtain ⟨hqt,hqn⟩ := mem_sdiff.mp hq
  have hq₂ : q ≠ 2 := by have := (tail_spec hqt).2.1; omega
  have hnc : ¬ Nat.Coprime u v := fun h => hqn (mem_filter.mpr ⟨hqt,h⟩)
  let g := Nat.gcd u v
  let ℓ := g.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime hnc
  have hlu : ℓ ∣ u := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_left _ _)
  have hlv : ℓ ∣ v := (Nat.minFac_dvd g).trans (Nat.gcd_dvd_right _ _)
  have hlup : ℓ ∈ u.primeFactors := Nat.mem_primeFactors.mpr ⟨hℓ,hlu,(tR_pos (tail_spec hqt).1 hq₂).ne'⟩
  have hly : Ypar E < ℓ := (tail_spec hqt).2.2.2.2.1 ℓ hlup
  have hlp := hlv.trans (tR_dvd_ord M p)
  have hlq := hlu.trans (tR_dvd_ord M q)
  refine ⟨ℓ,?_ ,hlq⟩
  exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓ,hlp,(ord2_pos' (ub_spec hp).1 (ub_spec hp).2.1).ne'⟩,
    by exact_mod_cast hly⟩

lemma card_bigPrimes_le_log_div {Y : ℝ} {p : ℕ} (hY : 1 < Y) (hp : 0 < ord2 p) :
    ((HU.bigPrimes Y p).card:ℝ) ≤ Real.log (ord2 p:ℝ)/Real.log Y := by
  have hl := Real.log_pos hY
  have hdiv : (∏ ℓ ∈ HU.bigPrimes Y p, ℓ) ∣ ord2 p :=
    (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd _)
  have hc : Y ^ (HU.bigPrimes Y p).card ≤ (ord2 p:ℝ) := by
    calc
      _ = ∏ _ℓ ∈ HU.bigPrimes Y p, Y := (prod_const _).symm
      _ ≤ ∏ ℓ ∈ HU.bigPrimes Y p, (ℓ:ℝ) := prod_le_prod₀ (fun _ _ => by linarith)
        (fun ℓ hℓ => (mem_filter.mp hℓ).2.le)
      _ ≤ _ := by
        rw [← Nat.cast_prod]
        exact_mod_cast Nat.le_of_dvd hp hdiv
  have hlog := Real.log_le_log (pow_pos (by linarith : 0<Y) _) hc
  rw [Real.log_pow] at hlog
  exact (le_div_iff₀ hl).2 hlog

/-- Relative comparison of two Euler products after dropping a set of primes. -/
lemma vprod_drop_le_exp (P P' : Finset ℕ) (hsub : P' ⊆ P) (hp : ∀ p ∈ P, 2 ≤ p) (C : ℝ)
    (hC : ∑ p ∈ P \ P', (1:ℝ)/p ≤ C) :
    Vprod P' ≤ Real.exp (2*C)*Vprod P := by
  classical
  let R := P \ P'
  have hR (p : ℕ) (h : p ∈ R) : (2:ℝ) ≤ p := by exact_mod_cast hp p (mem_sdiff.mp h).1
  have hv (p : ℕ) (h : p ∈ R) : Real.exp (-2*(1/(p:ℝ))) ≤ 1 - 1/(p:ℝ) :=
    HU.one_sub_ge_exp _ (by positivity) (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hR p h))
  have he : Real.exp (-2*C) ≤ Vprod R := by
    calc
      _ ≤ Real.exp (-2*(∑ p ∈ R, (1:ℝ)/p)) := Real.exp_le_exp.mpr (by linarith only [hC])
      _ = ∏ p ∈ R, Real.exp (-2*(1/(p:ℝ))) := by rw [Finset.mul_sum,Real.exp_sum]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hv
  have hV : 0 ≤ Vprod P' := by
    unfold Vprod
    refine prod_nonneg fun p hp' => sub_nonneg.mpr ?_
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hp p (hsub hp')
    exact (div_le_one (by linarith)).2 (by linarith)
  have hSplit : Vprod P = Vprod R * Vprod P' := by
    unfold Vprod R
    exact (prod_sdiff hsub).symm
  have he₀ : 0 ≤ Real.exp (2*C) := (Real.exp_pos _).le
  calc
    Vprod P' = Real.exp (2*C)*(Real.exp (-2*C)*Vprod P') := by
      rw [← mul_assoc,← Real.exp_add,show 2*C+(-2*C)=0 by ring,Real.exp_zero,one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by rw [hSplit]; exact mul_le_mul_of_nonneg_right he hV) he₀

/-- Removing tests whose relative orders meet the distinguished prime changes the Euler product
by at most a fixed exponential in the top-scale exponent. -/
theorem compMassR_of_BT (hBT : Erdos10.BrunTitchmarsh) : CompMassR := by
  obtain ⟨A,hA,hT⟩ := HU.touch_sum_le (touchWeight_of_shared hBT)
  refine ⟨32*A,by positivity,fun ε hε hε' c hc hc' => ?_⟩
  let B : ℝ := max 16 (max (8*Real.exp (1+Real.log 8)) (Real.log 3/c))
  refine ⟨Real.exp B,fun E hE p hp => ?_⟩
  let Y := (Ypar E:ℝ)
  let L := Real.log (E:ℝ)
  let z := (E:ℝ)^c
  let P := Ptail E ε c
  let P' := Pprime E ε c p
  let D := P \ P'
  have hEp : 0 < (E:ℝ) := (Real.exp_pos _).trans_le hE
  have hLB : B ≤ L := by simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hE
  have hL16 : 16 ≤ L := (le_max_left _ _).trans hLB
  have hYl : L/8 ≤ Y-1 := ypar_sub_one_lower hL16
  have hY1 : 1 < Y := by linarith
  have hY2 : 2 ≤ Ypar E := by
    have h' : (2:ℝ) ≤ (Ypar E:ℝ) := (show (2:ℝ) ≤ Y from by linarith)
    exact_mod_cast h'
  have hZl : Real.log z = c*L := Real.log_rpow hEp _
  have hZ3 : (3:ℝ) ≤ z := by
    apply (Real.log_le_log_iff (by norm_num) (Real.rpow_pos_of_pos hEp _)).1
    rw [hZl]
    have h3 : Real.log 3/c ≤ L := ((le_max_right _ _).trans (le_max_right _ _)).trans hLB
    have hh := (div_le_iff₀ hc).1 h3
    linarith only [hh]
  have hLogZ : 0 < Real.log z := Real.log_pos (by linarith)
  have hLL : 0 < L := by linarith
  have hLLz : Real.log (Real.log z) ≤ Real.log L := Real.log_le_log hLogZ (by rw [hZl]; nlinarith)
  have hYL : L ≤ 8*Y := by linarith
  have hYLog : 1+Real.log 8 ≤ Real.log Y := by
    apply (Real.le_log_iff_exp_le (by linarith : 0 < Y)).2
    have ht : 8*Real.exp (1+Real.log 8) ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hLB
    linarith only [ht,hYL]
  have hcomp : 1 + Real.log (Real.log z) ≤ 2*Real.log Y := by
    have h := Real.log_le_log hLL hYL
    rw [Real.log_mul (by norm_num) (by linarith : Y ≠ 0)] at h
    linarith only [h,hLLz,hYLog]
  have hnn : 0 ≤ 1+Real.log (Real.log z) := by
    have h1 : 1 ≤ Real.log z := by rw [Real.le_log_iff_exp_le (by linarith : 0<z)]; linarith [Real.exp_one_lt_d9]
    linarith [Real.log_nonneg h1]
  have hmass := hT Y z p D hY1 hZ3 (fun q hq => by
    have hqt : q ∈ P := (mem_sdiff.mp hq).1
    obtain ⟨hq₁,hq₂,hq₃,_⟩ := tail_spec hqt
    exact ⟨hq₁,by omega,hq₃,tail_drop_touches hY2 hp hq⟩)
  obtain ⟨hpp,hp₂,hpz,_⟩ := ub_spec hp
  have hdpos := ord2_pos' hpp hp₂
  have hdz : (ord2 p:ℝ) ≤ z := (show (ord2 p:ℝ) ≤ p by exact_mod_cast ord2_le_prime hpp hp₂).trans hpz
  have hcard : ((HU.bigPrimes Y p).card:ℝ) ≤ c*L/Real.log Y := by
    refine (card_bigPrimes_le_log_div hY1 hdpos).trans ?_
    exact div_le_div_of_nonneg_right ((Real.log_le_log (by exact_mod_cast hdpos) hdz).trans_eq hZl) (Real.log_pos hY1).le
  have hprod : ∑ q ∈ D, (1:ℝ)/q ≤ 16*A*c := by
    have hYY : 0 < Y-1 := by linarith
    have hYlog : 0 < Real.log Y := Real.log_pos hY1
    refine hmass.trans ?_
    calc
      _ ≤ (c*L/Real.log Y)*(A*(2*Real.log Y)/(Y-1)) := by
        apply mul_le_mul hcard _ (by positivity) (by positivity)
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcomp hA) hYY.le
      _ = (2*A*c)*L/(Y-1) := by field_simp [hYlog.ne'] <;> ring
      _ ≤ _ := by
        rw [div_le_iff₀ hYY]
        have h := mul_le_mul_of_nonneg_left hYl (show 0 ≤ 16*A*c by positivity)
        nlinarith only [h]
  have hsub : P' ⊆ P := filter_subset _ _
  have h := vprod_drop_le_exp P P' hsub (fun q hq => (tail_spec hq).1.two_le) (16*A*c) hprod
  simpa only [show (2:ℝ)*(16*A*c)=(32*A)*c by ring] using h

end E3.R
