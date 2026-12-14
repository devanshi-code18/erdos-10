module
public import E1.Envelope
@[expose] public section

open Finset
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Rosser–Schoenfeld (1962), Theorem 5, upper bound, with the Meissel–Mertens
constant rounded up to 0.2615. `Nat.primesLE` includes the endpoint. -/
def RosserSchoenfeldReciprocalUpper : Prop := ∀ x : ℝ, 3≤x →
    (∑ p∈Nat.primesLE ⌊x⌋₊,(1:ℝ)/p) ≤ Real.log (Real.log x)+0.2615+1/(2*(Real.log x)^2)

/-- Rosser–Schoenfeld (1962), upper bound for the nth prime, in the
one-based convention; `Nat.nth` starts at 0. -/
def RosserSchoenfeldNthPrimeUpper : Prop := ∀ n : ℕ, 6≤n →
    (Nat.nth Nat.Prime (n-1):ℝ) ≤ (n:ℝ)*(Real.log n+Real.log (Real.log n))

private lemma log_three_lower : (13/12:ℝ) ≤ Real.log 3 := by
  have h : Real.exp (13/12:ℝ)≤3 := by
    have he : Real.exp 1 ≤ (2.72:ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hh := pow_le_pow_left₀ (Real.exp_nonneg _) he 13
    have hEq : Real.exp (13/12:ℝ)^12=Real.exp 1^13 := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul]
      congr 1
      norm_num
    apply (pow_le_pow_iff_left₀ (Real.exp_nonneg _) (by norm_num) (by decide : (12:ℕ)≠0)).mp
    rw [hEq]
    exact hh.trans (by norm_num)
  have h' := Real.log_le_log (Real.exp_pos _) h
  rwa [Real.log_exp] at h'

private lemma reciprocal_first_odds {x : ℕ} (hx : 3≤x) (hR : RosserSchoenfeldReciprocalUpper) :
    (∑ p∈(Nat.primesLE x).erase 2,(1:ℝ)/p) ≤ Real.log (Real.log x)+1/5 := by
  have hx' : (3:ℝ)≤x := by exact_mod_cast hx
  have hh := hR x hx'
  rw [Nat.floor_natCast] at hh
  have hmem : 2∈Nat.primesLE x := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
  have hsplit := Finset.sum_erase_add (s := Nat.primesLE x) (f := fun p : ℕ => (1:ℝ)/p) hmem
  have hL : 13/12≤Real.log (x:ℝ) := log_three_lower.trans (Real.log_le_log (by norm_num) hx')
  have hp : 0 < 2*(Real.log (x:ℝ))^2 := by positivity
  have hInv : 1/(2*(Real.log (x:ℝ))^2) ≤ 72/169 := by
    have h := pow_le_pow_left₀ (show (0:ℝ)≤13/12 by norm_num) hL 2
    apply (div_le_iff₀ hp).mpr
    nlinarith only [h]
  have he : (1:ℝ)/(↑(2:ℕ):ℝ) = 1/2 := by norm_num
  rw [he] at hsplit
  linarith only [hh,hsplit,hInv]

lemma correction_bound (S : Finset ℕ) (h : ∀ p∈S, Odd p ∧ 3≤p) :
    (∑ p∈S, (2:ℝ)/((p:ℝ)*((p:ℝ)-2))) ≤ 1 := by
  let f (p : ℕ) := (p-3)/2
  have hid (p : ℕ) (hp : p∈S) : p=2*f p+3 := by
    obtain ⟨⟨m,hm⟩,hp3⟩ := h p hp
    dsimp [f]
    omega
  have hInj : (S:Set ℕ).InjOn f := fun p hp q hq he => by rw [hid p hp,hid q hq,he]
  let s := S.image f
  let n := s.sup id + 1
  have hCover : S.image f ⊆ Finset.range n := fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  let g (j : ℕ) : ℝ := 1/(2*(j:ℝ)+1)-1/(2*((j:ℝ)+1)+1)
  let z (j : ℕ) : ℝ := 1/(2*(j:ℝ)+1)
  have hG (j : ℕ) : 0≤g j := by
    dsimp [g]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) (by linarith))
  calc
    _ ≤ ∑ j∈Finset.range n,g j := by
      apply Finset.sum_le_sum_of_injOn f hInj hCover
      · intro p hp
        have hp' : (p:ℝ) = 2*(f p:ℝ)+3 := by exact_mod_cast hid p hp
        rw [hp']
        unfold g
        apply le_of_eq
        let B := 2*(f p:ℝ)+1
        have h1 : B≠0 := by dsimp [B]; positivity
        have h2 : B+2≠0 := by dsimp [B]; positivity
        rw [show 2*((f p:ℝ)+1)+1=B+2 by dsimp [B]; ring,
          show 2*(f p:ℝ)+3=B+2 by dsimp [B]; ring,show B+2-2=B by ring]
        change (2:ℝ)/((B+2)*B)=1/B-1/(B+2)
        field_simp
        ring
      · exact fun j _ _ => hG j
    _ = z 0-z n := by
      have hE (j : ℕ) : g j = z j-z (j+1) := by simp [g,z,Nat.cast_succ]
      simp_rw [hE]
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ,ih]; ring
    _ ≤ _ := by
      have hZ : 0≤z n := by dsimp [z]; positivity
      have he : z 0=1 := by norm_num [z]
      linarith only [hZ,he]

private lemma first_odds_dominate (S : Finset ℕ) (x : ℕ) (hS : ∀ q∈S,q.Prime ∧ 2<q)
    (hCard : S.card≤((Nat.primesLE x).erase 2).card) (hx : 0<x) :
    (∑ q∈S,(1:ℝ)/q) ≤ ∑ q∈(Nat.primesLE x).erase 2,(1:ℝ)/q := by
  let P := (Nat.primesLE x).erase 2
  let a (p : ℕ) := (1:ℝ)/p
  let A := S∩P
  let B := S\P
  let C := P\S
  have hS1 : (∑ p∈B,a p)+(∑ p∈A,a p)=(∑ p∈S,a p) := by
    have h := Finset.sum_sdiff (show A⊆S from Finset.inter_subset_left) (f:=a)
    rwa [show S\A=B by ext x; simp [A,B]] at h
  have hS2 : (∑ p∈C,a p)+(∑ p∈A,a p)=(∑ p∈P,a p) := by
    have h := Finset.sum_sdiff (show A⊆P from Finset.inter_subset_right) (f:=a)
    rwa [show P\A=C by ext x; simp [A,C,and_comm]] at h
  have hC : B.card≤C.card := by
    dsimp [B,C]
    have h1 := Finset.card_sdiff_add_card_inter S P
    have h2 := Finset.card_sdiff_add_card_inter P S
    change S.card≤P.card at hCard
    rw [Finset.inter_comm P S] at h2
    omega
  have hComp : (∑ p∈B,a p) ≤ ∑ p∈C,a p := by
    have hx' : 0<(x:ℝ) := by exact_mod_cast hx
    calc
      _ ≤ ∑ _p∈B,(1:ℝ)/x := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hs,ht⟩ := Finset.mem_sdiff.mp hp
        have hgt : x<p := by
          by_contra! hh
          exact ht (Finset.mem_erase.mpr ⟨(hS p hs).2.ne',Nat.mem_primesLE.mpr ⟨hh,(hS p hs).1⟩⟩)
        exact one_div_le_one_div_of_le hx' (by exact_mod_cast hgt.le)
      _ ≤ ∑ _p∈C,(1:ℝ)/x := by
        simp only [Finset.sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (by positivity)
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro p hp
        have hh := Nat.mem_primesLE.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp hp).1).2
        exact one_div_le_one_div_of_le (by exact_mod_cast hh.2.pos) (by exact_mod_cast hh.1)
  linarith only [hS1,hS2,hComp]

private lemma short_order_card_le (τ : ℕ) (hτ : 16≤τ) : (tailPrimesBelow 1 τ).card≤τ^2-1 := by
  let S := tailPrimesBelow 1 τ
  let N := ∏ i∈Finset.range (τ-1),(2^(i+1)-1:ℕ)
  have hNp : 0<N := by
    apply Finset.prod_pos
    intro i _
    have hi : 1<(2:ℕ)^(i+1) := one_lt_pow₀ (by decide) (by omega)
    omega
  have hs (p : ℕ) (hp : p∈S) : p∈N.primeFactors := by
    obtain ⟨hT,ho⟩ := mem_tailPrimesBelow.mp hp
    let d := ordTwo p
    have hd : 0<d := ordTwo_pos hT.1 hT.2.1
    have hE : tailOrder 1 p=d := by unfold tailOrder d ordTwo; rw [show headPeriod 1=1 by decide,pow_one]
    rw [hE] at ho
    have hq := divides_power_minus_one hd (pow_orderOf_eq_one (2:ZMod p))
    have hi : d-1∈Finset.range (τ-1) := Finset.mem_range.mpr (by omega)
    have hh := Finset.dvd_prod_of_mem (fun i : ℕ => (2^(i+1)-1:ℕ)) hi
    rw [Nat.sub_add_cancel (by omega : 1≤d)] at hh
    exact hT.1.mem_primeFactors (hq.trans hh) hNp.ne'
  have hdiv := (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd N)
  have hProd : (∏ p∈S,p) ≤ N := Nat.le_of_dvd hNp hdiv
  have hLow : (2:ℕ)^S.card ≤ ∏ p∈S,p := by
    rw [←Finset.prod_const]
    exact Finset.prod_le_prod (fun p hp => (mem_tailPrimesBelow.mp hp).1.2.1.le)
  have hHi : N ≤ 2^(τ^2-1) := by
    calc
      _ ≤ ∏ i∈Finset.range (τ-1),(2:ℕ)^(i+1) :=
        Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
      _ = 2^(∑ i∈Finset.range (τ-1),(i+1)) := by rw [Finset.prod_pow_eq_pow_sum]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        have h := Finset.sum_le_sum (s := Finset.range (τ-1)) (fun i hi => show i+1 ≤ τ from by have := Finset.mem_range.mp hi; omega)
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at h
        have he : (τ-1)*τ=τ^2-τ := by rw [Nat.sub_mul,one_mul,pow_two]
        rw [he] at h
        exact h.trans (Nat.sub_le_sub_left (by omega) _)
  exact (pow_le_pow_iff_right₀ (show 1<(2:ℕ) by decide)).mp (hLow.trans (hProd.trans hHi))

/-- The explicit arithmetic envelope in G2, with only the published
Rosser–Schoenfeld bounds as hypotheses. The weight correction is bounded by 1
using a telescoping odd-denominator series. -/
theorem explicit_prime_log_of_rosser (hR : RosserSchoenfeldReciprocalUpper) (hN : RosserSchoenfeldNthPrimeUpper) :
    ExplicitPrimeOrderLogBound := by
  intro τ hτ
  let n := τ^2
  let x := Nat.nth Nat.Prime (n-1)
  let S := tailPrimesBelow 1 τ
  have hτR : (16:ℝ)≤τ := by exact_mod_cast hτ
  have hn : 6≤n := by dsimp [n]; nlinarith
  have hx : 3≤x := by have h := Nat.add_two_le_nth_prime (n-1); change n-1+2≤x at h; omega
  have hxR : (3:ℝ)≤x := by exact_mod_cast hx
  have hC : ((Nat.primesLE x).erase 2).card=n-1 := by
    have hm : 2∈Nat.primesLE x := Nat.mem_primesLE.mpr ⟨by omega,Nat.prime_two⟩
    rw [Finset.card_erase_of_mem hm,Nat.primesLE_card_eq_primeCounting,Nat.primeCounting_eq_primeCounting'_succ]
    have hh := Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime (n-1)
    change Nat.primeCounting' (x+1)=n-1+1 at hh
    rw [hh,Nat.add_sub_cancel]
  have hS (p : ℕ) (hp : p∈S) : p.Prime ∧ 2<p := by
    have h := (mem_tailPrimesBelow.mp hp).1
    exact ⟨h.1,h.2.1⟩
  have hDom := first_odds_dominate S x hS (by rw [hC]; exact short_order_card_le τ hτ) (by omega)
  have hR' := reciprocal_first_odds hx hR
  have hcorr := correction_bound S (fun p hp => ⟨(hS p hp).1.odd_of_ne_two (hS p hp).2.ne', (hS p hp).2⟩)
  have hA : shortPrimeWeight 1 τ ≤ Real.log (Real.log x)+6/5 := by
    have hId (p : ℕ) (hp : p∈S) : primeWeight p=(1:ℝ)/p+2/((p:ℝ)*((p:ℝ)-2)) := by
      have hp2 : (2:ℝ)<p := by exact_mod_cast (hS p hp).2
      have hp0 : (0:ℝ)<p := by linarith
      have hp' : (0:ℝ)<(p:ℝ)-2 := by linarith
      unfold primeWeight
      field_simp
      ring
    change (∑ p∈S,primeWeight p) ≤ _
    rw [Finset.sum_congr rfl hId, Finset.sum_add_distrib]
    linarith only [hDom,hR',hcorr]
  let L := Real.log τ
  have hτ0 : (0:ℝ)<τ := by linarith
  have hL : 0<L := Real.log_pos (by linarith)
  have hnLog : Real.log n = 2*L := by dsimp [n,L]; rw [Nat.cast_pow,Real.log_pow]; norm_num
  have hN' := hN n hn
  change (x:ℝ) ≤ (n:ℝ)*(Real.log n+Real.log (Real.log n)) at hN'
  rw [hnLog] at hN'
  have h₂ : 2*L+Real.log (2*L) ≤ 4*L := by linarith only [Real.log_le_sub_one_of_pos (show 0<2*L by positivity)]
  have hP := hN'.trans (mul_le_mul_of_nonneg_left h₂ (by positivity : 0≤(n:ℝ)))
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have h := Real.log_le_log (show 0<(x:ℝ) by linarith) hP
  rw [Real.log_mul hn0.ne' (by positivity),Real.log_mul (by norm_num : (4:ℝ)≠0) hL.ne',hnLog] at h
  have h4 : Real.log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num at *
    have h2 := Real.log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num)
    linarith only [h2]
  have hxLog : 0<Real.log (x:ℝ) := Real.log_pos (by linarith)
  have hlog := Real.log_le_log hxLog (show Real.log x ≤ 2*L+Real.log L+2 by linarith only [h,h4])
  exact hA.trans (add_le_add_left hlog _)

open Filter Topology

/-- Supremum of the exact finite-head covering probabilities. The finite
cutoff family is cofinal in all finite sets of odd primes, so this is also
its increasing limit (the paper's `π_cov`). -/
def piCov (k : ℕ) : ℝ := sSup {a | ∃ (Q : Finset ℕ) (hQ : ∀ q∈Q,q.Prime ∧ 2<q),
    a = @finiteCoverProbability k Q ⟨fun q hq => (hQ q hq).1⟩}

/-- The two numerical inequalities in Theorem 8.19, against E6's variance
model, modulo only the two explicitly stated Rosser–Schoenfeld estimates.
The almost-sure limit probability between these endpoints is not claimed here. -/
theorem fixed_E_endpoints (hR : RosserSchoenfeldReciprocalUpper) (hN : RosserSchoenfeldNthPrimeUpper)
    {k : ℕ} (hk : 10≤k) : piCov k≤delta k ∧ delta k≤57*Real.log k/(k:ℝ) := by
  have hEnv := explicit_order_envelope_of_log_bound (explicit_prime_log_of_rosser hR hN)
  obtain ⟨hs,hδ⟩ := delta_le_57 hEnv hk
  refine ⟨?_,hδ⟩
  unfold piCov
  apply csSup_le
  · exact ⟨_,∅,by simp,rfl⟩
  · rintro a ⟨Q,hQ,rfl⟩
    have : Fact (∀ q∈Q,q.Prime) := ⟨fun q hq => (hQ q hq).1⟩
    exact (finite_cover_le_finiteDelta k Q hQ).trans (finiteDelta_le_delta hs Q hQ)

end Erdos10.E1
