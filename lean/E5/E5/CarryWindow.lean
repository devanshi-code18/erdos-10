import E5.CarryPrime
import E5.CarryTail
import E5.Vendor.E4Entropy

/-! # Finite removal of the two exceptional binary-weight tails -/

namespace E5.Carry

open Finset

abbrev windowLo (n : ℕ) : ℕ := 15*n/16

def windowPrimes (n r t : ℕ) : Finset ℕ :=
  ((Ioc (windowLo n) n).filter Nat.Prime).filter (fun p => (p : ZMod (modulus r)) = residue n r t)

lemma primeMass_window_eq (n r t : ℕ) :
    primeMass n r (windowLo n) n t = ∑ p ∈ windowPrimes n r t, Real.log (p:ℝ) := by
  classical
  simp only [primeMass,windowPrimes,Finset.sum_filter]

lemma mem_windowPrimes {n r t p : ℕ} (hp : p ∈ windowPrimes n r t) :
    p ∈ Ioc (windowLo n) n ∧ p.Prime ∧ (p : ZMod (modulus r)) = residue n r t := by
  obtain ⟨a,b⟩ := mem_filter.mp hp
  exact ⟨(mem_filter.mp a).1,(mem_filter.mp a).2,b⟩

/-- The unique high block and its binary-weight identity for the selected residue. -/
lemma remainder_decomp {n L r t p : ℕ} (hn : n < 2^(L+1)) (hL : 2*r ≤ L)
    (ht : t < base r) (hp : p ∈ windowPrimes n r t) :
    let h := (n-p)/modulus r
    h < 2^(L-2*r) ∧ n-p = modulus r*h+base r*t ∧ E4.wt (n-p) = E4.wt t + E4.wt h := by
  let Q := modulus r
  let h := (n-p)/Q
  obtain ⟨hpI,_,hpZ⟩ := mem_windowPrimes hp
  obtain ⟨hlo,hpn⟩ := mem_Ioc.mp hpI
  have hfit : n-p < 2^L := by
    have ht := (Nat.div_lt_iff_lt_mul (by norm_num : 0<16)).1 hlo
    change 15*n < p*16 at ht
    rw [pow_succ] at hn
    omega
  have hDt : base r*t < Q := by
    change base r*t < modulus r
    rw [modulus_eq]
    exact Nat.mul_lt_mul_of_pos_left ht (base_pos r)
  have hcast : ((n-p:ℕ):ZMod Q) = ((base r*t:ℕ):ZMod Q) := by
    rw [Nat.cast_sub hpn,hpZ]
    unfold residue
    push_cast
    ring
  have hm := (ZMod.natCast_eq_natCast_iff' (n-p) (base r*t) Q).1 hcast
  rw [Nat.mod_eq_of_lt hDt] at hm
  have he : n-p = Q*h+base r*t := by
    have h' := Nat.mod_add_div (n-p) Q
    rw [hm] at h'
    simpa [h,add_comm] using h'.symm
  have hH : h < 2^(L-2*r) := by
    apply (Nat.div_lt_iff_lt_mul (show 0<Q by dsimp [Q]; positivity)).2
    rw [mul_comm,← pow_add, Nat.add_sub_of_le hL]
    exact hfit
  refine ⟨hH,he,?_⟩
  change E4.wt (n-p) = E4.wt t + E4.wt h
  calc
    _ = E4.wt (Q*h+base r*t) := congrArg E4.wt he
    _ = E4.wt h + E4.wt (base r*t) := E4.wt_two_pow_mul_add (2*r) h (base r*t) hDt
    _ = _ := by
      have htW : E4.wt (base r*t) = E4.wt t := by
        simpa only [add_zero,E4.wt_zero] using E4.wt_two_pow_mul_add r t 0 (base_pos r)
      rw [htW,add_comm]

private lemma high_inj {n L r t : ℕ} (hn : n < 2^(L+1)) (hL : 2*r ≤ L) (ht : t < base r) :
    Set.InjOn (fun p => (n-p)/modulus r) (windowPrimes n r t : Set ℕ) := by
  intro p hp q hq he
  have hp' : p ∈ windowPrimes n r t := hp
  have hq' : q ∈ windowPrimes n r t := hq
  have hP := (remainder_decomp hn hL ht hp').2.1
  have hQ := (remainder_decomp hn hL ht hq').2.1
  have hpn := (mem_Ioc.mp (mem_windowPrimes hp').1).2
  have hqn := (mem_Ioc.mp (mem_windowPrimes hq').1).2
  change (n-p)/modulus r = (n-q)/modulus r at he
  rw [he] at hP
  omega

lemma window_mass_le {n L r t : ℕ} (hn : n < 2^(L+1)) (hL : 2*r ≤ L)
    (hN : 1 ≤ n) (ht : t < base r) :
    primeMass n r (windowLo n) n t ≤ (2:ℝ)^(L-2*r)*Real.log (n:ℝ) := by
  rw [primeMass_window_eq]
  have hc : (windowPrimes n r t).card ≤ (range (2^(L-2*r))).card :=
    card_le_card_of_injOn (fun p => (n-p)/modulus r)
      (fun _ hp => mem_range.mpr (remainder_decomp hn hL ht hp).1) (high_inj hn hL ht)
  calc
    _ ≤ ∑ _p ∈ windowPrimes n r t, Real.log (n:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hh := mem_windowPrimes hp
      exact Real.log_le_log (by exact_mod_cast hh.2.1.pos) (by exact_mod_cast (mem_Ioc.mp hh.1).2)
    _ = ((windowPrimes n r t).card : ℝ)*Real.log (n:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hN))
      rw [card_range] at hc
      exact_mod_cast hc

lemma window_mass_high_le {n L r t : ℕ} (hn : n < 2^(L+1)) (hL : 2*r ≤ L)
    (hN : 1 ≤ n) (ht : t < base r) {α : ℝ} (hα₁ : 1/2 ≤ α) (hα₂ : α < 1)
    (hbad : ∀ p ∈ windowPrimes n r t, α*(L-2*r:ℕ) < (E4.wt ((n-p)/modulus r):ℝ)) :
    primeMass n r (windowLo n) n t ≤ Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) := by
  classical
  let H := L-2*r
  let K := ⌊α*(H:ℝ)⌋₊
  let T := (range (2^H)).filter (fun k => K < E4.wt k)
  have hc : (windowPrimes n r t).card ≤ T.card :=
    card_le_card_of_injOn (fun p => (n-p)/modulus r)
      (fun p hp => mem_filter.mpr ⟨mem_range.mpr (remainder_decomp hn hL ht hp).1,
        (Nat.floor_lt (by positivity)).mpr (hbad p hp)⟩) (high_inj hn hL ht)
  have hT : (T.card:ℝ) ≤ Real.exp (H*Real.binEntropy α) := by
    dsimp only [T]
    rw [E4.card_wt_gt]
    push_cast
    rw [show (range (H+1)).filter (fun j : ℕ => K<j) =
        (range (H+1)).filter (fun j : ℕ => α*(H:ℝ)<j) by
      apply filter_congr; intro j _; exact Nat.floor_lt (by positivity)]
    exact E4.sum_choose_gt_le H α hα₁ hα₂
  rw [primeMass_window_eq]
  calc
    _ ≤ ∑ _p ∈ windowPrimes n r t, Real.log (n:ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hh := mem_windowPrimes hp
      exact Real.log_le_log (by exact_mod_cast hh.2.1.pos) (by exact_mod_cast (mem_Ioc.mp hh.1).2)
    _ = ((windowPrimes n r t).card:ℝ)*Real.log (n:ℝ) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by exact_mod_cast hc : ((windowPrimes n r t).card:ℝ) ≤ T.card).trans hT)
      (Real.log_nonneg (by exact_mod_cast hN))

lemma pairAverage_const_linear {r K : ℕ} (hK : K≤r) (a b : ℝ) (f : ℕ → ℝ) :
    pairAverage r K (fun t => a*f t+b) = a*pairAverage r K f+b := by
  let S := sphere r K
  have hM : ((S.card:ℕ):ℝ) ≠ 0 := by
    dsimp only [S]; rw [sphere_card]
    exact_mod_cast (Nat.choose_pos hK).ne'
  unfold pairAverage
  simp_rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul]
  let V := ∑ s ∈ S, ∑ t ∈ S, f ((s+t)%base r)
  change (a*V+(S.card:ℝ)*((S.card:ℝ)*b))/((S.card:ℝ)^2) = a*(V/(S.card:ℝ)^2)+b
  field_simp [hM] <;> ring

/-- A positive excess over the two finite discarded masses gives an actual prime witness. -/
theorem exists_light_prime {n L r K : ℕ} (hn : n < 2^(L+1)) (hL : 2*r ≤ L)
    (hN : 1≤n) (hK : K≤r) {u η α : ℝ} (hα₁ : 1/2 ≤ α) (hα₂ : α < 1)
    (hgap : (2:ℝ)^(L-2*r)*Real.log (n:ℝ)*pairAverage r K (middleBad u η r) +
        Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ) <
      pairAverage r K (primeMass n r (windowLo n) n)) :
    ∃ p ∈ Ioc (windowLo n) n, p.Prime ∧
      (E4.wt (n-p):ℝ) ≤ (carryRate u+η)*r+α*(L-2*r:ℕ) := by
  classical
  by_contra hnone
  let B := (2:ℝ)^(L-2*r)*Real.log (n:ℝ)
  let E := Real.exp ((L-2*r:ℕ)*Real.binEntropy α)*Real.log (n:ℝ)
  have hE : 0 ≤ E := mul_nonneg (Real.exp_nonneg _) (Real.log_nonneg (by exact_mod_cast hN))
  have hup (t : ℕ) (ht : t<base r) : primeMass n r (windowLo n) n t ≤ B*middleBad u η r t+E := by
    by_cases hmid : (carryRate u+η)*r < (E4.wt t:ℝ)
    · rw [middleBad,if_pos hmid,mul_one]
      exact (window_mass_le hn hL hN ht).trans (le_add_of_nonneg_right hE)
    · rw [middleBad,if_neg hmid,mul_zero,zero_add]
      refine window_mass_high_le hn hL hN ht hα₁ hα₂ (fun p hp => ?_)
      apply lt_of_not_ge
      intro hgood
      obtain ⟨hpI,hpp,_⟩ := mem_windowPrimes hp
      apply hnone
      refine ⟨p,hpI,hpp,?_⟩
      rw [(remainder_decomp hn hL ht hp).2.2]
      push_cast
      exact add_le_add (le_of_not_gt hmid) hgood
  apply (not_le_of_gt hgap)
  calc
    _ ≤ pairAverage r K (fun t => B*middleBad u η r t+E) := by
      unfold pairAverage
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact sum_le_sum fun s _ => sum_le_sum fun t _ => hup _ (Nat.mod_lt _ (base_pos r))
    _ = _ := pairAverage_const_linear hK B E _

end E5.Carry
