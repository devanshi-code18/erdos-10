module
public import E1.Orbit
@[expose] public section

open scoped BigOperators
open Finset Filter Topology
noncomputable section
namespace Erdos10.E1

/-- The exact multiplicative order of 2 modulo an odd prime. -/
def ordTwo (q : ℕ) := orderOf (2 : ZMod q)

/-- The head modulus for exponent classes. -/
abbrev headPeriod := Nat.lcmUpto

/-- The exact multiplicative order of `2^M` modulo the same prime. -/
def tailOrder (Y q : ℕ) := orderOf ((2:ZMod q)^(headPeriod Y))

/-- A prime belongs to the tail iff it is odd and its order does not divide the head period. -/
def TailPrime (Y q : ℕ) : Prop := q.Prime ∧ 2 < q ∧ ¬ordTwo q ∣ headPeriod Y

instance (Y q : ℕ) : Decidable (TailPrime Y q) := by unfold TailPrime; infer_instance

private lemma twoUnit {q : ℕ} (hq : q.Prime) (hqo : 2<q) : IsUnit (2:ZMod q) := by
  rw [← Nat.cast_two,ZMod.isUnit_iff_coprime,Nat.coprime_comm,hq.coprime_iff_not_dvd]
  exact fun h => (not_le_of_gt hqo) (Nat.le_of_dvd (by decide) h)

lemma ordTwo_pos {q : ℕ} (hq : q.Prime) (hqo : 2<q) : 0 < ordTwo q := by
  obtain ⟨u,hu⟩ := twoUnit hq hqo
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [ordTwo,← hu,orderOf_units]
  exact orderOf_pos u

lemma ordTwo_dvd_pred {q : ℕ} (hq : q.Prime) (hqo : 2<q) : ordTwo q ∣ q-1 := by
  have : Fact q.Prime := ⟨hq⟩
  exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (twoUnit hq hqo).ne_zero)

lemma tail_prime_gt_cutoff {Y q : ℕ} (h : TailPrime Y q) : Y < q := by
  have ho := ordTwo_pos h.1 h.2.1
  have hd : ordTwo q ≤ q-1 := Nat.le_of_dvd (by have := h.2.1; omega) (ordTwo_dvd_pred h.1 h.2.1)
  contrapose! h
  intro hh
  exact hh.2.2 (Finset.dvd_lcm (f := id) (b := ordTwo q) (Finset.mem_Icc.mpr ⟨ho,by omega⟩))

lemma tailOrder_eq_div {Y q : ℕ} (_h : TailPrime Y q) :
    tailOrder Y q = ordTwo q / Nat.gcd (ordTwo q) (headPeriod Y) := by
  unfold tailOrder ordTwo
  exact orderOf_pow' _ (Nat.lcmUpto_ne_zero _)

lemma tailOrder_ge_two {Y q : ℕ} (h : TailPrime Y q) : 2 ≤ tailOrder Y q := by
  have hd := Nat.gcd_dvd_left (ordTwo q) (headPeriod Y)
  have ho := ordTwo_pos h.1 h.2.1
  have hh : Nat.gcd (ordTwo q) (headPeriod Y) * tailOrder Y q = ordTwo q := by
    rw [tailOrder_eq_div h,Nat.mul_div_cancel' hd]
  by_contra! hlt
  have hne : tailOrder Y q ≠ 0 := by intro he; simp [he] at hh; omega
  have hi : tailOrder Y q = 1 := by omega
  rw [hi,mul_one] at hh
  exact h.2.2 (hh ▸ Nat.gcd_dvd_right (ordTwo q) (headPeriod Y))

lemma divides_power_minus_one {q d : ℕ} (_hd : 0<d) (h : (2:ZMod q)^d = 1) : q ∣ 2^d - 1 := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  have hpos : 1 ≤ (2:ℕ)^d := Nat.one_le_pow _ _ (by decide)
  rw [Nat.cast_sub hpos,Nat.cast_pow,Nat.cast_two,Nat.cast_one,h,sub_self]

lemma tail_prime_dvd {Y q : ℕ} (h : TailPrime Y q) : q ∣ 2^(headPeriod Y*tailOrder Y q)-1 := by
  apply divides_power_minus_one (by have := tailOrder_ge_two h; have := Nat.lcmUpto_pos Y; positivity)
  rw [pow_mul]
  exact pow_orderOf_eq_one _

/-- The genuinely finite set of tail primes with short reduced order.
The cutoff `2^(M*τ)` is just an enumeration device. -/
def tailPrimesBelow (Y τ : ℕ) : Finset ℕ :=
  (range (2^(headPeriod Y*τ))).filter (fun q => TailPrime Y q ∧ tailOrder Y q < τ)

theorem mem_tailPrimesBelow {Y τ q : ℕ} : q∈tailPrimesBelow Y τ ↔ TailPrime Y q ∧ tailOrder Y q<τ := by
  constructor
  · exact fun h => (Finset.mem_filter.mp h).2
  · rintro ⟨h,ht⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_,h,ht⟩
    have hM := Nat.lcmUpto_pos Y
    have hpow : 1 < (2:ℕ)^(headPeriod Y*tailOrder Y q) :=
      one_lt_pow₀ (by decide) (Nat.ne_of_gt (Nat.mul_pos hM (by have := tailOrder_ge_two h; omega)))
    have hq := Nat.le_of_dvd (by omega) (tail_prime_dvd h)
    have hp : (2:ℕ)^(headPeriod Y*tailOrder Y q) ≤ 2^(headPeriod Y*τ) :=
      Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht.le)
    omega

def primeWeight (q : ℕ) : ℝ := 1/((q:ℝ)-2)
def divisorWeight (e : Finset ℕ) : ℝ := ∏ q∈e, primeWeight q
def reducedOrder (Y : ℕ) (e : Finset ℕ) : ℕ := e.lcm (tailOrder Y)

def RomanoffTerm (Y : ℕ) (e : Finset ℕ) : ℝ :=
  if e.Nonempty ∧ ∀ q∈e, TailPrime Y q then divisorWeight e/(reducedOrder Y e:ℝ) else 0

/-- Sum over the unique prime-factor sets of the nontrivial squarefree tail moduli. -/
def romanoff (Y : ℕ) : ℝ := ∑' e : Finset ℕ, RomanoffTerm Y e

/-- `A_Y(τ)` from OC_DENSITY. -/
def shortPrimeWeight (Y τ : ℕ) : ℝ := ∑ q∈tailPrimesBelow Y τ, primeWeight q

lemma primeWeight_nonneg {q : ℕ} (hq : 2<q) : 0≤primeWeight q := by
  unfold primeWeight
  have h : (2:ℝ) < q := by exact_mod_cast hq
  positivity

lemma primeWeight_le_three {q : ℕ} (hq : 2<q) : primeWeight q ≤ 3/(q:ℝ) := by
  have h : (3:ℝ) ≤ q := by exact_mod_cast (show 3≤q by omega)
  unfold primeWeight
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  linarith

lemma shortPrimeWeight_nonneg (Y τ : ℕ) : 0 ≤ shortPrimeWeight Y τ :=
  sum_nonneg (fun _ hq => primeWeight_nonneg ((mem_tailPrimesBelow.mp hq).1.2.1))

lemma reducedOrder_pos {Y : ℕ} {e : Finset ℕ} (h : ∀ q∈e,TailPrime Y q) : 0 < reducedOrder Y e := by
  apply Nat.pos_of_ne_zero
  simpa [reducedOrder, Finset.lcm_eq_zero_iff] using (fun q hq => (show tailOrder Y q ≠ 0 by have := tailOrder_ge_two (h q hq); omega))

lemma reducedOrder_ge_two {Y : ℕ} {e : Finset ℕ} (he : e.Nonempty) (h : ∀ q∈e,TailPrime Y q) : 2 ≤ reducedOrder Y e := by
  obtain ⟨q,hq⟩ := he
  exact (tailOrder_ge_two (h q hq)).trans (Nat.le_of_dvd (reducedOrder_pos h) (Finset.dvd_lcm hq))

lemma romanoffTerm_nonneg (Y : ℕ) (e : Finset ℕ) : 0≤RomanoffTerm Y e := by
  unfold RomanoffTerm
  split
  · rename_i h
    exact div_nonneg (Finset.prod_nonneg (fun q hq => primeWeight_nonneg (h.2 q hq).2.1)) (by positivity)
  · exact le_rfl

lemma weight_prod_bound (s : Finset ℕ) :
    (∏ q∈s, (1+primeWeight q)) ≤ Real.exp (∑ q∈s, primeWeight q) := by
  rw [Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro q _
    by_cases h : q≤2
    · interval_cases q <;> norm_num [primeWeight]
    · exact add_nonneg zero_le_one (primeWeight_nonneg (by omega))
  · intro q _
    simpa [add_comm] using Real.add_one_le_exp (primeWeight q)

lemma sum_weight_nonempty (s : Finset ℕ) :
    (∑ e∈s.powerset.erase ∅, divisorWeight e) = (∏ q∈s,(1+primeWeight q))-1 := by
  have h := Finset.sum_erase_add (s := s.powerset) (f := divisorWeight) (Finset.empty_mem_powerset s)
  rw [show divisorWeight ∅=1 by simp [divisorWeight]] at h
  have hh : (∏ q∈s, (1+primeWeight q)) = ∑ e∈s.powerset, divisorWeight e := by
    simpa [divisorWeight,add_comm] using (Finset.prod_add_one (f := primeWeight) s)
  rw [← hh] at h
  linarith only [h]

/-- Erdős's dyadic grouping, proved for an arbitrary finite subsum of `S(Y)`.
Bins indexed by `b` cover `2^(b+1) ≤ t_e < 2^(b+2)`. -/
theorem romanoff_finite_le_shells (Y : ℕ) (I : Finset (Finset ℕ)) :
    let good := I.filter (fun e => e.Nonempty ∧ ∀ q∈e, TailPrime Y q)
    let bins := good.image (fun e => Nat.log 2 (reducedOrder Y e)-1)
    ∑ e∈I, RomanoffTerm Y e ≤ ∑ b∈bins,
      (Real.exp (shortPrimeWeight Y (2^(b+2)))-1)/(2:ℝ)^(b+1) := by
  classical
  let good := I.filter (fun e => e.Nonempty ∧ ∀ q∈e, TailPrime Y q)
  let idx e := Nat.log 2 (reducedOrder Y e)-1
  let bins := good.image idx
  change ∑ e∈I, RomanoffTerm Y e ≤ ∑ b∈bins,
      (Real.exp (shortPrimeWeight Y (2^(b+2)))-1)/(2:ℝ)^(b+1)
  rw [show (∑ e∈I,RomanoffTerm Y e) = ∑ e∈good, divisorWeight e/(reducedOrder Y e:ℝ) by
    simp [good,RomanoffTerm,Finset.sum_filter]]
  rw [← Finset.sum_fiberwise_of_maps_to (t := bins) (g := idx) (fun e he => Finset.mem_image.mpr ⟨e,he,rfl⟩)]
  apply Finset.sum_le_sum
  intro b _
  let G := good.filter (fun e => idx e=b)
  let s := tailPrimesBelow Y (2^(b+2))
  have spec (e : Finset ℕ) (he : e∈G) : e.Nonempty ∧ (∀ q∈e,TailPrime Y q) ∧
      2^(b+1) ≤ reducedOrder Y e ∧ reducedOrder Y e < 2^(b+2) := by
    have hgood := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2
    have heq := (Finset.mem_filter.mp he).2
    have h₂ := reducedOrder_ge_two hgood.1 hgood.2
    have hlog : 1 ≤ Nat.log 2 (reducedOrder Y e) := by
      apply (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr
      simpa using h₂
    have heq' : Nat.log 2 (reducedOrder Y e) = b+1 := by change Nat.log 2 (reducedOrder Y e)-1=b at heq; omega
    refine ⟨hgood.1,hgood.2,?_,?_⟩
    · rw [← heq']; exact Nat.pow_log_le_self 2 (by omega)
    · exact (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mp (by omega)
  have hsub : G ⊆ s.powerset.erase ∅ := by
    intro e he
    obtain ⟨hne,hTail,_,hhi⟩ := spec e he
    apply Finset.mem_erase.mpr
    refine ⟨Finset.nonempty_iff_ne_empty.mp hne,Finset.mem_powerset.mpr ?_⟩
    intro q hq
    exact mem_tailPrimesBelow.mpr ⟨hTail q hq,
      (Nat.le_of_dvd (reducedOrder_pos hTail) (Finset.dvd_lcm hq)).trans_lt hhi⟩
  change (∑ e∈G, divisorWeight e/(reducedOrder Y e:ℝ)) ≤ _
  calc
    _ ≤ ∑ e∈G, divisorWeight e/(2:ℝ)^(b+1) := by
      apply Finset.sum_le_sum
      intro e he
      have h := spec e he
      exact div_le_div_of_nonneg_left (Finset.prod_nonneg fun q hq => primeWeight_nonneg (h.2.1 q hq).2.1)
        (by positivity) (by exact_mod_cast h.2.2.1)
    _ = (∑ e∈G, divisorWeight e)/(2:ℝ)^(b+1) := by simp [Finset.sum_div]
    _ ≤ (∑ e∈s.powerset.erase ∅, divisorWeight e)/(2:ℝ)^(b+1) := by
      apply div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity)
      intro e he _
      exact Finset.prod_nonneg fun q hq => primeWeight_nonneg ((mem_tailPrimesBelow.mp
        ((Finset.mem_powerset.mp (Finset.mem_erase.mp he).2) hq)).1.2.1)
    _ ≤ _ := by
      rw [sum_weight_nonempty]
      exact div_le_div_of_nonneg_right (sub_le_sub_right (weight_prod_bound s) 1) (by positivity)

/-- Any summable majorant of the dyadic shells bounds the full Romanoff sum
and also proves it converges (rather than relying on `tsum`'s zero default). -/
theorem romanoff_le_of_shell_majorant {Y : ℕ} (f : ℕ → ℝ) (hf : Summable f)
    (hbound : ∀ b, (Real.exp (shortPrimeWeight Y (2^(b+2)))-1)/(2:ℝ)^(b+1) ≤ f b) :
    Summable (RomanoffTerm Y) ∧ romanoff Y ≤ ∑' b, f b := by
  have hnonneg (b : ℕ) : 0 ≤ f b := le_trans (div_nonneg
    (sub_nonneg.mpr (by simpa using (Real.exp_le_exp.mpr (shortPrimeWeight_nonneg Y (2^(b+2))))))
    (by positivity)) (hbound b)
  have hFin (I : Finset (Finset ℕ)) : ∑ e∈I,RomanoffTerm Y e ≤ ∑' b,f b := by
    apply (romanoff_finite_le_shells Y I).trans
    exact (Finset.sum_le_sum (fun b _ => hbound b)).trans (hf.sum_le_tsum _ (fun b _ => hnonneg b))
  have hs := summable_of_sum_le (fun e => romanoffTerm_nonneg Y e) hFin
  exact ⟨hs,hs.tsum_le_of_sum_le hFin⟩

end Erdos10.E1
