module
public import E1.Assemble
@[expose] public section

open Finset Filter Topology
open scoped BigOperators
noncomputable section
namespace Erdos10.E1

/-- Finite set of odd primes with exact order `d`. -/
def orderBucket (d : ℕ) : Finset ℕ := (2^d-1).primeFactors.filter (fun q => 2<q ∧ ordTwo q=d)

lemma mem_orderBucket {q d : ℕ} : q∈orderBucket d ↔ q.Prime ∧ 2<q ∧ ordTwo q=d := by
  constructor
  · intro h
    obtain ⟨hp,ho,he⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors hp,ho,he⟩
  · rintro ⟨hp,ho,rfl⟩
    have hd := ordTwo_pos hp ho
    have hpow : 1 < (2:ℕ)^ordTwo q := one_lt_pow₀ (by decide) hd.ne'
    exact Finset.mem_filter.mpr ⟨hp.mem_primeFactors
      (divides_power_minus_one hd (pow_orderOf_eq_one _)) (by omega),ho,rfl⟩

lemma orderBucket_card_le (d : ℕ) : (orderBucket d).card≤d := by
  let s := orderBucket d
  by_cases hd : d=0
  · subst d
    have h : s=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun q hq => by
      obtain ⟨hp,ho,he⟩ := mem_orderBucket.mp hq
      have := ordTwo_pos hp ho
      omega)
    simp [s,h]
  have hpos : 1 < (2:ℕ)^d := one_lt_pow₀ (by decide) hd
  have hsub : s ⊆ (2^d-1).primeFactors := fun _ h => (Finset.mem_filter.mp h).1
  have hdiv := (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd _)
  have hUpper : (∏ q∈s,q) ≤ 2^d-1 := Nat.le_of_dvd (by omega) hdiv
  have hLower : (2:ℕ)^s.card ≤ ∏ q∈s,q := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => (mem_orderBucket.mp hq).2.1.le)
  exact (pow_le_pow_iff_right₀ (show 1 < (2:ℕ) by decide)).mp (hLower.trans (hUpper.trans (Nat.sub_le _ _)))

private lemma harmonic_sum (d : ℕ) : harmonic d = ∑ j∈range d, (1:ℚ)/(j+1) := by
  simp [harmonic,one_div]

/-- G2 (E1): sum of reciprocal primes with exact order `d`. -/
theorem reciprocal_order_bound (d : ℕ) (hd : 0<d) :
    ∑ q∈orderBucket d, (1:ℝ)/q ≤ (1+Real.log d)/(d:ℝ) := by
  classical
  let s := orderBucket d
  let f (q : ℕ) := (q-1)/d-1
  have hId (q : ℕ) (hq : q∈s) : d*(f q+1)+1=q := by
    obtain ⟨hp,ho,he⟩ := mem_orderBucket.mp hq
    have hv := ordTwo_dvd_pred hp ho
    rw [he] at hv
    have hc := Nat.mul_div_cancel' hv
    have hh : 1 ≤ (q-1)/d := by
      by_contra! hz
      have hzero : (q-1)/d=0 := Nat.le_zero.mp (Nat.le_of_lt_succ hz)
      rw [hzero,mul_zero] at hc
      omega
    dsimp [f]
    rw [Nat.sub_add_cancel hh,hc]
    omega
  have hInj : (s:Set ℕ).InjOn f := by
    intro q hq t ht he
    rw [← hId q hq,← hId t ht,he]
  let t := s.image f
  let g := t.orderEmbOfFin rfl
  have hg (i : Fin t.card) : i.val ≤ g i := by
    let P (n : ℕ) := ∀ hn : n<t.card, n≤g ⟨n,hn⟩
    have hP (n : ℕ) : P n := by
      induction n with
      | zero => intro _; omega
      | succ n ih =>
          intro hn
          have hn' : n<t.card := by omega
          have hl : g ⟨n,hn'⟩ < g ⟨n+1,hn⟩ := g.strictMono (by change n<n+1; omega)
          exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hn') hl)
    exact hP i.val i.isLt
  have hc : t.card≤d := Finset.card_image_le.trans (orderBucket_card_le d)
  have hd' : 0<(d:ℝ) := by exact_mod_cast hd
  have h₁ : ∑ q∈s,(1:ℝ)/q ≤ ∑ q∈s,(1:ℝ)/(d*(f q+1)+1:ℕ) := by
    exact Finset.sum_le_sum (fun q hq => by rw [hId q hq])
  have h₂ : ∑ q∈s,(1:ℝ)/(d*(f q+1)+1:ℕ) = ∑ q∈t,(1:ℝ)/(d*(q+1)+1:ℕ) := by
    rw [Finset.sum_image (fun a ha b hb h => hInj ha hb h)]
  have h₃ : ∑ q∈t,(1:ℝ)/(d*(q+1)+1:ℕ) = ∑ i : Fin t.card,(1:ℝ)/(d*(g i+1)+1:ℕ) := by
    calc
      _ = ∑ q∈Finset.univ.image g,(1:ℝ)/(d*(q+1)+1:ℕ) :=
        congrArg (fun u : Finset ℕ => ∑ q∈u,(1:ℝ)/(d*(q+1)+1:ℕ)) (Finset.image_orderEmbOfFin_univ t rfl).symm
      _ = _ := Finset.sum_image (fun a _ b _ h => g.injective h)
  calc
    _ ≤ ∑ i : Fin t.card,(1:ℝ)/(d*(g i+1)+1:ℕ) := h₁.trans_eq (h₂.trans h₃)
    _ ≤ ∑ i : Fin t.card,(1:ℝ)/((d:ℝ)*(i.val+1)) := by
      apply Finset.sum_le_sum
      intro i _
      have hh : d*(i.val+1)≤d*(g i+1)+1 :=
        (Nat.mul_le_mul_left d (Nat.succ_le_succ (hg i))).trans (Nat.le_succ _)
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hh
    _ ≤ (1:ℝ)/d * (harmonic d:ℝ) := by
      have hs : (∑ i : Fin t.card, ((i.val:ℝ)+1)⁻¹) ≤ (harmonic d:ℝ) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i:ℝ)+1)⁻¹),harmonic_sum]
        push_cast
        simp only [one_div]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hc) (fun _ _ _ => by positivity)
      calc
        _ = ((d:ℝ)⁻¹)*(∑ i : Fin t.card, ((i.val:ℝ)+1)⁻¹) := by
          rw [Finset.mul_sum]
          congr 1
          funext i
          simp [div_eq_mul_inv,mul_inv_rev,mul_comm]
        _ ≤ _ := by simpa [one_div] using mul_le_mul_of_nonneg_left hs (show 0≤((d:ℝ)⁻¹) by positivity)
    _ ≤ _ := by
      simp only [div_eq_mul_inv,one_mul,mul_comm ((d:ℝ)⁻¹)]
      exact mul_le_mul_of_nonneg_right (harmonic_le_one_add_log d) (by positivity)

/-- Standalone Rankin inequality on the exact divisor set of the head period. -/
theorem rankin_head_divisors (Y : ℕ) (σ Z a : ℝ) (hσ : 0≤σ) (hZ : 0<Z) (ha : 0≤a) :
    ∑ g ∈ ((headPeriod Y).divisors.filter (fun g : ℕ => Z<(g:ℝ))), (a+Real.log g)/(g:ℝ) ≤
    Z^(-σ)*∑ g∈(headPeriod Y).divisors, (g:ℝ)^(σ-1)*(a+Real.log g) := by
  have hg (g : ℕ) (h : g∈(headPeriod Y).divisors) : 0<(g:ℝ) ∧ 0≤a+Real.log g := by
    have hp : 0<g := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors h) (Nat.lcmUpto_pos Y)
    have hl : 0≤Real.log g := Real.log_nonneg (by exact_mod_cast hp)
    exact ⟨by exact_mod_cast hp,add_nonneg ha hl⟩
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ g ∈ ((headPeriod Y).divisors.filter (fun g : ℕ => Z<(g:ℝ))), Z^(-σ)*((g:ℝ)^(σ-1)*(a+Real.log g)) := by
      apply Finset.sum_le_sum
      intro g hg'
      obtain ⟨hgg,hgz⟩ := Finset.mem_filter.mp hg'
      obtain ⟨hp,ha'⟩ := hg g hgg
      have hr : (g:ℝ)^(-σ) ≤ Z^(-σ) := Real.rpow_le_rpow_of_nonpos hZ hgz.le (by linarith)
      calc
        _ = (g:ℝ)^(-σ)*((g:ℝ)^(σ-1)*(a+Real.log g)) := by
          rw [←mul_assoc,←Real.rpow_add hp,show -σ+(σ-1)=(-1:ℝ) by ring,Real.rpow_neg_one]
          rw [div_eq_mul_inv,mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (mul_nonneg (Real.rpow_nonneg hp.le _) ha')
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun g hg' _ => by
      obtain ⟨hp,ha'⟩ := hg g hg'
      exact mul_nonneg (Real.rpow_nonneg hZ.le _) (mul_nonneg (Real.rpow_nonneg hp.le _) ha'))

end Erdos10.E1
