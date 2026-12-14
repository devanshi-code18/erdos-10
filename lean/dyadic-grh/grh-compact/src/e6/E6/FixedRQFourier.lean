import E6.FixedRQInterface
import E6.SignedParseval
import E6.SignedMinor

/-! # Exact finite Fourier representation of the original Ramanujan model -/

namespace Erdos10.Explicit.Signed
open Finset Filter Erdos10.Uncond
open scoped Classical Topology
noncomputable section

namespace FixedRQ

abbrev Center := ℕ×ℕ

def centers (Q : ℝ) : Finset Center :=
  (Erdos10.GRH.Qset Q).biUnion (fun q => ({q}:Finset ℕ) ×ˢ Erdos10.GRH.cop q)

def freq (u : Center) : ℝ := (u.2:ℝ)/u.1

def amp (k : ℕ) (X : ℝ) (u : Center) : ℂ :=
  (Erdos10.GRH.cq u.1:ℂ)*(star (dyadic (Lx k X) (freq u)))^k

lemma mem_centers {Q : ℝ} {u : Center} :
    u∈centers Q ↔ u.1∈Erdos10.GRH.Qset Q ∧ u.2∈Erdos10.GRH.cop u.1 := by
  rcases u with ⟨q,b⟩
  simp only [centers,mem_biUnion,mem_product,mem_singleton]
  constructor
  · rintro ⟨d,hd,rfl,hb⟩; exact ⟨hd,hb⟩
  · exact fun h=>⟨q,h.1,rfl,h.2⟩

lemma sum_centers {M : Type*} [AddCommMonoid M] (Q : ℝ) (f : Center→M) :
    ∑ u∈centers Q,f u = ∑ q∈Erdos10.GRH.Qset Q,∑ b∈Erdos10.GRH.cop q,f (q,b) := by
  have hd : (↑(Erdos10.GRH.Qset Q):Set ℕ).PairwiseDisjoint
      (fun q=>({q}:Finset ℕ)×ˢErdos10.GRH.cop q) := by
    intro q _ r _ hne
    change Disjoint (({q}:Finset ℕ) ×ˢ _) (({r}:Finset ℕ) ×ˢ _)
    rw [Finset.disjoint_left]
    intro u hu hv
    exact hne ((mem_singleton.mp (mem_product.mp hu).1).symm.trans (mem_singleton.mp (mem_product.mp hv).1))
  rw [centers,sum_biUnion hd]
  simp only [sum_product,sum_singleton]

lemma center_data {Q : ℝ} (hQ : 0≤Q) {u : Center} (hu : u∈centers Q) :
    1≤u.1 ∧ (u.1:ℝ)≤Q ∧ Odd u.1 ∧ u.2<u.1 ∧ u.2.Coprime u.1 := by
  obtain ⟨hq,hb⟩ := mem_centers.mp hu
  obtain ⟨h1,h2,h3⟩ := (Erdos10.GRH.mem_Qset hQ).mp hq
  have hb' : u.2<u.1 ∧ u.2.Coprime u.1 := by simpa [Erdos10.GRH.cop] using hb
  exact ⟨h1,h2,h3,hb'⟩

lemma phase_add (x y : ℝ) : phase (x+y)=phase x*phase y := by
  simp only [phase_eq_ex, ex_add]

lemma phase_star (x : ℝ) : star (phase x)=phase (-x) := by
  change (starRingEnd ℂ) (phase x)=phase (-x)
  unfold phase
  rw [← Complex.exp_conj]
  congr 1
  push_cast
  have h2 : (starRingEnd ℂ) (2:ℂ)=2 := by exact map_natCast (starRingEnd ℂ) 2
  simp [map_mul,h2]

lemma dyadic_star (L : ℕ) (t : ℝ) : star (dyadic L t)=dyadic L (-t) := by
  change (starRingEnd ℂ) (dyadic L t)=_
  simp only [dyadic,map_div₀,map_sum,map_natCast]
  congr 1
  apply sum_congr rfl
  intro i _
  change star (phase (((2^(i+1):ℕ):ℝ)*t))=phase (((2^(i+1):ℕ):ℝ)*(-t))
  rw [phase_star,mul_neg]

lemma ee_phase (t : ℝ) : Erdos10.GRH.ee t=phase t := by
  unfold Erdos10.GRH.ee phase
  congr 1
  push_cast
  ring

lemma norm_amp_le (k : ℕ) (X : ℝ) (u : Center) : ‖amp k X u‖≤|Erdos10.GRH.cq u.1| := by
  rw [amp,norm_mul,norm_pow,norm_star,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_dyadic_le _ _))

lemma norm_amp_sq (k : ℕ) (X : ℝ) (u : Center) :
    ‖amp k X u‖^2=(Erdos10.GRH.cq u.1)^2*‖dyadic (Lx k X) (freq u)‖^(2*k) := by
  rw [amp,norm_mul,norm_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,← pow_mul,Nat.mul_comm k 2]

lemma sum_norm_amp_sq (k : ℕ) (δ X : ℝ) :
    (∑ u∈centers (X^((1:ℝ)/4-δ)),‖amp k X u‖^2)=fixedRQArithmetic k δ X := by
  rw [sum_centers]
  simp only [fixedRQArithmetic,norm_amp_sq,freq]

lemma cop_card_eq_totient (q : ℕ) : (Erdos10.GRH.cop q).card=q.totient := by
  rw [Nat.totient_eq_card_coprime, Erdos10.GRH.cop]
  congr 1
  ext b
  simp only [mem_filter]
  rw [Nat.coprime_comm]

lemma sum_norm_amp_le (k : ℕ) (X : ℝ) {Q : ℝ} (hQ : 0≤Q) :
    (∑ u∈centers Q,‖amp k X u‖)≤Q := by
  rw [sum_centers]
  calc
    _ ≤ ∑ q∈Erdos10.GRH.Qset Q,(1:ℝ) := by
      apply sum_le_sum
      intro q hq
      have hq₀ : 0<q := (Erdos10.GRH.mem_Qset hQ |>.mp hq).1
      have hφ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq₀
      calc
        _ ≤ ∑ _∈Erdos10.GRH.cop q,1/(q.totient:ℝ) :=
          sum_le_sum (fun b _ => (norm_amp_le k X (q,b)).trans (Erdos10.GRH.abs_cq_le q))
        _ = _ := by rw [sum_const,nsmul_eq_mul,cop_card_eq_totient]; field_simp
    _ = ((Erdos10.GRH.Qset Q).card:ℝ) := by simp
    _ ≤ (⌊Q⌋₊:ℝ) := by
      exact_mod_cast (show (Erdos10.GRH.Qset Q).card≤⌊Q⌋₊ by
        simpa [Erdos10.GRH.Qset] using card_le_card (filter_subset Odd (Icc 1 ⌊Q⌋₊)))
    _ ≤ Q := Nat.floor_le hQ

lemma LambdaQ_eq_odd_spectrum (Q : ℝ) {m : ℕ} (hm : Odd m) :
    (LambdaQ Q m:ℂ)=2*∑ u∈centers Q,(Erdos10.GRH.cq u.1:ℂ)*phase ((m:ℝ)*freq u) := by
  rw [LambdaQ,if_pos hm,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_sum,sum_centers]
  congr 1
  apply sum_congr rfl
  intro q hq
  have he : (ArithmeticFunction.moebius q:ℝ)*ramanujanSum q m/(q.totient:ℝ)=Erdos10.GRH.cq q*ramanujanSum q m := by
    unfold Erdos10.GRH.cq
    ring
  rw [he,Complex.ofReal_mul,← Erdos10.GRH.ramanujan_complex,Finset.mul_sum]
  simp only [ee_phase,freq]

/-- On the original odd target window, the original `RQ` is exactly this finite spectrum. -/
theorem model_spectrum {k : ℕ} (hk : 0<k) {δ X : ℝ} (hX : 4*(k:ℝ)≤X) {n : ℕ} (hn : n∈targets X) :
    (fixedRQNorm k δ X n:ℂ)=2*∑ u∈centers (X^((1:ℝ)/4-δ)),amp k X u*phase ((n:ℝ)*freq u) := by
  let Q := X^((1:ℝ)/4-δ)
  let L := Lx k X
  have hkn : 0≤(k:ℝ) := Nat.cast_nonneg _
  have hX₀ : 0≤X := by linarith
  obtain ⟨hn₁,_,hn₂⟩ := (mem_prWindow_targets hX₀).mp hn
  have hterm (a : Fin k→Fin L) : (LambdaQ Q (n-sa a):ℂ)=
      2*∑ u∈centers Q,(Erdos10.GRH.cq u.1:ℂ)*phase ((n:ℝ)*freq u)*phase ((sa a:ℝ)*(-freq u)) := by
    have hsa : (sa a:ℝ)≤X/4 := tupleShift_le_quarter hk hX a
    have hsn : sa a≤n := by exact_mod_cast (show (sa a:ℝ)≤n by linarith)
    rw [LambdaQ_eq_odd_spectrum Q (Nat.Odd.sub_even hsn hn₂ (sa_even a))]
    congr 1
    apply sum_congr rfl
    intro u hu
    rw [Nat.cast_sub hsn,show ((n:ℝ)-(sa a:ℝ))*freq u=(n:ℝ)*freq u+(sa a:ℝ)*(-freq u) by ring,phase_add,mul_assoc]
  unfold fixedRQNorm RQ
  rw [sum_tupleShifts,fixedTupleCount_eq,Complex.ofReal_div,Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_natCast]
  change ((∑ a : Fin k→Fin L,(LambdaQ Q (n-sa a):ℂ))/(L:ℂ)^k)=_
  simp_rw [hterm,←Finset.mul_sum]
  rw [Finset.sum_comm,mul_div_assoc,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro u hu
  rw [← Finset.mul_sum,mul_div_assoc,← dyadic_pow,← dyadic_star,amp]
  ring

end FixedRQ
end
end Erdos10.Explicit.Signed
