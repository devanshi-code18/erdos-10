import E5.CarryMarkovSource

/-! # The pair carry automaton produces the low bits of the sum -/

namespace E5.Carry.Markov

open Finset

noncomputable section

private lemma sum_pow_succ_by_low_bit {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    (∑ w ∈ range (2^(r+1)), f w) =
      ∑ x : Fin 2, ∑ w ∈ range (2^r), f (2*w+(x:ℕ)) := by
  rw [pow_succ,mul_comm (2^r) 2,E4.sum_range_two_mul,Fin.sum_univ_two,Finset.sum_add_distrib]
  simp only [Fin.val_zero,Fin.val_one,add_zero]

private lemma sum_pair_pow_succ_by_low_bits (f : ℕ → ℕ → ℝ) (r : ℕ) :
    (∑ w₁ ∈ range (2^(r+1)), ∑ w₂ ∈ range (2^(r+1)), f w₁ w₂) =
      ∑ x : Fin 2, ∑ y : Fin 2, ∑ w₁ ∈ range (2^r), ∑ w₂ ∈ range (2^r),
        f (2*w₁+(x:ℕ)) (2*w₂+(y:ℕ)) := by
  rw [sum_pow_succ_by_low_bit]
  refine sum_congr rfl fun x _ => ?_
  calc
    _ = ∑ w₁ ∈ range (2^r), ∑ y : Fin 2, ∑ w₂ ∈ range (2^r), f (2*w₁+(x:ℕ)) (2*w₂+(y:ℕ)) :=
      sum_congr rfl fun w₁ _ => sum_pow_succ_by_low_bit (f (2*w₁+(x:ℕ))) r
    _ = _ := Finset.sum_comm

lemma pm_low_bit {d : ℕ} (S : BinarySource d) (s r w : ℕ) (x : Fin 2) :
    pm S s (r+1) (2*w+(x:ℕ)) = emit S.probOne s x * pm S (nextReg d s x) r w := by
  have hmod : (2*w+(x:ℕ))%2=(x:ℕ) := by omega
  have hdiv : (2*w+(x:ℕ))/2=w := by omega
  rw [pm,hmod,hdiv]

lemma low_sum_mod_step (r u v b : ℕ) :
    (2*u+2*v+b)%2^(r+1) = 2*((u+v+b/2)%2^r)+b%2 := by
  let B := (2:ℕ)^r
  let z := b%2
  let w := u+v+b/2
  have hB : 0<B := by dsimp [B]; positivity
  have hsmall : 2*(w%B)+z<2*B := by
    have hw : w%B<B := Nat.mod_lt _ hB
    have hz : z<2 := Nat.mod_lt _ (by norm_num)
    omega
  have h : 2*u+2*v+b=2*(w%B)+z+(2*B)*(w/B) := by
    have hw := Nat.mod_add_div w B
    have hb := Nat.mod_add_div b 2
    calc
      2*u+2*v+b = 2*w+z := by dsimp [w,z]; omega
      _ = 2*(w%B+B*(w/B))+z := by rw [hw]
      _ = _ := by ring
  rw [h,pow_succ,show (2:ℕ)^r*2=2*B by simp [B,mul_comm],Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]

/-- The exact finite pair law agrees with the reward sum of the carry automaton. -/
theorem pair_iter {d : ℕ} (S : BinarySource d) (φ : ℝ → ℝ) (r : ℕ) :
    ∀ (a : ℝ) (q : Fin (2 ^ d) × Fin (2 ^ d) × Fin 2),
      ∑ w₁ ∈ range (2 ^ r), ∑ w₂ ∈ range (2 ^ r),
        pm S q.1 r w₁ * pm S q.2.1 r w₂ * φ (a + (E4.wt ((w₁ + w₂ + q.2.2) % 2 ^ r) : ℝ)) =
      (jChain S).iter outReward r (fun x _ => φ x) a q := by
  induction r with
  | zero =>
    intro a q
    simp [pm,Nat.mod_one,E4.wt_zero]
  | succ r ih =>
    intro a q
    rw [sum_pair_pow_succ_by_low_bits,LChain.iter_succ,Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    let b := (x:ℕ)+(y:ℕ)+(q.2.2:ℕ)
    let s := (jChain S).next q (x,y)
    have hq1 : (s.1:ℕ)=nextReg d q.1 x := rfl
    have hq2 : (s.2.1:ℕ)=nextReg d q.2.1 y := rfl
    have hqc : (s.2.2:ℕ)=b/2 := rfl
    have hz : b%2<2 := Nat.mod_lt _ (by norm_num)
    have hs (w₁ w₂ : ℕ) :
        E4.wt (((2*w₁+(x:ℕ))+(2*w₂+(y:ℕ))+(q.2.2:ℕ))%2^(r+1)) =
        b%2 + E4.wt ((w₁+w₂+b/2)%2^r) := by
      rw [show (2*w₁+(x:ℕ))+(2*w₂+(y:ℕ))+(q.2.2:ℕ)=2*w₁+2*w₂+b by dsimp [b]; ring,
        low_sum_mod_step,E4.wt_two_mul_add _ _ hz]
    change _ = (jChain S).p q (x,y) * (jChain S).iter outReward r (fun z _ => φ z)
      (a+(b%2:ℕ)) s
    rw [← ih (a+(b%2:ℕ)) s]
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun w₁ _ => sum_congr rfl fun w₂ _ => ?_
    rw [pm_low_bit,pm_low_bit,hs,Nat.cast_add,hq1,hq2,hqc]
    change (emit S.probOne q.1 x * _) * (emit S.probOne q.2.1 y * _) * φ (a+(_+_)) =
      (emit S.probOne q.1 x * emit S.probOne q.2.1 y) * (_ * _ * φ (a+_+_))
    rw [← add_assoc]
    ring

end
end E5.Carry.Markov
