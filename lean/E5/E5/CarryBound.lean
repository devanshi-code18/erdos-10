import E5.CarryCore
import E5.CarryWitness

/-! # The explicit 0.2347 binary budget -/

namespace E5.Carry

/-- For every sufficiently large `n` there is a prime in `(7n/8,n]` so that `n-p` has at most
`0.2347 log₂ n` ones, from the uniform dyadic character estimate. -/
theorem carryBound_02347_of_charPNT (hG : E5.Cyl.GRHchar2) : CarryBound (2347/10000) := by
  apply carryBound_of_primeChar (u := 91/1000) (ρ := 16023/50000) (η := 1/100000)
    (dyadicPrimeCharInterval_of_grhchar2 hG) <;> norm_num
  · have he := carryEntropy_091
    linarith only [he]
  · norm_num [carryRate]

private lemma sum_shift_exponents (l : List ℕ) :
    (l.map (fun j => (2:ℕ)^(j+1))).sum = 2*(l.map (fun j => (2:ℕ)^j)).sum := by
  induction l with
  | nil => simp
  | cons j l ih => rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,pow_succ]; ring

/-- Every nonnegative integer is a sum of exactly its binary weight many powers of two. -/
theorem exists_binary_exponents (m : ℕ) :
    ∃ l : List ℕ, l.length=E4.wt m ∧ (l.map (fun j => (2:ℕ)^j)).sum=m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨[], by simp [E4.wt_zero]⟩
    let d := m/2
    have hd : d < m := Nat.div_lt_self hm (by decide)
    obtain ⟨l,hl,hls⟩ := ih d hd
    let l' := l.map (·+1)
    have hlen : l'.length=E4.wt d := by simp [l',hl]
    have hsum : (l'.map (fun j => (2:ℕ)^j)).sum=2*d := by
      dsimp only [l']
      rw [List.map_map]
      change (l.map (fun j => (2:ℕ)^(j+1))).sum=2*d
      rw [sum_shift_exponents,hls]
    have hr : m%2+2*d=m := Nat.mod_add_div m 2
    have hwt : E4.wt m=m%2+E4.wt d := E4.wt_def m
    by_cases hz : m%2=0
    · exact ⟨l',by omega,by omega⟩
    · have h1 : m%2=1 := by omega
      refine ⟨0::l', ?_,?_⟩
      · simp only [List.length_cons,hlen]; omega
      · simp only [List.map_cons,List.sum_cons,pow_zero,hsum]; omega

/-- The same conclusion in prime-plus-powers form, with repetitions permitted. -/
theorem eventually_prime_add_powers_02347 (hG : E5.Cyl.GRHchar2) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∃ (p : ℕ) (l : List ℕ), p.Prime ∧ 7*n < 8*p ∧
      n=p+(l.map (fun j => (2:ℕ)^j)).sum ∧ (l.length:ℝ) ≤ (2347/10000:ℝ)*Real.logb 2 (n:ℝ) := by
  obtain ⟨N,hN⟩ := carryBound_02347_of_charPNT hG
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨p,hp,hwin,hpn,hwt⟩ := hN n hn
  obtain ⟨l,hl,hs⟩ := exists_binary_exponents (n-p)
  exact ⟨p,l,hp,hwin,by omega,by simpa only [hl] using hwt⟩

end E5.Carry
