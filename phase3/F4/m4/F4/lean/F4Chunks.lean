import F4Prime

/-! Memory-bounded prime certificates: the odd trial division of `checkPrimeOdd2` split into chunks of `K` blocks,
each chunk a separate declaration (so each kernel evaluation is small), combined by `checkPrimeOdd2_of_chunks`. -/

namespace Erdos10.F4

open FiniteCertificate (below mem_below)

def blockOK (p a : Nat) : Bool := (below 64).all (fun b => rowOK p (3 + 512 * (64 * a + b)) 256)

def rangeOK (p a0 k : Nat) : Bool := (below k).all (fun i => blockOK p (a0 + i))

theorem lt_of_mem_below : ∀ {x n : Nat}, x ∈ below n → x < n
  | _, 0, h => by simp [below] at h
  | x, n + 1, h => by
    simp only [below, List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := lt_of_mem_below h; omega

theorem checkPrimeOdd2_of_chunks {p K J : Nat} (hodd : p % 2 = 1)
    (h : ∀ j, j < J → rangeOK p (K * j) K = true) : checkPrimeOdd2 p (K * J) = true := by
  simp only [checkPrimeOdd2, Bool.and_eq_true, bne_iff_ne, ne_eq]
  refine ⟨by omega, ?_⟩
  apply List.all_eq_true.mpr
  intro a ha
  have haJ := lt_of_mem_below ha
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · subst h0; simp at haJ; exact absurd haJ (Nat.not_lt_zero _)
    · exact h0
  have hdecomp0 : K * (a / K) + a % K = a := Nat.div_add_mod a K
  have hj : a / K < J := by
    rcases Nat.lt_or_ge (a / K) J with h1 | h1
    · exact h1
    · have : K * J ≤ K * (a / K) := Nat.mul_le_mul_left K h1
      omega
  have hr := List.all_eq_true.mp (h (a / K) hj) (a % K) (mem_below (Nat.mod_lt a hK))
  have hdecomp : K * (a / K) + a % K = a := Nat.div_add_mod a K
  simp only [blockOK] at hr
  rwa [hdecomp] at hr

end Erdos10.F4
