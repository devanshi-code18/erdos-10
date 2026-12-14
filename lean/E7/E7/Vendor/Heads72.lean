import E7.Vendor.HeadsBig

/-!
# Paper Corollary 10.7, `Λ = 72`

Same method as `E2/HeadsBig.lean` (all primes below the compression cap).
-/

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## `Λ = 72` -/

def ps72 : List ℕ := [3, 5, 7, 13, 17, 19, 73, 37, 109, 241, 433, 38737]

theorem head_primes_72 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 72 ↔ q ∈ ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 72 - 1 = [3, 3, 3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by
      simp only [List.forall_mem_cons]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩)]
  simp

theorem cert_72 : check 94946 (tabsC 72 capM ps72) (Array.range (72 * 72 * 72)) = true := by
  native_decide

theorem verify_72 : verifyAll 72 capM ps72 = true := by
  native_decide

def r72 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 7 then 0 else if q = 13 then 4 else if q = 17 then 1
  else if q = 19 then 2 else if q = 37 then 5 else if q = 73 then 0 else if q = 109 then 93
  else if q = 241 then 240 else if q = 433 then 283 else if q = 38737 then 38481 else 0

theorem attained_72 :
    ((Array.range (72 * 72 * 72)).toList.filter (good (tabs 72 capM ps72) r72)).length = 94946 := by
  native_decide

/-- **Corollary 10.7, `Λ = 72`**: minimum `94946/373248` (`u_72 = 0.25438`). -/
theorem heads_72 :
    (∀ r : ℕ → ℕ, 94946 ≤ ((Finset.univ : Finset (Fin 72 × Fin 72 × Fin 72)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 72 × Fin 72 × Fin 72)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 19, 37, 73, 109, 241, 433, 38737} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 94946 :=
  heads_of_certC 72 capM 94946 (by norm_num) ps72 (by decide) _ (by decide) cert_72 verify_72 r72 attained_72

end Erdos10.E6.Heads
