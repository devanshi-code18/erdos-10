import E7.Vendor.HeadsBig

/-!
# Paper Corollary 10.7, `Λ = 80`

Same method as `E2/HeadsBig.lean`; the prime `4278255361` is compressed (ranks of its residues).
-/

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## `Λ = 80` -/

def ps80 : List ℕ := [3, 5, 11, 17, 31, 41, 257, 61681, 4278255361]

set_option maxRecDepth 100000 in
theorem prime_4278255361 : Nat.Prime 4278255361 := by norm_num

theorem head_primes_80 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 80 ↔ q ∈ ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 80 - 1 = [3, 5, 5, 11, 17, 31, 41, 257, 61681, 4278255361].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by
      simp only [List.forall_mem_cons]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, prime_4278255361, by simp⟩)]
  simp

theorem cert_80 : check 172694 (tabsC 80 capM ps80) (Array.range (80 * 80 * 80)) = true := by
  native_decide

theorem verify_80 : verifyAll 80 capM ps80 = true := by
  native_decide

def r80 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 11 then 2 else if q = 17 then 1 else if q = 31 then 5
  else if q = 41 then 23 else if q = 257 then 1 else if q = 61681 then 16 else if q = 4278255361 then 256 else 0

theorem attained_80 :
    ((Array.range (80 * 80 * 80)).toList.filter (good (tabs 80 capM ps80) r80)).length = 172694 := by
  native_decide

/-- **Corollary 10.7, `Λ = 80`**: minimum `172694/512000` (`u_80 = 0.33729`). -/
theorem heads_80 :
    (∀ r : ℕ → ℕ, 172694 ≤ ((Finset.univ : Finset (Fin 80 × Fin 80 × Fin 80)).filter fun t =>
      ∀ q ∈ ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 80 × Fin 80 × Fin 80)).filter fun t =>
      ∀ q ∈ ({3, 5, 11, 17, 31, 41, 257, 61681, 4278255361} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 172694 :=
  heads_of_certC 80 capM 172694 (by norm_num) ps80 (by decide) _ (by decide) cert_80 verify_80 r80 attained_80

end Erdos10.E6.Heads
