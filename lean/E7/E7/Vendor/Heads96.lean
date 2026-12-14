import E7.Vendor.HeadsBig

/-!
# Paper Corollary 10.7, `Λ = 96`

Same method as `E2/HeadsBig.lean`; the prime `22253377` is compressed (ranks of its residues).
-/

namespace Erdos10.E6.Heads

open HeadsCore

/-! ## `Λ = 96` -/

def ps96 : List ℕ := [3, 5, 7, 13, 17, 241, 257, 97, 673, 193, 22253377, 65537]

set_option maxRecDepth 100000 in
theorem prime_22253377 : Nat.Prime 22253377 := by norm_num

theorem head_primes_96 (q : ℕ) (hq : q.Prime) :
    orderOf (2 : ZMod q) ∣ 96 ↔
      q ∈ ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ) := by
  rw [ord_dvd_iff, show 2 ^ 96 - 1 = [3, 3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377].prod by norm_num,
    prime_dvd_prod_iff q hq _ (by
      simp only [List.forall_mem_cons]
      exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
        by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, prime_22253377, by simp⟩)]
  simp

theorem cert_96 : check 244270 (tabsC 96 capM ps96) (Array.range (96 * 96 * 96)) = true := by
  native_decide

theorem verify_96 : verifyAll 96 capM ps96 = true := by
  native_decide

def r96 (q : ℕ) : ℕ :=
  if q = 3 then 1 else if q = 5 then 1 else if q = 7 then 0 else if q = 13 then 4 else if q = 17 then 1
  else if q = 97 then 4 else if q = 193 then 43 else if q = 241 then 240 else if q = 257 then 1
  else if q = 673 then 418 else if q = 65537 then 1 else if q = 22253377 then 65536 else 0

theorem attained_96 :
    ((Array.range (96 * 96 * 96)).toList.filter (good (tabs 96 capM ps96) r96)).length = 244270 := by
  native_decide

/-- **Corollary 10.7, `Λ = 96`**: minimum `244270/884736` (`u_96 = 0.27609`). -/
theorem heads_96 :
    (∀ r : ℕ → ℕ, 244270 ≤ ((Finset.univ : Finset (Fin 96 × Fin 96 × Fin 96)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card) ∧
    ∃ r : ℕ → ℕ, ((Finset.univ : Finset (Fin 96 × Fin 96 × Fin 96)).filter fun t =>
      ∀ q ∈ ({3, 5, 7, 13, 17, 97, 193, 241, 257, 673, 65537, 22253377} : Finset ℕ),
        (2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val) % q ≠ r q % q).card = 244270 :=
  heads_of_certC 96 capM 244270 (by norm_num) ps96 (by decide) _ (by decide) cert_96 verify_96 r96 attained_96

end Erdos10.E6.Heads
