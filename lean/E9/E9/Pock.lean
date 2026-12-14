import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Primality.Lucas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Pocklington primality certificates, checked by kernel reduction

`pockCheck n a fs`: with `F = fs.prod`, `F ∣ n - 1`, `n < F²`, `a^(n-1) ≡ 1 (mod n)` and
`gcd(a^((n-1)/p) - 1, n) = 1` for every `p ∈ fs`. If every `p ∈ fs` is prime, `n` is prime
(`prime_of_pockCheck`, Pocklington's criterion). `checkCerts` runs a list of such certificates, each
using only `2` and primes certified earlier in the list (`prime_of_checkCerts`). Modular powers use
Mathlib's kernel-efficient `Mathlib.Tactic.Primality.powMod` (`powMod_def : powMod b e m = b ^ e % m`).
-/

namespace Erdos10.E9.Pock

open Mathlib.Tactic.Primality (powMod powMod_def)

/-- Pocklington's criterion, as a Boolean check. -/
def pockCheck (n a : ℕ) (fs : List ℕ) : Bool :=
  2 < n && (n - 1) % fs.prod == 0 && decide (n < fs.prod * fs.prod) && powMod a (n - 1) n == 1 &&
    fs.all fun p => Nat.gcd (powMod a ((n - 1) / p) n + n - 1) n == 1

theorem mem_of_dvd_prod {q : ℕ} (hq : q.Prime) :
    ∀ L : List ℕ, (∀ f ∈ L, f.Prime) → q ∣ L.prod → q ∈ L
  | [], _, h => by simp at h; exact absurd h hq.ne_one
  | f :: L, hL, h => by
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · exact List.mem_cons.mpr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (hL f (by simp))).mp h1))
    · exact List.mem_cons_of_mem _
        (mem_of_dvd_prod hq L (fun g hg => hL g (List.mem_cons_of_mem _ hg)) h1)

/-- `x ≡ a^e (mod r)` for `x = powMod a e n` and `r ∣ n`. -/
theorem cast_powMod {r n : ℕ} (hr : r ∣ n) (a e : ℕ) :
    ((powMod a e n : ℕ) : ZMod r) = (a : ZMod r) ^ e := by
  rw [powMod_def, ← Nat.cast_pow]
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.mod_mod_of_dvd _ hr)

theorem prime_of_pockCheck {n a : ℕ} {fs : List ℕ} (hfs : ∀ p ∈ fs, p.Prime)
    (h : pockCheck n a fs = true) : n.Prime := by
  simp only [pockCheck, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hn, hdvd⟩, hlt⟩, hpow⟩, hgcd⟩ := h
  by_contra hnp
  set F := fs.prod with hF
  set N := n - 1 with hN
  set r := n.minFac with hr
  have hn0 : 0 < n := by omega
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  have := Fact.mk hrp
  have hrn : r ∣ n := Nat.minFac_dvd n
  have hrsq : r ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
  set b : ZMod r := (a : ZMod r) with hb
  have hbN : b ^ N = 1 := by
    have := cast_powMod hrn a N
    rw [hpow] at this; rw [hb, ← this]; simp
  have hNpos : 0 < N := by omega
  have hb0 : b ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at hbN; exact zero_ne_one hbN
  set o := orderOf b with ho
  have hoN : o ∣ N := orderOf_dvd_of_pow_eq_one hbN
  have hFN : F ∣ N := Nat.dvd_of_mod_eq_zero hdvd
  -- for p ∈ fs, b^(N/p) ≠ 1
  have hne : ∀ p ∈ fs, b ^ (N / p) ≠ 1 := by
    intro p hp h1
    have hg := hgcd p hp
    have hx := cast_powMod hrn a (N / p)
    have : r ∣ powMod a (N / p) n + n - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hle : 1 ≤ powMod a (N / p) n + n := by omega
      rw [Nat.cast_sub hle, Nat.cast_add, hx, ← hb, h1, (ZMod.natCast_eq_zero_iff _ _).mpr hrn]
      simp
    have := Nat.dvd_gcd this hrn
    rw [hg] at this
    exact hrp.one_lt.ne' (Nat.dvd_one.mp this)
  -- F coprime to N / o
  have hcop : Nat.Coprime F (N / o) := by
    apply Nat.coprime_of_dvd
    intro s hs hsF hsNo
    have hsfs : s ∈ fs := mem_of_dvd_prod hs fs hfs hsF
    obtain ⟨t, ht⟩ := hsNo
    have hNo : N = o * (N / o) := (Nat.mul_div_cancel' hoN).symm
    have hNs : N / s = o * t := by
      rw [hNo, ht, show o * (s * t) = s * (o * t) by ring, Nat.mul_div_cancel_left _ hs.pos]
    apply hne s hsfs
    rw [hNs, pow_mul, pow_orderOf_eq_one, one_pow]
  have hFo : F ∣ o := by
    have : F ∣ o * (N / o) := by rwa [Nat.mul_div_cancel' hoN]
    exact hcop.dvd_of_dvd_mul_right this
  have hor : o ∣ r - 1 := ZMod.orderOf_dvd_card_sub_one hb0
  have hr2 := hrp.two_le
  have hFr : F ≤ r - 1 := Nat.le_of_dvd (by omega) (dvd_trans hFo hor)
  have hFr' : F < r := by omega
  have : F * F < r * r := Nat.mul_lt_mul'' hFr' hFr'
  rw [sq] at hrsq
  omega

/-- A list of certificates `(n, a, fs)`; each `p ∈ fs` must be `2` or certified earlier. -/
def checkCerts : List (ℕ × ℕ × List ℕ) → List ℕ → Bool
  | [], _ => true
  | (n, a, fs) :: rest, known =>
    (fs.all fun p => p == 2 || known.contains p) && pockCheck n a fs && checkCerts rest (n :: known)

theorem prime_of_checkCerts :
    ∀ (certs : List (ℕ × ℕ × List ℕ)) (known : List ℕ), (∀ p ∈ known, p.Prime) →
      checkCerts certs known = true → ∀ x ∈ known ++ certs.map (·.1), x.Prime
  | [], known, hk, _ => by simpa using hk
  | (n, a, fs) :: rest, known, hk, h => by
    simp only [checkCerts, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq,
      List.contains_iff_mem] at h
    obtain ⟨⟨hfs, hp⟩, hrest⟩ := h
    have hnp : n.Prime := prime_of_pockCheck (fun p hp' => by
      rcases hfs p hp' with rfl | hm
      · exact Nat.prime_two
      · exact hk p hm) hp
    have ih := prime_of_checkCerts rest (n :: known)
      (fun p hp' => by
        rcases List.mem_cons.mp hp' with rfl | hm
        · exact hnp
        · exact hk p hm) hrest
    intro x hx
    simp only [List.map_cons, List.mem_append, List.mem_cons] at hx
    apply ih
    simp only [List.mem_append, List.mem_cons]
    tauto

end Erdos10.E9.Pock
