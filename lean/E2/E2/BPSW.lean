import E2.SparseCheck

/-!
# BPSW probable-prime test, kernel-reducible

Strong base-2 Miller–Rabin (`mr2`) and the strong Lucas test with Selfridge's method A
(`slucas`: `D ∈ {5, −7, 9, −11, …}` the first with `(D/n) = −1`, `P = 1`, `Q = (1 − D)/4`), written with
structural recursion (fuel = bit length) so that `decide +kernel` evaluates them with the kernel's
GMP arithmetic. `bpsw n = (n odd, n > 2, mr2 n, slucas n)`. This mirrors code B of the F2 report
(`crosscheck_B.py`); `bpsw` is a definition (a probable-prime predicate), not a primality proof.
-/

namespace Erdos10.E2.BPSW

open Erdos10.E2.Sparse

/-- Bit length bound: `2^(nbits n) > n` (fuel). -/
def nbits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, n => if n = 0 then 0 else nbits fuel (n / 2) + 1

/-- `n = d·2^s`, `d` odd (for `n > 0`); returns `(s, d)`. -/
def twoAdic : ℕ → ℕ → ℕ × ℕ
  | 0, n => (0, n)
  | fuel + 1, n => if n % 2 = 0 ∧ n ≠ 0 then
      let r := twoAdic fuel (n / 2); (r.1 + 1, r.2) else (0, n)

/-- Repeated squaring: is `x^{2^r} ≡ n − 1` for some `r < k`? -/
def sqChain (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, x => x = n - 1 || sqChain n k (x * x % n)

/-- Strong base-2 Miller–Rabin. -/
def mr2 (n : ℕ) : Bool :=
  let f := nbits (n + 1) n + 1
  let sd := twoAdic f (n - 1)
  let x := pm 2 n f sd.2
  x = 1 || sqChain n sd.1 x

/-- Jacobi symbol `(a/n)` for odd `n > 0`, as `1`, `-1` or `0` (binary algorithm, fuel). -/
def jac : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, _, _ => 0
  | fuel + 1, a, n, t =>
    if a = 0 then (if n = 1 then t else 0)
    else if a % 2 = 0 then
      jac fuel (a / 2) n (if n % 8 = 3 ∨ n % 8 = 5 then -t else t)
    else
      -- swap
      let t' := if a % 4 = 3 ∧ n % 4 = 3 then -t else t
      jac fuel (n % a) a t'

def jacobi (a n : ℕ) : ℤ := jac (4 * (nbits (n + 1) n + 2)) (a % n) n 1

/-- `D mod n` for the integer `D`. -/
def zmod (D : ℤ) (n : ℕ) : ℕ := (D % (n : ℤ)).toNat

/-- Selfridge: the `k`-th candidate `D_k = (−1)^k (2k + 5)`. -/
def Dk (k : ℕ) : ℤ := if k % 2 = 0 then (2 * k + 5 : ℕ) else -((2 * k + 5 : ℕ) : ℤ)

/-- First `D_k` with `(D/n) = −1`; `none` if some `(D/n) = 0` with `|D| ≠ n` or fuel runs out. -/
def selfridge (n : ℕ) : ℕ → ℕ → Option ℤ
  | 0, _ => none
  | fuel + 1, k =>
    let D := Dk k
    let j := jacobi (zmod D n) n
    if j = -1 then some D
    else if j = 0 ∧ D.natAbs ≠ n then none
    else selfridge n fuel (k + 1)

/-- Halving mod odd `n`. -/
def half (n x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else (x + n) / 2

/-- `(U_e, V_e, Q^e) mod n` for `e < 2^k` (`P = 1`; `Dm = D mod n`, `Qm = Q mod n`). -/
def luc (n Dm Qm : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0, 2 % n, 1 % n)
  | k + 1, e =>
    let r := luc n Dm Qm k (e / 2)
    let U := r.1 * r.2.1 % n
    let V := (r.2.1 * r.2.1 + 2 * (n - r.2.2)) % n
    let Qk := r.2.2 * r.2.2 % n
    if e % 2 = 1 then
      (half n ((U + V) % n) % n, half n ((Dm * U + V) % n) % n, Qk * Qm % n)
    else (U, V, Qk)

/-- `V_{d 2^r} ≡ 0` for some `r < k`, continuing from `(V, Q^d)`. -/
def vChain (n : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, V, Qk => V = 0 || vChain n k ((V * V + 2 * (n - Qk)) % n) (Qk * Qk % n)

/-- Strong Lucas probable-prime test (Selfridge method A). -/
def slucas (n : ℕ) : Bool :=
  match selfridge n 200 0 with
  | none => false
  | some D =>
    let Dm := zmod D n
    let Qm := zmod ((1 - D) / 4) n
    let f := nbits (n + 2) (n + 1) + 1
    let sd := twoAdic f (n + 1)
    let r := luc n Dm Qm f sd.2
    r.1 = 0 || vChain n sd.1 r.2.1 r.2.2

/-- **BPSW probable prime.** -/
def bpsw (n : ℕ) : Bool := n % 2 = 1 && 2 < n && mr2 n && slucas n

end Erdos10.E2.BPSW
