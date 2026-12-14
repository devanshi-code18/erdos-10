/-!
# Executable core for the Δ₁₀ certificate (no Mathlib)

This module holds the definitions that are evaluated by `native_decide` in `E6/Delta10`: the carry
table for `D_K(b)`. It is compiled to native code (`precompileModules`), so that evaluation does not
go through the interpreter. Every definition here is related to its mathematical meaning by kernel
theorems in `E6/Delta10/Carry.lean`.
-/

namespace Erdos10.Delta10

/-- `∑_{i < n} f i`. -/
def sumRange (n : Nat) (f : Nat → Nat) : Nat :=
  match n with
  | 0 => 0
  | n + 1 => sumRange n f + f n

/-- `n!`. -/
def factC : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factC n

/-- `C(n, k)`. -/
def chooseC (n k : Nat) : Nat := if k ≤ n then factC n / (factC k * factC (n - k)) else 0

/-- Index of `(A, A', c)` with `A, A' ≤ K`, `|c| ≤ K`. -/
def idx (K A A' : Nat) (c : Int) : Nat := (A * (K + 1) + A') * (2 * K + 1) + (c + K).toNat

def tabSize (K : Nat) : Nat := (K + 1) * (K + 1) * (2 * K + 1)

def decA (K i : Nat) : Nat := i / (2 * K + 1) / (K + 1)
def decA' (K i : Nat) : Nat := i / (2 * K + 1) % (K + 1)
def decC (K i : Nat) : Int := ((i % (2 * K + 1) : Nat) : Int) - K

/-- The domain `A, A' ≤ K`, `|c| ≤ K`. -/
def inDomB (K A A' : Nat) (c : Int) : Bool :=
  decide (A ≤ K) && decide (A' ≤ K) && decide (-(K : Int) ≤ c) && decide (c ≤ K)

/-- Lookup with `0` outside the domain. -/
def look (K : Nat) (t : Array Nat) (A A' : Nat) (c : Int) : Nat :=
  if inDomB K A A' c then t.getD (idx K A A' c) 0 else 0

/-- One step of the carry recursion. -/
def stepF (f : Nat → Nat → Int → Nat) (A A' : Nat) (c : Int) : Nat :=
  sumRange (A + 1) (fun s => sumRange (A' + 1) (fun s' =>
    chooseC A s * chooseC A' s' *
      (if ((s : Int) - s' + c) % 2 = 0 then f (A - s) (A' - s') (((s : Int) - s' + c) / 2) else 0)))

/-- `tab K n` tabulates `G (n+1)` on the domain. -/
def tab (K : Nat) : Nat → Array Nat
  | 0 => Array.ofFn (n := tabSize K) (fun i =>
      if ((decA K i : Int) + decC K i = decA' K i) then 1 else 0)
  | n + 1 =>
    let t := tab K n
    Array.ofFn (n := tabSize K) (fun i => stepF (look K t) (decA K i) (decA' K i) (decC K i))

/-- `D_K(b)` from the table. -/
def DKv (K b : Nat) : Nat := look K (tab K (b - 1)) K K 0

/-- All of `D_K(1), …, D_K(B)` in one pass. -/
def DKlist (K B : Nat) : List Nat :=
  (go B (tab K 0) []).reverse
where
  go : Nat → Array Nat → List Nat → List Nat
    | 0, _, acc => acc
    | n + 1, t, acc =>
      go n (Array.ofFn (n := tabSize K) (fun i => stepF (look K t) (decA K i) (decA' K i) (decC K i)))
        (look K t K K 0 :: acc)

end Erdos10.Delta10

namespace Erdos10.Delta10

/-! ## The head: cyclic energies by a Kronecker power -/

/-- The multiplicative order of `2` modulo `d` (for odd `d ≥ 3`), by search; `0` if not found
within `d` steps. -/
def ordC (d : Nat) : Nat :=
  go d 1 (2 % d)
where
  go : Nat → Nat → Nat → Nat
    | 0, _, _ => 0
    | fuel + 1, j, x => if x = 1 then j else go fuel (j + 1) (x * 2 % d)

/-- The orbit of `2` modulo `d` as a membership table: `mem[x]` iff `x = 2^j mod d` for some `j < T`. -/
def orbitMem (d T : Nat) : Array Bool :=
  go T 1 (Array.replicate d false)
where
  go : Nat → Nat → Array Bool → Array Bool
    | 0, _, a => a
    | n + 1, x, a => go n (x * 2 % d) (a.set! x true)

/-- `∑_{r < n} [mem (lo + r)] 2^{w r}`, by halving. -/
def kronDC (w : Nat) (mem : Array Bool) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, lo => if mem.getD lo false then 1 else 0
  | n + 2, lo =>
    let h := (n + 2) / 2
    kronDC w mem h lo + (kronDC w mem (n + 2 - h) (lo + h) <<< (w * h))
decreasing_by all_goals omega

/-- One folding step modulo `2^m - 1`. -/
def foldM (m z : Nat) : Nat := (z &&& (2 ^ m - 1)) + (z >>> m)

/-- Multiplication modulo `2^m - 1` (a representative, not reduced). -/
def mulM (m x y : Nat) : Nat := foldM m (foldM m (x * y))

/-- `x^k` modulo `2^m - 1` (a representative), by binary powering. -/
def powM (m x : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 =>
    let y := powM m x ((k + 1) / 2)
    let y2 := mulM m y y
    if (k + 1) % 2 = 0 then y2 else mulM m y2 x
decreasing_by all_goals omega

/-- Sum of the squares of the `n` base-`2^w` digits of `Y`, by halving. -/
def dss (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | 1, Y => (Y &&& (2 ^ w - 1)) ^ 2
  | n + 2, Y =>
    let h := (n + 2) / 2
    dss w h (Y &&& (2 ^ (w * h) - 1)) + dss w (n + 2 - h) (Y >>> (w * h))
decreasing_by all_goals omega

/-- Digit width with `T^K < 2^w`. -/
def width (K T : Nat) : Nat := K * (Nat.log2 T + 1) + 1

/-- The cyclic energy `#{(a, a') ∈ ([0,T)^K)² : ∑ 2^{a_i} ≡ ∑ 2^{a'_i} (mod d)}`, `T = ord_d 2`. -/
def ecyc (K d : Nat) : Nat :=
  let T := ordC d
  let w := width K T
  let P := kronDC w (orbitMem d T) d 0
  let Y := powM (w * d) P K % (2 ^ (w * d) - 1)
  dss w d Y

end Erdos10.Delta10

namespace Erdos10.Delta10

/-! ## The head sum -/

/-- Squarefree test (`n ≥ 1`): no `d ∈ [2, n]` with `d² ∣ n`. -/
def sqfreeC (n : Nat) : Bool := go n 2
where
  go : Nat → Nat → Bool
    | 0, _ => true
    | fuel + 1, d => if n < d * d then true else if n % (d * d) = 0 then false else go fuel (d + 1)

/-- Euler's totient by counting. -/
def totC (n : Nat) : Nat := sumRange n (fun m => if Nat.gcd m n = 1 then 1 else 0)

/-- Is `e` an odd squarefree number `> 1`? -/
def goodC (e : Nat) : Bool := e % 2 == 1 && decide (1 < e) && sqfreeC e

/-- `∑_{d ∣ e, d < e} f d`. -/
def sumProperDiv (e : Nat) (f : Nat → Int) : Int :=
  go e 0
where
  go : Nat → Int → Int
    | 0, acc => acc
    | d + 1, acc => go d (if d + 1 < e ∧ e % (d + 1) = 0 then acc + f (d + 1) else acc)

/-- The table `Pn[d] = P(d) · T_d^{2K}` for `d ≤ hi` with `d = 1` or `d` good and (`3d ≤ hi` or
`lo ≤ d`); other entries `0`. Here `P(d) = ∑_{m unit} |φ_d(m)|^{2K}`. -/
def pnTable (K lo hi : Nat) : Array Int :=
  go hi (Array.replicate (hi + 1) 0)
where
  go : Nat → Array Int → Array Int
    | 0, a => a
    | n + 1, a =>
      let d := hi + 1 - (n + 1)
      let v : Int :=
        if d = 1 then 1
        else if goodC d && (decide (3 * d ≤ hi) || decide (lo ≤ d)) then
          let T := ordC d
          (d * ecyc K d : Int) - sumProperDiv d (fun d' => a.getD d' 0 * ((T / ordC' d') ^ (2 * K) : Nat))
        else 0
      go n (a.set! d v)
  ordC' (d : Nat) : Nat := if d = 1 then 1 else ordC d

/-- `⌈S x / y⌉` for `x ≥ 0`, `y > 0`. -/
def ceilDiv (x : Int) (y : Nat) : Nat := ((x.toNat + y - 1) / y)

/-- The scaled head sum over good `e ∈ [lo, hi]`: `∑ ⌈S · P(e) / φ(e)²⌉`, `S = 10^22`. -/
def headShard (K lo hi : Nat) : Nat :=
  let a := pnTable K lo hi
  sumRange (hi + 1) (fun e =>
    if lo ≤ e ∧ goodC e then
      ceilDiv (10 ^ 22 * a.getD e 0) ((ordC e) ^ (2 * K) * totC e ^ 2)
    else 0)

end Erdos10.Delta10
