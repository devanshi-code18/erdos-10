import E2.BPSW
import E2.SparseData

/-!
# Theorem 5.8: the BPSW witnesses (definitions and the per-entry check)

`zNum L js = 2^L − 1 − Σ_{j∈js} 2^j`, `wNum L js = 2^(L−1) + Σ_{j∈js} 2^j + 1`; `ones L n` counts the
one bits among the lowest `L`. `okEntry (L, jz, jw)`: both numbers have exactly `L` bits, the first
has `#jz ≤ 2` zeros, the second `#jw + 2 ≤ 4` ones, and both pass `bpsw`.
-/

namespace Erdos10.E2.BPSW

/-- Number of one bits among the lowest `k`. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => n % 2 + ones k (n / 2)

def zNum (L : ℕ) (js : List ℕ) : ℕ := 2 ^ L - 1 - (js.map (2 ^ ·)).sum
def wNum (L : ℕ) (js : List ℕ) : ℕ := 2 ^ (L - 1) + (js.map (2 ^ ·)).sum + 1

/-- At most two positions, increasing, inside `[1, L − 2]`. -/
def posOK (L : ℕ) : List ℕ → Bool
  | [] => true
  | [a] => 1 ≤ a && a + 2 ≤ L
  | [a, b] => 1 ≤ a && a < b && b + 2 ≤ L
  | _ => false

def okZ (L : ℕ) (js : List ℕ) : Bool :=
  let n := zNum L js
  posOK L js && 2 ^ (L - 1) ≤ n && n < 2 ^ L && bpsw n

def okW (L : ℕ) (js : List ℕ) : Bool :=
  let n := wNum L js
  posOK L js && 2 ^ (L - 1) ≤ n && n < 2 ^ L && bpsw n

def okEntry (x : ℕ × List ℕ × List ℕ) : Bool := okZ x.1 x.2.1 && okW x.1 x.2.2

end Erdos10.E2.BPSW
