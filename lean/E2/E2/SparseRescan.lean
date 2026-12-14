import E2.SparseMin

/-!
# Theorem 5.8: the minimality rescans (definitions)

`rescanZ L`: every one-zero candidate `2^L − 1 − 2^j`, `1 ≤ j ≤ L − 2`, carries a compositeness
certificate (`comp`); `rescanW L`: every three-one candidate `2^(L−1) + 2^a + 1`, `1 ≤ a ≤ L − 2`.
`zL2`, `wL4`: the lengths with `z(L) = 2`, resp. `w(L) = 4`, in the witness table.
-/

namespace Erdos10.E2.BPSW

def rescanZ (L : ℕ) : Bool := (List.range' 1 (L - 2)).all fun j => comp (2 ^ L - 1 - 2 ^ j)

def rescanW (L : ℕ) : Bool := (List.range' 1 (L - 2)).all fun a => comp (2 ^ (L - 1) + 2 ^ a + 1)

def zL2 : List ℕ := (tabAll.filter fun x => x.2.1.length == 2).map (·.1)

def wL4 : List ℕ := (tabAll.filter fun x => x.2.2.length == 2).map (·.1)

end Erdos10.E2.BPSW
