/-!
# Head minima (paper Corollary 10.7): the computational core

Core-only module (no Mathlib), compiled (`precompileModules`), so that `native_decide`
downstream runs native code.

* `tab Λ q`: the residues `(2^x + 2^y + 2^z) % q` of all ordered triples `(x, y, z) ∈ [0, Λ)^3`,
  at index `(x Λ + y) Λ + z`.
* `hist m T alive`: the histogram of `T[i] % m` over the indices `i ∈ alive` (`m = q` gives the exact
  residue histogram; a smaller `m` gives an upper bound for the kill counts, used for very large `q`).
* `mk m T alive`: its maximum, an upper bound for the number of alive triples one residue can remove.
* `check target tabs alive`: branch and bound over the residue choices at the primes of `tabs`
  (entries `(q, m, T)`). A node is closed when `target + ∑_{remaining} mk ≤ #alive` (union bound).
  Otherwise the first remaining prime is split over all its residues `v < q` (only when `m = q`;
  residues hit by no alive triple are covered by one call on the unchanged alive set).
  Soundness: `E2/HeadsBB.lean`.
-/

namespace HeadsCore

/-- `2^x % q` for `x < Λ`. -/
def powTab (Λ q : Nat) : Array Nat := Array.ofFn (n := Λ) fun x => 2 ^ x.val % q

/-- Residues of all ordered triple sums modulo `q`. -/
def tab (Λ q : Nat) : Array Nat :=
  let p := powTab Λ q
  Array.ofFn (n := Λ * Λ * Λ) fun i =>
    (p[i.val / (Λ * Λ)]! + p[i.val / Λ % Λ]! + p[i.val % Λ]!) % q

/-- Histogram of `T[i] % m`, `i ∈ alive`, on `[0, m)`. -/
def hist (m : Nat) (T alive : Array Nat) : Array Nat :=
  alive.foldl (fun h i => h.modify (T[i]! % m) (· + 1)) (Array.replicate m 0)

/-- The largest histogram entry. -/
def mk (m : Nat) (T alive : Array Nat) : Nat := (hist m T alive).foldl max 0

/-- Sum of the kill bounds over the remaining primes. -/
def bnd (tabs : List (Nat × Nat × Array Nat)) (alive : Array Nat) : Nat :=
  tabs.foldl (fun acc qt => acc + mk qt.2.1 qt.2.2 alive) 0

/-- Branch and bound. -/
def check (target : Nat) : List (Nat × Nat × Array Nat) → Array Nat → Bool
  | [], alive => decide (target ≤ alive.size)
  | (q, m, T) :: rest, alive =>
    if target + bnd ((q, m, T) :: rest) alive ≤ alive.size then true
    else if m != q then false
    else
      let h := hist q T alive
      (List.range q).all (fun v => if h[v]! == 0 then true else check target rest (alive.filter (fun i => T[i]! != v)))
        && ((List.range q).all (fun v => h[v]! != 0) || check target rest alive)

/-- The tables for a list of primes; histograms modulo `min q M` (exact for `q ≤ M`). -/
def tabs (Λ M : Nat) (ps : List Nat) : List (Nat × Nat × Array Nat) :=
  ps.map fun q => (q, min q M, tab Λ q)

/-! ## Compression of the residues of a very large prime

For a prime `q` larger than the number of triples, the residues are replaced by their ranks among
the distinct residues (`D` strictly increasing, `D[T'[i]] = T[i]`), which keeps the kill counts exact
with histograms of size `#D`. The relabelling is verified (`verifyComp`), not trusted. -/

/-- Remove adjacent duplicates. -/
def dedupSorted (a : Array Nat) : Array Nat :=
  a.foldl (fun acc x => if acc.size > 0 && acc.back! == x then acc else acc.push x) #[]

/-- Binary search for `x` in the strictly increasing `D` (returns an index; correctness is verified). -/
def rankOf (D : Array Nat) (x : Nat) : Nat := Id.run do
  let mut lo := 0
  let mut hi := D.size
  for _ in [0:64] do
    if lo + 1 < hi then
      let mid := (lo + hi) / 2
      if x < D[mid]! then hi := mid else lo := mid
  return lo

/-- Sorted distinct residues and the rank table. -/
def compress (T : Array Nat) : Array Nat × Array Nat :=
  let D := dedupSorted (T.qsort (· < ·))
  (D, T.map (rankOf D))

/-- Verification of a relabelling. -/
def verifyComp (T D T' : Array Nat) : Bool :=
  decide (0 < D.size) && T'.size == T.size &&
  (List.range T.size).all (fun i => decide (T'[i]! < D.size) && D[T'[i]!]! == T[i]!) &&
  (List.range (D.size - 1)).all (fun j => decide (D[j]! < D[j + 1]!))

/-- Tables with compression above `cap`: exact residues for `q ≤ cap`, ranks otherwise. -/
def tabsC (Λ cap : Nat) (ps : List Nat) : List (Nat × Nat × Array Nat) :=
  ps.map fun q => if q ≤ cap then (q, q, tab Λ q) else
    let c := compress (tab Λ q)
    (q, c.1.size, c.2)

/-- All relabellings of `tabsC` verified, and the rank ranges below the primes. -/
def verifyAll (Λ cap : Nat) (ps : List Nat) : Bool :=
  ps.all fun q => if q ≤ cap then true else
    let T := tab Λ q
    let c := compress T
    verifyComp T c.1 c.2 && decide (c.1.size < q) && decide (T.size = Λ * Λ * Λ)

end HeadsCore
