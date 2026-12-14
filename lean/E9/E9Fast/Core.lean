/-!
# Theorem 9.9 core evaluator (core Lean only, precompiled)

Computational definitions for the core check; their correctness is proved in `E9/CoreAlg.lean`.
This module imports nothing but core Lean so that `precompileModules` compiles it to native code
(about 40 times faster than the interpreter when evaluated from `E9/CoreMain.lean`).
-/

namespace Erdos10.E9Fast

/-- `σ` avoids the residues `R mod q`, `q = 3, 5, 7, 11`. -/
def accR (R σ : Nat) : Bool :=
  σ % 3 != R % 3 && σ % 5 != R % 5 && σ % 7 != R % 7 && σ % 11 != R % 11

/-- `2^e mod m` for `e < ℓ`. -/
def powArr (m ℓ : Nat) : Array Nat := Array.ofFn fun e : Fin ℓ => Nat.powMod 2 e.val m

/-- Histogram of the pair sums, indexed by `σ' * p + y`. -/
def h2core (p : Nat) (s u : Array Nat) (rl : List Nat) : Array Nat :=
  rl.foldl (fun A e₁ => rl.foldl (fun A e₂ =>
    A.modify (((s.getD e₁ 0 + s.getD e₂ 0) % 1155) * p + (u.getD e₁ 0 + u.getD e₂ 0) % p) (· + 1))
    A) (Array.replicate (1155 * p) 0)

/-- Triples with small sum `σ` and sum `ρ` modulo `p`, from the pair histogram. -/
def vfast (p : Nat) (H s u : Array Nat) (rl : List Nat) (σ ρ : Nat) : Nat :=
  rl.foldl (fun acc e₃ =>
    acc + H.getD (((σ + 1155 - s.getD e₃ 0) % 1155) * p + (ρ + p - u.getD e₃ 0) % p) 0) 0

/-- `Σ_{σ ∈ acc} V[σ]`. -/
def wsum (V : Array Nat) (acc : List Nat) : Nat := acc.foldl (fun t σ => t + V.getD σ 0) 0

/-- The accepted small sums for each `R < 1155`. -/
def accLists : Array (List Nat) :=
  Array.ofFn fun R : Fin 1155 => (List.range 1155).filter fun σ => accR R.val σ

/-- Orbit representatives under `ρ ↦ ρ g mod p`, with, for every `ρ < p`, a pair `(i, k)` such that
`ρ g^k ≡ reps[i]`. Computed by walking orbits; only the verified property `coverOK` is used. -/
def orbits (p g : Nat) : Array Nat × Array (Nat × Nat) := Id.run do
  let mut reps : Array Nat := #[]
  let mut cls : Array (Nat × Nat) := Array.replicate p (0, 0)
  let mut seen : Array Bool := Array.replicate p false
  for ρ in [0:p] do
    if !seen[ρ]! then
      let i := reps.size
      reps := reps.push ρ
      -- walk the orbit ρ, ρg, ρg², ... back to ρ; record steps-to-rep
      let mut path : Array Nat := #[]
      let mut x := ρ
      let mut fuel := p + 1
      while fuel > 0 do
        fuel := fuel - 1
        path := path.push x
        seen := seen.set! x true
        x := x * g % p
        if x == ρ then fuel := 0
      let n := path.size
      for j in [0:n] do
        cls := cls.set! path[j]! (i, (n - j) % n)
  return (reps, cls)

/-- Every `ρ < p` reaches its representative: `ρ g^k ≡ reps[i] (mod p)`. -/
def coverOK (p g : Nat) (reps : Array Nat) (cls : Array (Nat × Nat)) : Bool :=
  (List.range p).all fun ρ =>
    let c := cls.getD ρ (0, 0)
    c.1 < reps.size && (ρ * Nat.powMod g c.2 p) % p == reps.getD c.1 0

/-- For a core prime: the bound `max_ρ W(R, ρ)` for every `R < 1155` (as an array), computed as the
maximum over orbit representatives. -/
def wmaxArr (p ℓ : Nat) (reps : Array Nat) : Array Nat :=
  let s := powArr 1155 ℓ
  let u := powArr p ℓ
  let rl := List.range ℓ
  let H := h2core p s u rl
  reps.foldl (fun M ρ =>
    let V := Array.ofFn fun σ : Fin 1155 => vfast p H s u rl σ.val ρ
    Array.ofFn fun R : Fin 1155 => max (M.getD R.val 0) (wsum V (accLists.getD R.val []))) 
    (Array.replicate 1155 0)

/-- `#{x ∈ [0, 60)³ : accR R (S3 x 1155)}` for every `R`: the same evaluator with `p = 1`. -/
def acc60Arr : Array Nat :=
  let s := powArr 1155 60
  let u := powArr 1 60
  let rl := List.range 60
  let H := h2core 1 s u rl
  let V := Array.ofFn fun σ : Fin 1155 => vfast 1 H s u rl σ.val 0
  Array.ofFn fun R : Fin 1155 => wsum V (accLists.getD R.val [])

/-- One core prime `(p, ℓ)`: `0 < ℓ`, `60 ∣ ℓ`, `ℓ ∣ Λ`, `2^ℓ ≡ 1`, `p > 1`, orbit cover. -/
def primeOK (Λ p ℓ : Nat) : Bool :=
  let g := Nat.powMod 2 60 p
  let o := orbits p g
  decide (1 < p) && decide (0 < ℓ) && ℓ % 60 == 0 && Λ % ℓ == 0 && Nat.powMod 2 ℓ p == 1 % p &&
    coverOK p g o.1 o.2

/-- The whole core check: per-prime conditions and, for every `R < 1155`,
`Σ_p W_p(R) · D/d_p³ < Acc60(R) · D` with `d_p = ℓ_p/60` and `D = Π d_p³`. -/
def coreCheck (Λ : Nat) (C : List (Nat × Nat)) : Bool :=
  let W := C.map fun c => wmaxArr c.1 c.2 (orbits c.1 (Nat.powMod 2 60 c.1)).1
  let D := C.foldl (fun D c => D * (c.2 / 60) ^ 3) 1
  let A := acc60Arr
  (C.all fun c => primeOK Λ c.1 c.2) &&
    (List.range 1155).all fun R =>
      (List.zip C W).foldl (fun t cw => t + cw.2.getD R 0 * (D / (cw.1.2 / 60) ^ 3)) 0 <
        A.getD R 0 * D

end Erdos10.E9Fast
