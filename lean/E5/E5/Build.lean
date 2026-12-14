import E5.Cert

/-!
# Untrusted builder for the certificate data

Nothing here is trusted: `certOK` re-checks everything. The entries are the least integers passing the
entry inequality (binary search); `h` comes from a floating-point power iteration, rounded to integers.
-/

namespace E5

/-- least `E ≤ S` with `S^{2pb} num^{pa} ≤ E^{2pb} den^{pa}` (binary search; `S` if none) -/
def entE (P : Params) (a : ℕ) : ℕ :=
  let v := val2 P a
  let num := v.1.toNat
  let den := v.2
  let ok : ℕ → Bool := fun E => P.S ^ (2 * P.pb) * num ^ P.pa ≤ E ^ (2 * P.pb) * den ^ P.pa
  let rec go (fuel lo hi : ℕ) : ℕ :=
    -- invariant: ok hi
    match fuel with
    | 0 => hi
    | fuel + 1 =>
      if lo + 1 ≥ hi then hi
      else
        let mid := (lo + hi) / 2
        if ok mid then go fuel lo mid else go fuel mid hi
  if ok 0 then 0 else go 80 0 P.S

def buildE (P : Params) : Array ℕ := Array.ofFn (n := 2 ^ P.m) (fun a => entE P a.val)

def powerIter (P : Params) (Ea : Array ℕ) (iters : ℕ) : Array Float :=
  let n := 2 ^ P.m
  let S : Float := P.S.toFloat
  let ef : Array Float := Ea.map (fun e => e.toFloat / S)
  let step (h : Array Float) : Array Float :=
    let nh := Array.ofFn (n := n) (fun i =>
      ef[i.val]! * h[i.val / 2]! + ef[n - 1 - i.val]! * h[(n + i.val) / 2]!)
    let mx := nh.foldl max 0
    nh.map (fun x => x / mx)
  (List.range iters).foldl (fun h _ => step h) (Array.replicate n 1.0)

def buildH (P : Params) (Ea : Array ℕ) : Array ℕ :=
  (powerIter P Ea 400).map (fun x => max 1 (x * (2 ^ 40 : Float)).toUInt64.toNat)

/-- the smallest `lamN` (for the given `lamD`) that passes every row -/
def neededLamN (P : Params) (Ea H : Array ℕ) : ℕ :=
  let n := 2 ^ P.m
  (List.range n).foldl (fun acc i =>
    let row := Ea[i]! * H[i / 2]! + Ea[n - 1 - i]! * H[(n + i) / 2]!
    let den := P.S * H[i]!
    max acc ((P.lamD * row + den - 1) / den)) 0

def hMin (H : Array ℕ) : ℕ := H.foldl min (H[0]!)
def hMax (H : Array ℕ) : ℕ := H.foldl max 0

end E5
