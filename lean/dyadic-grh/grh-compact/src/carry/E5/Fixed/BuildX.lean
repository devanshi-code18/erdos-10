import E5.Fixed.Rates

/-!
# Proposition 8.10: untrusted builder for the box certificates

Nothing here is trusted: `certXOK` and `rateOK` re-check everything in exact arithmetic.
-/

namespace E5

def SIG10 : Array ℕ := Array.ofFn (n := 2 * 2 ^ 10) (fun b => sigN (2 ^ 10) b.val)
def sig10 (b : ℕ) : ℕ := SIG10[b]!

/-- least `eN` passing `eOK` -/
def eBound (tN tD eD : ℕ) : ℕ :=
  let num := XK * tayNum XK XK tN tD + tN ^ XK * (XK + 1)
  let den := XK.factorial * XK * tD ^ XK
  (num * eD + den - 1) / den

def entryX (P : XParams) (sig : ℕ → ℕ) (a : ℕ) : ℕ :=
  let X := 2 * P.tN * sigMin P sig a
  let Dn := P.tD * 2 ^ XR
  let lhs := P.S * P.eN * (XK.factorial * Dn ^ XK)
  let d := P.eD * tayNum (XK + 1) XK X Dn
  (lhs + d - 1) / d

def buildEX (P : XParams) (sig : ℕ → ℕ) : Array ℕ :=
  Array.ofFn (n := 2 * 2 ^ P.m) (fun a => entryX P sig a.val)

def powerIterX (P : XParams) (Ea : Array ℕ) (iters : ℕ) : Array Float :=
  let n := 2 ^ P.m
  let S : Float := P.S.toFloat
  let ef : Array Float := Ea.map (fun e => e.toFloat / S)
  let step (h : Array Float) : Array Float :=
    let nh := Array.ofFn (n := n) (fun i =>
      ef[i.val]! * h[i.val / 2]! + ef[n + i.val]! * h[(n + i.val) / 2]!)
    let mx := nh.foldl max 0
    nh.map (fun x => x / mx)
  (List.range iters).foldl (fun h _ => step h) (Array.replicate n 1.0)

def buildHX (P : XParams) (Ea : Array ℕ) : Array ℕ :=
  (powerIterX P Ea 400).map (fun x => max 1 (x * (2 ^ 40 : Float)).toUInt64.toNat)

def neededLamX (P : XParams) (Ea H : Array ℕ) : ℕ :=
  let n := 2 ^ P.m
  (List.range n).foldl (fun acc i =>
    let row := Ea[i]! * H[i / 2]! + Ea[n + i]! * H[(n + i) / 2]!
    let den := P.S * H[i]!
    max acc ((P.lamD * row + den - 1) / den)) 0

def mkBox (pa pb : ℤ) (tN : ℕ) : XParams :=
  let P0 : XParams := XParams.mk 10 pa pb tN 100 (eBound tN 100 (10 ^ 15)) (10 ^ 15) (2 ^ 60) 0 (10 ^ 8)
  let E := buildEX P0 sig10
  let H := buildHX P0 E
  XParams.mk 10 pa pb tN 100 P0.eN (10 ^ 15) (2 ^ 60) (neededLamX P0 E H) (10 ^ 8)

def EXf (P : XParams) : ℕ → ℕ := fun a => (buildEX P sig10)[a]!
def HXf (P : XParams) : ℕ → ℕ := fun i => (buildHX P (buildEX P sig10))[i]!
def loX (P : XParams) : ℕ := hMin (buildHX P (buildEX P sig10))
def hiX (P : XParams) : ℕ := hMax (buildHX P (buildEX P sig10))

/-- the per-box check, computing the data once -/
def boxOK (P : XParams) (lN lD JN JD : ℕ) : Bool :=
  let E := buildEX P sig10
  let H := buildHX P E
  certXOK P sig10 (fun a => E[a]!) (fun i => H[i]!) (hMin H) (hMax H) && rateOK P lN lD JN JD

theorem boxOK_sound (P : XParams) (lN lD JN JD : ℕ) (h : boxOK P lN lD JN JD = true) :
    certXOK P sig10 (EXf P) (HXf P) (loX P) (hiX P) = true ∧ rateOK P lN lD JN JD = true := by
  unfold boxOK at h
  simp only [Bool.and_eq_true] at h
  exact h

def allBoxOK (boxes : List XParams) (lN lD JN JD : ℕ) : Bool :=
  boxes.all (fun P => boxOK P lN lD JN JD) && coverOK 10 boxes

/-- **Level-set bound from a list of accepted boxes.** -/
theorem level_of_boxes (boxes : List XParams) (lN lD JN JD : ℕ) (hlD : 0 < lD) (hJD : 0 < JD)
    (h : allBoxOK boxes lN lD JN JD = true) :
    ∃ C : ℝ, ∀ L : ℕ, MeasureTheory.volume (levelSet L ((lN : ℝ) / lD)) ≤
      ENNReal.ofReal (C * (2 : ℝ) ^ (-((JN : ℝ) / JD) * L)) := by
  unfold allBoxOK at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  exact level_bound 10 boxes sig10 EXf HXf loX hiX lN lD JN JD hlD hJD
    (fun P hP => boxOK_sound P lN lD JN JD (h.1 P hP)) h.2

end E5
