import E3.RAssembly
import E3.RoughUnionUBAtom
import E3.RoughUnionComp
import E3.RoughUnionRest
import E3.TRTailMain
import E3.TRAux
import E3.RHeadLaw

/-!
# Theorem R from published inputs (current state)

`theoremR_of_remaining`: Theorem R from the published inputs (BGK, polynomial BSG, Brun–Titchmarsh,
Bourgain's arbitrary-modulus bound, the β-sieve fundamental lemma) and the pieces still in progress
(`HeadLawR`, `CondUpperR`, `TRNSR`, `U1MassR`).
-/

namespace E3

namespace R

theorem theoremR_of_remaining (hBGK : Erdos10.E0.BGK) (hBSG : Erdos10.E0.PolyBSG)
    (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary) (hFL : MS.BetaSieveFL)
    (hHL : HeadLawR) (hCU : CondUpperR) (hNS : TRNSR) (hU1 : U1MassR) : TheoremR :=
  theoremR_of hHL (tailSieve_of hB hFL (trMass_of hNS trAux)) hCU (ubAtomR_of_inputs hBGK hBSG)
    (compMassR_of_BT hBT) (uRestR_of_BT hBT) hU1

/-- Theorem R from published inputs and the three pieces still in progress (`CondUpperR`, `TRNSR`,
`U1MassR`); the head law is E0's (`headLawR_of`). -/
theorem theoremR_of_remaining' (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary)
    (hFL : MS.BetaSieveFL) (hCU : CondUpperR) (hNS : TRNSR) (hU1 : U1MassR) : TheoremR :=
  theoremR_of_remaining hBGK hBSG hBT hB hFL (headLawR_of hBGK hBC2 hBSG) hCU hNS hU1

end R

end E3
