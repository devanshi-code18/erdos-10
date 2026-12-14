import E3.RFinal
import E3.TRUpper

/-!
# Theorem R from published inputs, with the conditional upper sieve discharged

`theoremR_of_remaining_cu`: Theorem R from the published inputs and the pieces still in progress
(`HeadLawR`, `TRNSR`, `U1MassR`); `CondUpperR` is `condUpper_of`.
-/

namespace E3

namespace R

theorem condUpperR_of (hB : BourgainArbitrary) (hFL : MS.BetaSieveFL) (hNS : TRNSR) : CondUpperR :=
  condUpper_of hB hFL (trMass_of hNS trAux)

theorem theoremR_of_remaining_cu (hBGK : Erdos10.E0.BGK) (hBSG : Erdos10.E0.PolyBSG)
    (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary) (hFL : MS.BetaSieveFL)
    (hHL : HeadLawR) (hNS : TRNSR) (hU1 : U1MassR) : TheoremR :=
  theoremR_of_remaining hBGK hBSG hBT hB hFL hHL (condUpperR_of hB hFL hNS) hNS hU1

end R

end E3

namespace E3

namespace R

/-- Theorem R from published inputs and the two pieces still in progress (`TRNSR`, `U1MassR`). -/
theorem theoremR_of_TRNS_U1 (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary)
    (hFL : MS.BetaSieveFL) (hNS : TRNSR) (hU1 : U1MassR) : TheoremR :=
  theoremR_of_remaining_cu hBGK hBSG hBT hB hFL (headLawR_of hBGK hBC2 hBSG) hNS hU1

end R

end E3
