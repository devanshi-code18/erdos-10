import E3.RFinalCU
import E3.TRNSR

/-!
# Theorem R with the tail-sieve stop mass (NS) discharged

`theoremR_of_U1_ns`: Theorem R from the published inputs and the one piece still in progress
(`U1MassR`); `TRNSR` is `trNS` (`E3/TRNSR.lean`).
-/

namespace E3

namespace R

/-- Theorem R from published inputs and `U1MassR`. -/
theorem theoremR_of_U1_ns (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary)
    (hFL : MS.BetaSieveFL) (hU1 : U1MassR) : TheoremR :=
  theoremR_of_TRNS_U1 hBGK hBC2 hBSG hBT hB hFL trNS hU1

end R

end E3
