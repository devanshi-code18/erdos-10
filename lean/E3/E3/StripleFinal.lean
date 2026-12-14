import E3.StripleCore
import E3.Striple
import E3.StripleHead
import E3.S3MidTail
import E3.S3NearMid

/-!
# Theorem S‴: from the pieces and published inputs
-/

namespace E3

namespace S3

/-- **Theorem S‴** (core form) from `NearMidMass` and published inputs. -/
theorem stripleCore_of (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) (hNMM : NearMidMass) : StripleCore :=
  stripleCore (headMidBox_of_inputs hBR (E3.MSP.midTail_of_BC hBC)) hNMM (headDimOne_lit hBGK hB hBC2 hBSG hBT)
    (atomLemma_of_E0 hBGK hBSG) hBC hR

/-- **Theorem S‴** (paper statement, box `[0,E)^K`) from `NearMidMass` and published inputs. -/
theorem thmStriple_of (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) (hNMM : NearMidMass)
    (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremStriple c' :=
  thmStriple_of_core (stripleCore_of hBR hBGK hB hBC2 hBSG hBT hBC hR hNMM) c' hc' hc'3

/-- **Theorem S‴** (paper statement) from published inputs only: Bazzi–Razborov, BGK, Bourgain (Kim 2.3),
Bourgain–Chang (two-prime; Cor 4.5), PolyBSG, Brun–Titchmarsh, Rudnev. -/
theorem thmStriple_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane)
    (c' : ℝ) (hc' : 0 < c') (hc'3 : c' < 1 / 3) : TheoremStriple c' :=
  thmStriple_of hBR hBGK hB hBC2 hBSG hBT hBC hR NM.nearMidMass c' hc' hc'3

end S3

end E3
