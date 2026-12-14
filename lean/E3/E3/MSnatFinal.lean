import E3.MSnatMain
import E3.MSnatMass
import E3.MSnatNonInd
import E3.MSnatPrunedTree
import E3.MSPMixedMain
import E3.HeadSandwichFinish
import E3.Final
import E3.MSnatRefExpect
import E3.MSPMoments

/-!
# Theorem 10.31 (MS♮, box law) and Theorem 10.32 (NC_K) from the pieces

The pieces proved so far: `PrunedTree` (E0), `NonIndMass`, `GraphBadMass` (E0), `PowMass` (E3),
`MixedTail` from Bourgain–Chang Cor 4.5 (E6), `HeadBox` from Bazzi–Razborov (X1). `RefExpect` from the β-sieve fundamental lemma (X1). Pending: `CompleteMoments` (E6), taken here as a
hypothesis.
-/

namespace E3

namespace MS

theorem graphBadMass : GraphBadMass := E3.MS.NI.graphBadMass_body

/-- **MS♮ (box-law clauses)** from literature inputs and the pending piece `CompleteMoments`. -/
theorem msnatBox_of (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hFL : BetaSieveFL) (hCM : CompleteMoments) : MSnatBox :=
  msnat_of_pieces (headDimOne_lit hBGK hB hBC2 hBSG hBT) E3.MS.PT.prunedTree (refExpect_of_betaSieveFL hFL)
    E3.MS.NI.nonIndMass
    powMass_proof hCM (E3.MSP.mixedTail_of_BC hBC)
    (headBox_of_inputs hBR (bgkPrime_of_E0 hBGK) hBT (E3.MSP.mixedTail_of_BC hBC) hCM)

/-- **NC_K (Theorem 10.32)** from literature inputs and the pending piece `CompleteMoments`. -/
theorem nck_of (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) (hFL : BetaSieveFL) (hCM : CompleteMoments) : NCK :=
  thmNC_lit (msnatBox_of hBR hBGK hB hBC2 hBSG hBT hBC hFL hCM) hBGK hBSG hBC hR


/-- **Theorem 10.31 (MS♮, box-law clauses)** from published inputs only: Bazzi–Razborov, BGK,
Bourgain's arbitrary-modulus bound (Kim, Thm 2.3), Bourgain–Chang (two-prime balanced case; period-reduced
Cor 4.5), polynomial Balog–Szemerédi–Gowers, Brun–Titchmarsh (Montgomery–Vaughan), and the β-sieve
fundamental lemma (Iwaniec–Kowalski, Lemma 6.3). -/
theorem msnat_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hIK : BetaSieveIK) : MSnatBox :=
  msnatBox_of hBR hBGK hB hBC2 hBSG hBT hBC (betaSieveFL_of_IK hIK) (E3.MSP.completeMoments_lit hBGK hB hBSG hBT)

/-- **Theorem 10.32 (NC_K)** from published inputs only (those of `msnat_lit` and Rudnev's point–plane
theorem). -/
theorem nck_lit (hBR : HeadSandwich.BazziRazborov) (hBGK : Erdos10.E0.BGK) (hB : BourgainArbitrary)
    (hBC2 : Erdos10.E0.BourgainChangTwoPrime) (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh)
    (hBC : BourgainChangCor45) (hR : RudnevPointPlane) (hIK : BetaSieveIK) : NCK :=
  thmNC_lit (msnat_lit hBR hBGK hB hBC2 hBSG hBT hBC hIK) hBGK hBSG hBC hR

end MS

end E3
