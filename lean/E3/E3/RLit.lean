import E3.RFinalNS
import E3.RU1Mass

/-!
# Theorem R through the superseded sieve input `SieveUpperHR`

`theoremR_lit` (superseded by `theoremR_lit'`, E3/RLitGen.lean): Theorem R (paper v61 Theorem 9.16, rough remainders) from Bourgain–Glibichuk–Konyagin,
Bourgain–Chang (two-prime balanced case), polynomial Balog–Szemerédi–Gowers, Brun–Titchmarsh
(Montgomery–Vaughan), Bourgain's arbitrary-modulus subgroup bound (as stated by Kim, Thm 2.3), the
β-sieve fundamental lemma (Iwaniec–Kowalski, Lemma 6.3), and the upper-bound sieve of dimension `κ`
(Halberstam–Richert, Theorem 2.2).
-/

namespace E3

namespace R

/-- **Theorem R** (rough remainders): there are a fixed `K` and `c > 0` such that every sufficiently large
odd `n` is `m + ∑_{i≤K} 2^{a_i}` with `a_i ≥ 1`, `2 ∑ 2^{a_i} ≤ n` and `m` free of prime factors up to
`(log n)^c`. Superseded by `theoremR_lit'`: `SieveUpperHR` is not a faithful statement of
Halberstam–Richert Theorem 2.2 (see `E3/RU1Sieve.lean`). -/
theorem theoremR_lit (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary)
    (hFL : MS.BetaSieveFL) (hS : SieveUpperHR) : TheoremR :=
  theoremR_of_U1_ns hBGK hBC2 hBSG hBT hB hFL (U1.u1Mass_of_HR hS)

end R

end E3
