import E3.RFinalNS
import E3.RU1Mass

/-!
# Theorem R from published inputs only

`theoremR_lit'`: Theorem R (paper v61 Theorem 9.16, rough remainders) from Bourgain–Glibichuk–Konyagin,
Bourgain–Chang (two-prime balanced case), polynomial Balog–Szemerédi–Gowers, Brun–Titchmarsh
(Montgomery–Vaughan), Bourgain's arbitrary-modulus subgroup bound (as stated by Kim, Thm 2.3) and the
β-sieve fundamental lemma in IK's form (Iwaniec–Kowalski, Lemma 6.3; `MS.BetaSieveIK`). The only sieve
input is IK Lemma 6.3: the tail sieve and the conditional upper sieve use its `κ = 1`, `g(p) = 1/p` case
(`betaSieveFL_of_IK`), and U1 uses its `κ = 2` case (`betaSieveFLGen_of_IK`, `sieveN_of_gen`).
-/

namespace E3

namespace R

/-- **Theorem R** (rough remainders), from published inputs only: there are a fixed `K` and `c > 0` such that
every sufficiently large odd `n` is `m + ∑_{i≤K} 2^{a_i}` with `a_i ≥ 1`, `2 ∑ 2^{a_i} ≤ n` and `m` free of
prime factors up to `(log n)^c`. -/
theorem theoremR_lit' (hBGK : Erdos10.E0.BGK) (hBC2 : Erdos10.E0.BourgainChangTwoPrime)
    (hBSG : Erdos10.E0.PolyBSG) (hBT : Erdos10.BrunTitchmarsh) (hB : BourgainArbitrary)
    (hIK : MS.BetaSieveIK) : TheoremR :=
  theoremR_of_U1_ns hBGK hBC2 hBSG hBT hB (MS.betaSieveFL_of_IK hIK)
    (U1.u1Mass_of (sieveN_of_gen (MS.betaSieveFLGen_of_IK hIK)))

end R

end E3
