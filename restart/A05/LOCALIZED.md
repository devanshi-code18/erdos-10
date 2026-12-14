# A05: localized large-sieve barrier and the choice of bit lengths

All assertions below are PROVED from the stated inputs. They delimit specific forms of localized estimates; they do not prove that a localized prime-specific Type I/II argument is impossible.

Let `P` be the primes. For `0<alpha<1/2` let `E_alpha` be the primes whose own ordinary `m`-bit expansions have at most `alpha m` zero digits, and let `Q_alpha=P\E_alpha`. The deletion gives, for every `L`,

```
min_{q in Q_alpha, q<=2^L-1} s_2((2^L-1)-q) > alpha L,
```

because `s_2((2^L-1)-q)=L-s_2(q)>L-(1-alpha)m>=alpha L`. In particular there is no `L`-bit prime left with at most `alpha L` zeros at any length. The weighted size satisfies `sum_{p in E_alpha, p<=X} (log p)^j <<_epsilon X^(H_2(alpha)+epsilon)` for every fixed `j>=0` and `epsilon>0`, by the binomial-tail bound over bit lengths.

## 1. Mixed localization lemma in a short window

Suppose `I` is any interval in `[1,3X]`, `0<=m` and `b` is a residue modulo `2^m`, and `D` is any subset of the primes in `I` congruent to `b mod 2^m`. Let `V` be the number of integers in that progression belonging to `I`. Use `a_y=log p` at `p=b+2^m y in D` and zero otherwise. Put `W=sum a_y` and `U=sum a_y^2`. Then, for real `R>=2`,

```
 sum_{q<=R, q odd} max_{(c,q)=1}
       sum_{p in D, p=c mod q} log p
 << (log(2XR))^3 [ W + sqrt((V+R^2) U) + R ].                  (1)
```

This is a statement about the total *noncentered loss* on removing `D`. Therefore it also bounds the change in any centered weighted progression estimate using a fixed (undeleted) main term, and a cutoff to any subinterval of `I` does not enlarge the loss.

**Proof.** Expand a progression indicator in Dirichlet characters modulo each odd `q`. The principal character contributes at most `W sum_{q<=R}1/phi(q)`. Each remaining character is induced by a primitive character of some conductor `d|q`. Replacing it with the primitive character changes the weighted sum only at primes dividing `q`, by at most `omega(q) log(3X)` for each character, hence altogether by `O(R(log(2XR))^2)`. Since `phi(dl)>=phi(d)phi(l)` and `sum_{l<=Y}1/phi(l)<<log(2Y)`, interchanging the moduli with their divisors reduces the remaining cost to

```
 log(2R) sum_{d<=R, d odd} (1/phi(d))
                sum_{chi primitive mod d} |sum_y a_y chi(b+2^m y)|.
```

For completeness the estimate on reciprocal totients follows by summing `q/phi(q)=sum_{d|q} mu(d)^2/phi(d)` and using convergence of `sum_d mu(d)^2/(d phi(d))`. For one dyadic range `d~D_0`, write `S(t)=sum_y a_y exp(2 pi i t y)`. The Gauss-sum formula for each primitive character and orthogonality over *all* characters modulo `d` give

```
(d/phi(d)) sum_{chi primitive mod d} |sum_y a_y chi(b+2^m y)|^2
 <= sum_{(j,d)=1} |S(j 2^m/d)|^2.
```

Indeed each primitive character has Gauss-sum modulus `sqrt(d)`, and the coefficients before character orthogonality are `exp(2 pi i jb/d) S(j 2^m/d)`; the extra phase has absolute value one. Since `d` is odd, multiplying `j` by `2^m` permutes the reduced residues. The resulting frequencies, over the entire dyadic range, are distinct modulo 1 and are spaced by `>> D_0^-2` on the circle. The classical additive large sieve on a translated interval of `V` consecutive integer arguments bounds their squared mass by `O((V+D_0^2) U)`. Now Cauchy–Schwarz bounds the displayed sum with weight `1/phi(d)` over this range by the square root of that bound times the square root of `sum_{d~D_0} #primitive(d)/(d phi(d))=O(1)`. Sum over dyadic ranges to prove (1). If nonreduced residue classes are included in the maximum, a nonreduced class can contain only an exceptional prime dividing `q`, at an extra cost at most `R log(3X)`.

The same application of the additive large sieve to any circularly `Delta`-separated finite frequency set `T` gives the genuinely localized spectral loss bound

```
 sum_{xi in T} |sum_{p in D} log p exp(2 pi i xi (p-b)/2^m)|^2
          << (V+Delta^-1) U.                                  (2)
```

For phases in the original variable `p`, replace `xi` by `2^m xi` modulo 1 and require separation after this multiplication; this requirement cannot be dropped. The pointwise Fourier loss is at most `W`. Thus on windows where `#D <= V exp(-kappa log X)` for fixed positive `kappa`, all these losses are negligible relative to the usual volume scales: (1) is `O_A(V / (log X)^A)` for any `A>0` if `R<=sqrt V` and `V>=X^delta` for a fixed `delta>0`, and (2) is `O_A((V+Delta^-1)V/(log X)^A)`. This preserves any estimate with such a tolerance, not estimates that test at the actual entropy-scale deletion mass.

## 2. Which local windows can detect the deletion?

Fix `0<theta<1`, `0<=rho<theta`, and a small fixed `eta>0`. In `[X,3X]` work with `L=ceil(log_2(4X))`, and cover each interval `[a,a+a^theta]`, `a in [X,2X]`, by at most two aligned dyadic cells of length `2^h`, where `h=ceil(log_2((2X)^theta+1))=theta L+O(1)`. Take any least-significant window of `m<=rho L` prescribed bits (any residue `b mod 2^m`). In one such cell all integers share a nonzero, ordinary binary prefix of length `(1-theta)L+O(1)` and the prescription leaves `h-m` fair suffix bits, with `V_cell=2^(h-m)` possible words. The entire cell is on one bit length because `2^h` divides every dyadic length boundary above `2^h`. Let `z` be the zero count of the prefix, excluding leading padding. If

```
z > (alpha-(theta-rho)/2+eta) L,                              (3)
```

then the number of deleted primes in the cell and any such residue is `O(V_cell exp(-kappa_eta L))`, uniformly in `b,m`. The reason is that even ignoring all zeros among the prescribed low digits, deletion requires the free suffix to have at most `alpha L-z` zeros, a fixed linear distance below the mean `(h-m)/2`. Hoeffding applies. The ambient bit length upper bound by `L` makes this estimate conservative. Each interval `[a,a+a^theta]` has `V` comparable to `V_cell` since its length is comparable to `2^h`. Thus outside the cells violating (3), the claims in §1 hold for all such intervals, uniformly over the residues and their lower bits. More generally any extra fixed positions within a cell cost the same loss in the number of free bits in (3), for pointwise character losses; for (1) and (2) at range `V_cell` we specifically used a least-significant block so the sequence after dividing by `2^m` lies in an interval of length `V_cell`.

Let `g(t)=(1-theta) H_2(t/(1-theta))` on `0<=t< (1-theta)/2`. The number of cells violating (3) is at most

```
X^{g(alpha-(theta-rho)/2+eta)+o(1)},
```

if the argument is in this range (it is zero cells if the threshold for `z` is negative). This is the binomial-tail count of the prefixes at the bounded number of possible lengths. In a disjoint collection of candidate intervals, each cell is touched by `O_theta(1)` intervals since the starts are spaced by at least `X^theta` and have to lie within `O(X^theta)` of the cell. This counts intervals affected by *any* of their residue/phase tests, rather than averaging over the actual target `n`.

**Consequence.** Suppose an input strong enough to control disjoint deficiencies after forcing `m=floor(rho log_2 X)` low bits gave the conclusion (D) of `ENTROPY.md` with exponent `gamma`, where each interval is tested in any assigned reduced class modulo `2^m`, and the lower-bound scale is `a^theta/(2^m log X)`. Then the leading coefficient forced by this input, even with the volume-normalized harmonic tolerances above outside the same allowed exceptions, is at best

```
A(theta,gamma,rho)=(theta-rho)/2 + (1-theta) H_2^{-1}(gamma/(1-theta)).
```

For the obstruction, take `alpha=A`. For every requested slack `nu>0`, choose `eta` so small that `g(alpha-(theta-rho)/2+eta)<gamma+nu/2` as in `ENTROPY.md`. The affected cells and their contributions to any disjoint collection fit within the stated exceptional allowance. Off these cells the residue-count loss is negligible by (3), and the localized progression/packet losses fit into the indicated volume-normalized tolerances. This preserves assertions that allow such exceptional cells and have a margin on the retained windows; it does not preserve estimates required on every bad cell or at a finer scale.

For the upper bound from the same **hypothetical** input, use the disjoint intervals `a_u=n-B(u+1)` as in the pointwise proof, with `B` divisible by `2^m`. Test all of them in the reduced residue `p=n-r_0 mod 2^m`, with `r_0=0` if `n` is odd and 1 otherwise. In a rich window, `n-p=B u+r_0+2^m v`, where `0<=v<2^(h-m)` and `h=ceil(theta log_2 n)+1` is the width exponent in that proof. The binomial upper tail now uses `h-m` bits rather than `h`; the unit costs at most one. This proves the stated conditional upper coefficient. The data verified for the actual primes do not supply the mixed deficient-interval theorem in this range. For `theta=.45,gamma=.18`, any positive fraction of prescribed low bits without a worsening of the exceptional exponent would improve `0.257976...` by `rho/2`. A first-order worsening `gamma(rho)=.18+C rho+o(rho)` still improves when `C< H_2'(beta/.55)/2`, with `beta=.55 H_2^{-1}(.18/.55)` (the threshold is strictly between `1.9853` and `1.9855`). This follows by differentiating the exact expression; it is a criterion, not an asserted input. More generally, prescribing only `o(L)` low bits, uniformly in the window choices, leaves the same black-box ceiling as `rho=0`: absorb that sublinear loss into the fixed positive slack in (3) for each required `nu`. The checker `localized.py` verifies the derivative enclosure and the exact binomial deletion rule in small cells.

For another choice of allowed windows, let `C` be any `L`-bit cylinder of differences, with any set of `d` free positions (so a union of disjoint windows is permitted). Reflect it to possible primes `p=(n-r) mod 2^L` for `r in C`. The projection of `p` onto those same free positions is bijective, by the triangular rule in `BORROWS.md`, so their bits are independent and fair under a uniform choice of `r`. If `d>=(2 alpha+epsilon)L`, take a small linear number of the highest free bits of `p`: either they are all zero (exponentially unlikely), or all the lower free bits count as genuine unpadded digits and have a zero count a fixed linear distance above the deletion threshold. Hoeffding therefore bounds the loss by `O(2^d exp(-c_epsilon L))`, uniformly in `n` and the cylinder even if filtered to `p<=n`. It follows that any Fourier coefficient with a polylogarithmically bounded weight on this cylinder is stable at the usual volume scale `2^d/(log X)^A`, for every fixed `A`. This permits arbitrary window placements and arbitrary phases, but not the narrower masks, or fine enough error levels, that directly test the exceptional binary tail.

## 3. A stronger barrier to selecting exceptional Mersenne lengths

Set `alpha` equal to the exact `0.257976...` threshold of `ENTROPY.md` (or any smaller fixed coefficient). This removes `O(X^sigma)` primes up to `X` for a fixed `sigma<.824` chosen above `H_2(alpha)`. Besides the digit and short-interval counting statements already listed, the *same deletion preserves the usual Bombieri–Vinogradov estimate for the actual primes viewed as count data*: apply (1) with `m=0`, `I=[1,X]`, and all moduli, since the odd restriction was only needed to ensure multiplication by `2^m` is invertible. For any fixed `t<1-sigma/2` and `R<=X^t`, (1) is `O(X^{1-kappa})` for some fixed `kappa>0`, by `W<<X^sigma log X` and `U<<X^sigma(log X)^2`. This controls the sum over moduli of the maximum change over residue classes and upper limits `y<=X`, because the removed weights are nonnegative. Thus the deletion perturbs any Bombieri–Vinogradov-type error `O_A(X/(log X)^A)` negligibly throughout every fixed range below `X^{1-sigma/2}` (about `X^.588` here), whenever such an error theorem is itself known. This is not a claim of a new Bombieri–Vinogradov level for the primes. One may keep all higher prime powers in the model von Mangoldt weight. Of course such a deletion need not preserve estimates that explicitly target the exponentially thin high-ones tail at each bit length, or real weighted correlations of the primes in that tail.

Consequently choosing a lacunary or adaptive subsequence of lengths cannot prove the desired improvement from those joint inputs: the same retained set obeys them and has no witness at **any** length. In fact, for this retained set the exact-length minimum number of zeros divided by `L` converges to `alpha`. The lower bound is by the definition of the deletion; the upper limsup follows by applying the `ENTROPY.md` proof to the retained set (which still has both of Järviniemi's disjoint-deficiency estimates). Its witnesses lie in `[3(2^L-1)/4,2^L-1]`, so they have exactly `L` bits. The deletion thus matches the already guaranteed ratio at every scale rather than erasing all high-ones primes. This is a black-box obstruction, not a proof about the actual prime tail. For an actual positive theorem on infinitely many lengths, an input must distinguish the removed extreme digits, e.g. a nonnegligible lower bound for the prime count in the relevant digit tail along some family of lengths. Count data confined to larger windows without (3), or an aggregate over all input endpoints, do not establish it.
