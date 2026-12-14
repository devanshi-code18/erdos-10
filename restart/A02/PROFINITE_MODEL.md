# A02 — the limiting local model is a positive martingale

**PROVED.** For every fixed \(h>1\), the normalized complete-period local prediction for odd targets converges in \(L^2\) on the profinite target space. Its second moment is the convergent \(C_h\) of SMALL_K.md, and the truncation at primes \(p\le z\) has squared error \(O_h((1+\log z)^{1-h})\). This gives a precise conditional interpretation at the requested small budgets: if the one-sided weighted prime-pair estimate (H) of LOCAL_MODEL.md holds at odd budget \(h\), then the upper density of odd exceptions, normalized relative to odd inputs, is at most the mass at zero of the limiting local model, hence at most \(C_h-1\). Neither the premise (H) nor the absence of a zero atom at the smallest budgets is asserted.

**PROVED using LOWER_TAIL.md §2.** For sufficiently large fixed \(h\), the model's atom at zero vanishes, and its near-zero distribution has a quantitative power tail in the size of the model value. This is separate from showing that the actual primes follow that model finely enough.

## 1. Construction and convergence

Use independently uniform target residues \(a_p\in\mathbb F_p\) for odd primes. Independently, let the exponents be Haar-uniform on the profinite completion of the exponent integers, so that their joint distribution modulo every finite period is uniform. Write \(S\) for the sum of the resulting powers modulo any odd modulus; these consistent finite distributions suffice. Put
\[
 M_z(a)=\left(\prod_{3\le p\le z}(1-1/p)^{-1}\right)
 \mathbb P_S(a_p\ne S\bmod p\ \text{for all odd }p\le z).
\]
There is no parity factor 2 because the target space already consists of odd inputs. For a new independent uniform residue \(a_p\), every fixed shift survives with probability \(1-1/p\). Thus \(M_z\) is a nonnegative martingale with expectation 1. Its second moment, by expansion of the sieve at two independent shifts, is
\[
 \sum_{q\mid \prod_{3\le p\le z}p} \frac1{\varphi(q)^2}
    \sum_{(a,q)=1}|U_\infty(a/q)|^{2h},
\]
with the obvious term at \(q=1\), as in SMALL_K.md. For completeness, the factor at an odd prime after averaging the target residue is \(1+c_p(S-T)/(p-1)^2\), with \(c_p\) the Ramanujan sum. Expand the product, then use independence of the two complete-period shifts to get the displayed absolute moments.

The dyadic weight bound in SMALL_K.md and the block energy argument there imply that the tail with odd squarefree \(q>z\) is \(O_h((1+\log z)^{1-h})\). Indeed on a dyadic band of scale \(2^j\), each full-orbit moment averaged over the grid is \(O_h((1+j)^{-h})\) by averaging over consecutive exponent blocks of length comparable to \(1+j\) in which sums do not wrap (choose length \(\le\log_2(q/h)\)); the dyadic sum of \(q/\varphi(q)^2\) is bounded. The moment bound also works at \(h=2\) because the number of ordered realizations of each two-power sum is bounded independently of the block length. No modulus absent from the truncated primorial can be \(\le z\). Orthogonality of martingale increments now gives an \(L^2\) limit \(M_\infty\), with
\[
 \mathbb E M_\infty=1,\quad\mathbb E M_\infty^2=C_h,\quad
 \mathbb E|M_\infty-M_z|^2=C_h-\mathbb E M_z^2\ll_h(1+\log z)^{1-h}.
\]
The limit is nonnegative (e.g. take an almost-sure convergent subsequence). At sufficiently large fixed \(h\), LOWER_TAIL.md (4) gives \(M_z\gg(\log(3z))^{-C}\) uniformly over all target residues. Hence, for \(h>2C+1\) also meeting that theorem's draw threshold and all sufficiently small \(t>0\), take \(\log z\asymp t^{-1/C}\) so that \(M_z\ge2t\); Chebyshev gives
\[
 \mathbb P(M_\infty\le t)\ll_h t^{(h-1-2C)/C}.
\]
This in particular excludes a zero atom at those large budgets. No bound on its support gap is claimed.

## 2. Transfer under the prime-pair premise at small budgets

Fix \(h\ge3\) and let \(Y\to\infty\). Choose the cutoff \(z=c\log Y\) small enough that \(W=\prod_{3\le p\le z}p\le Y^{1/4}\). The odd-target local model with finite exponent sampling differs in normalized squared mean from \(M_z\) by \(O_h(\log(3z)/\log Y)=o(1)\). This follows from the explicit period-occupancy and Fourier calculation (5)–(6) in LOCAL_MODEL.md; the factor 2 for its convention is harmless and can be divided out. The distribution of the exact-period \(M_z\) on the odd interval is within total variation \(O(W/Y)\) of its ideal CRT distribution, by counting complete periods. Its ideal distribution tends to that of \(M_\infty\) since it converges in \(L^2\). Thus the finite local predictions on odd targets converge in distribution to \(M_\infty\).

Assume (H) in LOCAL_MODEL.md for this particular \(h\), with any positive log exponent. Its proof of the centered variance estimate uses (7)–(9) and the diagonal, none of which requires the large-budget positivity premise. For \(h\ge3\) the prime diagonal \(O_h(Y\log Y/L^h)\) is negligible. The prime representation weight, divided by 2 as above, consequently approaches the finite local model in probability. For any \(t>0\) that is a continuity point of the limiting distribution, an exceptional odd target either has model prediction \(\le t\), or lies in the vanishing variance error set. Hence its upper relative fraction is \(\le\mathbb P(M_\infty\le t)\); let \(t\downarrow0\). The argument is uniform through dyadic summation. Cauchy–Schwarz strengthens Chebyshev to \(\mathbb P(M_\infty=0)\le1-1/C_h\), since \((\mathbb E M_\infty)^2\le\mathbb E(M_\infty^2)\mathbb P(M_\infty>0)\).

If (H) holds at both \(h=k,k-1\), add the odd and even contributions. The conditional upper bound at total budget \(k\) is \(1-(C_k^{-1}+C_{k-1}^{-1})/2\), which the exact \(C_h\)-certificate gives as at most 0.017083, 0.005111 and 0.001149 at \(k=4,5,10\), respectively. Neither premise is proved. Absence of the local zero atom suffices for density zero under (H); we do not prove the converse. The constant second-moment estimate alone cannot establish that absence. The stronger large-budget local lower-tail theorem gives the logarithmic saving under (H) established separately in LOCAL_MODEL.md.
