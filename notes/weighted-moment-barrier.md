# A sharp short-interval moment barrier for the growing binary budget

**Status.** Refereed by one independent referee (SOUND, two fixes applied); not in Lean. This is Proposition 6.13 of the paper (v83); theorem numbers below follow the paper's v83 numbering. No improvement for the actual primes is claimed. The four improvements in §4 are rigorous deductions from explicitly unproved additional inputs. The countermodel is a subset of the actual primes with bounded weights; it is not asserted to satisfy a functional equation or the uniform character estimates of GRH. Here RH/GRH are used only through the numerical analytic consequences named in each statement.

**Scope and constant convention (referee clarification).** This is a countermodel for weight-robust black-box deductions valid for bounded nonnegative weights. It is not a model of the literal unweighted Nat.Prime or von Mangoldt hypotheses. Cell-count bounds use absolute implied constants; no claim is made that the prefactor is 2+√3.

## 1. Main result: a sharp countermodel at the Selberg exponent

Let \(H_2(u)=-u\log_2u-(1-u)\log_2(1-u)\), and let
\[
 c_*={1\over2}-{1\over2\log_2(2+\sqrt3)}=0.236837759894\ldots.
\]
Let \(\mu(I)=\sum_{p\in I}\log p\) on half-open intervals. Suppose \(\mu([1,x])=x+O(\sqrt{x}\log^2(2x))\) and the ordinary Selberg estimate \(\int_X^{2X}(\mu((x,x+h])-h)^2 dx\ll Xh\log^2 X\) holds for all \(1\le h\le X\). Then for every fixed \(0<c<c_*\) there are weights \(b(p)\in[0,2]\) on the primes such that:

1. For every sufficiently large \(L\), no prime with \(b(p)>0\) represents \(n_L=2^L-1\) at budget \(\lfloor cL\rfloor\). In particular the infimum barrier for an eventual every-integer bound from the inputs below is \(c_*\).
2. \(\mu_b=\sum_p b(p)\log p\,\delta_p\) satisfies the *same* pointwise and mean-square error bounds, including the \(\log^2\) in both, and is supported on the odd primes apart from possibly the single prime 2.
3. Any global real or small-argument complex tilted prime number theorem of the form in Theorem 6.18, for one-density \(q\in[0.416,0.584]\), holds with the same main term for \(\mu_b\) if it holds for \(\mu\): the perturbation is exponentially small relative to the main term. Likewise, Theorem 6.10's Swaenepoel input for cylinders with at most \(0.0021L\) prescribed bits survives for the weighted prime count. These extra preservation claims do not include uniform short-window tilted counts or all short progression counts.

Thus the untwisted square-root error, Selberg's mean square at **all polynomial and smaller lengths**, and the available **global** digit tilts and small-codimension digit cylinders, even together, do not imply a better constant in a black-box argument valid for such nonnegative prime-supported weights. This differs from Proposition 6.12: it is a single mass model, not a restriction to a particular block/cylinder optimization. The ordinary block proof is valid for these bounded weights, so the threshold for this input class is sharp. Primality as an exact unweighted arithmetic identity and character estimates at growing modulus remain possible ways around it.

### 1.1 The dyadic compensation rule

Work in one band \([N,2N)\), with \(N=2^{L-1}\) and \(L\)-bit integers. Let \(A_L\) be the primes having at most \(K=\lfloor cL\rfloor\) zeros in their own \(L\) digits. The band is not bad when \(L\) is large: its original mass is \(\asymp N\), while \(\mu(A_L)\le N^{H_2(c)+o(1)}=o(N)\). For a dyadic cell \(I\) inside this band call it bad if \(\mu(A_L\cap I)>\mu(I)/2\). Take all maximal bad cells, take their parents, and among these parents keep inclusion-maximal ones. These compensation cells \(J\) are disjoint. Every one is good (it is the parent of a maximal bad cell), has a bad child, and contains some forbidden mass. Every forbidden prime is in a bad singleton and hence in a compensation cell. On each \(J\) give primes in \(J\setminus A_L\) the common factor \(\mu(J)/\mu(J\setminus A_L)\in[1,2]\), and give forbidden primes factor zero. Elsewhere use 1. Every cell then has exactly its original mass. Leave finitely many small bands alone.

For any prime \(p\le 2^L-1\) of bit length \(b\le L\), \(\mathrm{wt}(n_L-p)=L-\mathrm{wt}(p)=(L-b)+\#\{\text{zeros of }p\text{ in }b\text{ bits}\}\). If this is at most \(cL\), the zero count is at most \(cb\). Also \(b\ge (1-c)L\), hence the band is eventually one of the compensated bands. Thus every candidate prime at that budget has been removed.

### 1.2 Counting compensation cells (uniformly in their size)

Let \(D(H)\) be the number of compensation cells of dyadic length \(H=2^j\) in the band. We claim \(D(H)\ll N H^{-2}\log^2 N\). The cases \(H\le 4\) follow from the total number of cells. Otherwise pick a bad child of length \(H/2\) from each cell. If that child has mass below \(H/8\), every interval of length \(H/4\) inside it has deficit at least \(H/8\). There is a set of starts of measure \(H/4\) per child, disjoint for distinct children at this scale. Selberg then bounds the number of such children by \(O(NH^{-2}\log^2N)\).

Otherwise the child has forbidden mass greater than \(H/16\). Each prime contributes at most \(\log(2N)\), so a uniform integer in that child has at least \(\gg1/\log(2N)\) chance of having at most \(K\) zeros. Its lower \(j-1\) bits are independent fair bits. If \(w\) is the number of zeros in the fixed prefix of the *parent*, then the child's fixed prefix has at least \(w\) zeros. Hoeffding implies \(w\le cL-j/2+e_L\), with \(e_L=O(1+\sqrt{L\log L})\), uniformly in \(j\). In fact, if the threshold on the fair bits is \(d\) below their mean, their lower-tail probability is at most \(\exp(-2d^2/(j-1))\).

Set \(s=2-\sqrt3\), \(z=s^2\in(0,1)\). The number of parent prefixes respecting this bound is at most \(z^{-cL+j/2-e_L}(1+z)^{L-j}\) (we ignore the restriction on the top digit for this upper bound). Use
\[
 1+z=4\sqrt z,\qquad (1+z)z^{-c_*}=2.
\]
Multiplication by \(H^2=4^j\) cancels the full \(j\)-dependence. The result is \(2^L\exp(-\Omega_c(L)+O(\sqrt{L\log L}))\ll N\) for fixed \(c<c_*\). This gives the other half of the claimed bound, with no polylogarithmic loss coming from the entropy estimate. The strict inequality \(c<c_*\) is needed here to absorb the stochastic fluctuation of the integer-density threshold; the synthetic countermodel in §2 does attain the exact endpoint.

### 1.3 Pointwise and sliding mean-square preservation

Any interval has zero discrepancy \(\mu_b-\mu\) from compensation cells wholly contained in it. The only possibly nonzero terms are at most two partial cells meeting an endpoint, and a fragment \(F\subseteq J\) contributes at most \(\mu(F)\) in absolute value since \(|b(p)-1|\le1\). In a prefix \([1,x]\) there is only one such partial cell. Since a nonempty compensation scale has \(H^2\ll N\log^2N\), it has \(H\ll\sqrt N\log N\). Pointwise RH bounds its original mass by \(H+O(\sqrt N\log^2 N)\). The claimed pointwise estimate follows, because full bands balance exactly.

For a sliding interval of length \(h\), consider compensation cells of length \(H\le h\) first. Each cell affects at most \(2H\) starts (where an endpoint lies in the cell). At fixed \(H\) we have
\[
 \sum_{J:|J|=H}\mu(J)^2\ll N\log^2 N.
\]
For \(\mu(J)\le4H\) this follows from \(D(H)\). For \(\mu(J)>4H\), every interval of length \(2H\) containing \(J\) has excess at least \(\mu(J)/2\). Such starts range over a length \(H\) per cell, disjoint for dyadic cells of that scale. Apply the original Selberg mean square at \(2H\). Because \(J\) has a bad child and \(H\ll\sqrt N\log N\), all lengths are in range for large \(N\); starts outside the band can be handled on a bounded number of comparable dyadic bands. Multiplying by \(2H\) and summing over dyadic \(H\le h\) gives \(O(Nh\log^2N)\).

For cells of length \(H>h\), all starts having some endpoint in one of them have total measure at most \(2\sum_{H>h} HD(H)\ll N\log^2N/h\), taking the bounded number of relevant comparable bands. At starts where the original window has \(\mu(I)\le2h\), this gives a squared-error integral \(O(Nh\log^2N)\). At the other starts each contribution is bounded by \(\mu(I)\le2|\mu(I)-h|\); invoke the original Selberg estimate at length \(h\) directly. In both cases there are at most two fragments, so squaring a sum costs at most a factor of two. The bound follows without an extra logarithm. For \(x\in[X,2X]\) and \(h\le X\) the endpoint cells are in a bounded number of bands \(N\asymp X\).

RH estimates for the prime-power sum may be used instead of the stated inputs for prime-only \(\mu\). In a comparable band the prime powers of exponent at least 2 have total logarithmic mass \(O(\sqrt X\log X)\). Their window mass \(R_h\) is bounded pointwise by \(O(hX^{-1/2}\log X+\log^2 X)\) by spacing of successive powers, and its integral is \(O(h\sqrt X\log X)\). Thus \(\int R_h^2\ll Xh\log^2 X\) for \(1\le h\le X\). One may also leave all original prime powers unchanged in the model if the ultimate counting argument explicitly subtracts them.

### 1.4 Preservation of global digit counts

Split the compensation cells inside an \(L\)-bit band at \(H=(2^L)^{3/10}\). The small ones contain a forbidden prime, so every integer in their union has at most \(cL\) zeros among its highest \(\lfloor0.7L\rfloor-2\) variable bits. Under product tilt with zero-probability at least \(0.416\), the event has probability \(\ll 2^{-\delta L}\) for any \(\delta<0.7D_2(c/0.7\Vert0.416)\), with \(D_2\) the binary relative entropy. At \(c=c_*\), this exponent is \(0.0128219\ldots\). The large cells cover \(O(2^{0.7L}L^2)\) integers by the count bound; the largest mass of any integer under any tilt in the window is \(0.584^L\), giving a saving with exponent \(0.3-\log_2(1.168)=0.0759597\ldots\). The fixed leading bit and the parity factor change the estimates only by constants. The trivial per-prime weight \(\log p\) changes only a polynomial in \(L\). For real radius \(\rho=q/(1-q)\), the bound in the \(b\)-bit band is therefore \(O((1+\rho)^b 2^{-\delta b})\) for some fixed \(\delta>0\) and all \(b\) (reduce \(\delta\) to absorb polynomials). Summing bands up to \(L\) gives \(O((1+\rho)^L2^{-\delta L})\), since \((1+\rho)2^{-\delta}>1\) uniformly in the window. For \(z=\rho e^{i\varphi}\) with \(|\varphi|\le C/\sqrt L\), take absolute values on the perturbation and note \(|1+z|^L\gg_C(1+\rho)^L\). This proves the claimed preservation of 6.18.

Inside an arbitrary cylinder with at most \(0.0021L\) prescribed positions, at least \((0.7-0.0021)L-O(1)\) of those high digits remain independently fair. The small-cell event remains exponentially rare uniformly in the prescribed values (fixed zeros can only hurt the event); the large cells have combined size \(O(2^{0.7L}L^2)=o(|C|2^{-\delta' L})\) for a fixed \(\delta'>0\), since \(|C|\ge 2^{(1-0.0021)L}\). Thus the change even in the prime count with weight \(b(p)\) instead of \(\log p\) weights is exponentially small relative to \(|C|/L\). This is not a statement about the unweighted count of the surviving set.

## 2. Exact generalization: every fixed shortfall moment has a sharp coefficient

For moment order \(r\ge2\) put \(m=1+r/2\). Let \(s_m\in(0,1)\) satisfy \(s_m+s_m^{-1}=2^m\), and put
\[
 c_m={1\over2}-{m-1\over 2\log_2(1/s_m)}.
\]
An analog of the ordinary block proof from a uniform one-sided deficiency bound \(\int(h-\mu(I))_+^r\ll Xh^{r/2+o(1)}\) attains the infimum \(c_m\): a bad dyadic block contributes \(\gg h^{r+1}\) to the integral at length \(h/2\), so the number of bad blocks is \(X h^{-m+o(1)}\). Comparing entropy then minimizes \(1/2-(m-1)(1/2-u)/(m-H_2(u))\), and at the unique stationary point \(u(1-u)=2^{-2m}\). The optimum is interior and gives the displayed coefficient (for \(m\ge2\), the optimal window exponent is below \(1/2\)).

Conversely, take the synthetic baseline mass 2 on odd integers and 0 on even integers. In each band forbid the odd integers with at most \(\lfloor c_m L\rfloor\) zeros, and use exactly the same dyadic compensation rule, yielding weights between 0 and 4 on odd integers. For a compensation cell of length \(H=2^j\), its bad child has more than half its odd positions forbidden. With \(j-2\) fair lower variable bits (parity fixed), this implies the parent prefix has at most \(c_m L-j/2+O(1)\) zeros. Markov's binomial bound with \(z=s_m^2\) and identities \(1+z=2^m\sqrt z\), \((1+z)z^{-c_m}=2\), gives \(D(H)\ll_m N/H^m\) at the exact endpoint, including the small scales by constants. Each partial endpoint contribution has size \(\ll\min(h,H)\). Integration using at most two partial cells gives
\[
 \int_X^{2X}|\mu_b((x,x+h])-h|^r dx
 \ll_r X+X\sum_{H\le h}H^{r+1-m}+Xh^r\sum_{H>h}H^{1-m}
 \ll_r Xh^{r/2}.
\]
The discrepancy in a prefix is \(O_r(X^{1/m})\); all complete cells/bands balance. The model still excludes all Mersenne witnesses at \(\lfloor c_m L\rfloor\). This addresses all intervals, not just those inspected by the original method. It is a synthetic moment barrier and does not claim the stronger higher moments hold for the primes.

## 3. Numerical checkpoints

\(H_2(c_*)=0.78974191836\ldots\). The moment coefficients at orders \(r=2,2.002,2.02,2.1,3,4\) are respectively \(0.2368377599,0.2367345780,0.2358099032,0.2317845083,0.1942073654,0.1640812599\) (numerical evaluations of the closed form, not claims about prime estimates). Thus even moment order 2.002 with the conjectural scale would beat the stated 0.2368 target. Known higher-moment equivalences or lower bounds do not provide the needed upper bound: see [Chan, Higher moments of primes in short intervals I](https://arxiv.org/pdf/math/0409530) and [de la Bretèche–Fiorilli](https://arxiv.org/pdf/2009.05760); their quoted higher-moment predictions use more than RH.

## 4. Four routes outside the congruence-neutrality hypothesis

### A. Shift-uniform digit variance in short windows (recommended local target)

Let \(y=2^{\lfloor\vartheta\log_2X\rfloor}\), let \(B_v(y)\) be the even \(r<y\) of weight \(\le v\log_2 y\), and \(M=2|B_v|=y^{H_2(v)+o(1)}\). For odd endpoints \(a\equiv\beta\pmod y\), put \(T(a)=\sum_{r\in B_v(y)}1_{a-r\in\mathbb P}\log(a-r)\). **Missing input:** for each odd \(\beta\) and endpoints in a comparable dyadic range, \(\sum_{a\equiv\beta(y)}(T(a)-M)^2\ll (X/y) M X^{o(1)}\). This is the variance scale of a set with \(M\) candidates per window, not the sum of separately squared residue errors. It exploits cancellation across the short window and the translate of a low-digit restriction.

**Deduction.** Chebyshev leaves at most \(X/(yM)X^{o(1)}\) bad windows in the single endpoint class needed for any \(n\). The endpoints \(n-ys\) with high part of weight at most \(u(1-\vartheta)\log_2 X\) number \(X^{(1-\vartheta)H_2(u)+o(1)}\); choose high shifts below \(X/8\). They have the same endpoint class. If \((1-\vartheta)H_2(u)>1-(1+H_2(v))\vartheta\), one has positive \(T\), giving cost \(c=(1-\vartheta)u+\vartheta v\). At equality \(\vartheta=(1-H_2(u))/(1+H_2(v)-H_2(u))\). For \(v=.49\), the optimum is approximately \(0.2329182\); explicit \((u,\vartheta)=(.064,.398)\) has positive exponent slack \(0.0024451\ldots\) and cost .233548. For \(v=.416\), optimum \(0.2039916\ldots\), with explicit \((.04,.438)\) costing .204688. For soft Bernoulli tilt instead of a hard cutoff, natural variance loss is \(\lambda=\log_2(2(v^2+(1-v)^2))\); use \(2-\lambda\) instead of \(1+H_2(v)\). Positive typical weighted mass suffices since the upper weight tail \(\mathrm{wt}> (v+\eta)\log_2 y\) has exponentially small tilted mass. The soft .49 witness still has slack \(0.0023303\ldots\); at .416 the optimum becomes .205874. With a **pointwise** all-window shifted tilt instead, no high bits need be spent and \((v,\vartheta)=(.416,.55)\) would give .2288. None of these shift-uniform assertions follows by differencing the global 6.18. [Maynard's restricted-digit theorem](https://link.springer.com/article/10.1007/s00222-019-00865-6) and [Drmota–Mauduit–Rivat's digit-sum theorem](https://doi.org/10.1112/S0010437X08003898) motivate digital Type I/II estimates; their stated global estimates are not this assertion.

### B. Higher one-sided shortfall moments

**Missing input:** a single \(r>2\) estimate at the scale in §2 (even an exponent saving only near \(\vartheta=.392\) suffices for a small improvement). The deduction is §2. An explicit \(r=2.1,u=.063,\vartheta=.388\) gives slack \(0.0030151\ldots\) and cost .232556. The stronger fourth moment would yield .164082. This is a changed prime-shortage estimate, not a refined congruence count. Interpolating Selberg with the trivial bound \((h-\mu(I))_+\le h\) gives \(Xh^{r-1}\), which leads to exactly the original bad-block exponent and gives no improvement.

### C. Average over target Hamming balls, then repair all exceptional targets

**Missing input:** a uniform mean-square bound \(X^{1-H_2(u)+\tau+o(1)}\) for the prime counts over low-weight translates, normalized by the number of shifts, centered at a model uniformly \(\gg1\) on odd targets. Equivalently for the transference, assume the exceptional count \(\ll X^{1-H_2(u)+\tau+o(1)}\) at budget \(u\log_2X\). An arithmetic approach would estimate the variance against the local singular main term over *Hamming difference weights*, not just use generic pair correlations. An uncentered upper sieve or a positive-density second moment is insufficient.

Subtract any even repair shift in a Hamming ball of weight at most \(v\log_2X\) and size below \(X/8\). These \(X^{H_2(v)+o(1)}\) distinct targets stay comparable to \(X\). If \(H_2(u)+H_2(v)>1+\tau\), at least one is not exceptional; binary carries only decrease total weight. Concavity gives the optimal cost \(2H_2^{-1}((1+\tau)/2)\); at \(\tau=0\) this is .220055729. For \(\tau=.04,u=v=.117\), slack is .00135106 and cost .234. To beat .2368 it suffices that \(\tau<2H_2(.1184)-1=.04948832\ldots\). In contrast feeding Corollary 6.7(ii)'s ordinary near-gap exceptional bound \(X^{1-2u+o(1)}\) into this repair yields .33903595, so the new variance is essential. The countermodel of §1 itself has at least \(X^{H_2(c-u)+o(1)}\) such exceptions along its Mersenne bands, by subtracting any smaller Hamming shift from an anchor; hence it pinpoints a real extra demand in this hypothesis.

### D. A small multiplicative Fourier gain on an entire dyadic residue union

Use a long window of length \(\asymp X\) immediately below the target, and \(q=2^j=X^\kappa\), \(B=\{n-t\bmod q:t\text{ even},\,\mathrm{wt}(t)\le u j\}\) for odd \(n\). Its size is \(q^{H_2(u)+o(1)}\). The main term of the *aggregate* prime mass is \(\asymp X|B|/q\). GRH plus Cauchy–Schwarz over characters gives an error \(X^{1/2+o(1)}|B|^{1/2}\), another manifestation of the neutrality exponent at \(\sigma=0\). **Missing input:** a gain \(q^{-\sigma}\) for this particular signed combination, e.g. from a corresponding arithmetic mean bound across the character errors or a uniform \(\ell^1\) Fourier norm bound for \(1_B\) on the multiplicative group with this power saving over Cauchy–Schwarz. This is not a claim that the latter structural norm bound holds.

With the gain the comparison is \(\kappa(1-H_2(u)/2-\sigma)<1/2\). A binomial upper tail controls the high remainder digits among the selected residues, at cost \((1-\kappa)/2+u\kappa+o(1)\). The infimum is \(1/2-\max_u(1/2-u)/(2-2\sigma-H_2(u))\) for small \(\sigma\); its stationary condition is \(u(1-u)=2^{-2(2-2\sigma)}\). For \(\sigma=.01\), the numerical infimum is .233591999. Explicit \(u=.07,\kappa=.617\) leaves .0020574 exponent slack and gives .23469. This route asks for cancellation or structural Fourier savings beyond the class-averaged second-moment input of Proposition 6.12.

**Priority for further work.** A tiny local bias (e.g. .49) with nearly Poisson variance is a good near-frontier experiment; the hard support loss is only \(1-H_2(.49)\), quadratic in the bias, while the benefit in cost is linear. To turn it into a theorem, the key deliverable is the uniform-in-\(\beta\) inequality in A, not a marginal tilt test. The sharp compensated countermodel proves that neither global tilts nor ordinary Selberg can supply that inequality on their own.
