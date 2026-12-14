# The remaining analytic input

Let $B(n)=\min_{p\le n}\mathrm{wt}_2(n-p)$, with the minimum over actual primes.

**PROVED.** On the pointwise distribution inputs presently verified, dyadic and Mersenne congruences do not give a uniform $o(\log n)$ budget. A stronger conclusion cannot follow from the precise black-box set in `SHARPNESS.md` and `STRUCTURE.md`: for each $b<0.2579761457\ldots$ those same statements hold for a prime subset having infinitely many targets of weight requirement $>b\log_2n$.

**PROVED criterion for genuinely new input.** Fix $0<\eta<1$. Let $D=2^m\le n/8$, where $m\to\infty$ and $m=o(\log n)$, and fix $r=o(\log n)$. Set $L_1=\lfloor\log_2(n/(4D))\rfloor$. If the number of disjoint prime-poor intervals of width $D$ in $[n/2,n]$ is less than $\binom{L_1}{r}$, where prime-poor means at most $D/(\log n)^A$ primes for some fixed $A>0$, then

$$B(n)\ \le\ r+\min\bigl(m,\ m/2+O_A(\sqrt{m\log\log n})\bigr).$$

Use the distinct intervals $(n-D(a+1),n-Da]$ over $0\le a<2^{L_1}$ of exact weight $r$. Choose a rich one and count the possible low words by Hoeffding, as in `REPORT.md`. This criterion is uniform only where its explicit inequality holds. If $D=\exp(O((\log n)^\eta))$ and the count of arbitrary disjoint poor intervals were at most $\exp(C(\log n)^\eta\log\log n)$, an $r=O((\log n)^\eta)$ with a sufficiently large constant would beat it, and every large $n$ would then have $B(n)=O((\log n)^\eta)$. No such bound on disjoint prime-poor intervals is used as a fact. The benchmark uses $m$ proportional to $\log n$ and an exponent-level exception bound, which is why it yields a positive linear coefficient.

**What constant cost needs.** Even the hypothetical criterion above only gives a growing budget if $m$ grows. Requiring all reduced classes in short intervals at constant ratio $H/q$ is false (moving-endpoint CRT obstruction). The actual constant-cost question is about a prime in the correlated allowed residue set *and* a low-weight high quotient, or about conclusively hitting an explicitly chosen family of sparse shifts. Neither a prime-count mean over locations nor a Fourier bound that treats every character or zero separately supplies this.

**Dead ends checked.** The 2019 cumulative prime-power lower bound cannot be differenced into a translated short-interval lower bound. No proof uses its unverified exact scope at base 2. Prime-digit theorems control the middle distribution or much denser binary restrictions, not the required translates at relative precision. Smooth Mersenne moduli provide many candidates, but the proved interval/modulus exponent gap is too large even for the carry-correct padded construction. Signed residue filters and choosing arbitrary conductor levels preserve the same critical-line obstruction when taking absolute values termwise. Counting thresholds verified at finite scales are not asymptotic evidence by themselves.
