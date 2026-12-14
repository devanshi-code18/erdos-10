# A local Romanoff theorem in binary digit cylinders

## PROVED

Let `C` range over cylinders of `L`-bit odd integers with leading bit 1, so bit 0 and bit `L-1` are both fixed. A cylinder fixes an arbitrary set of positions and leaves the remaining positions free. There is an absolute `rho>0` such that the following holds. Fix `epsilon>0`. For all large `L`, uniformly in `C`, suppose at most `rho L` positions are fixed and the free positions contain a contiguous block of length `h>=epsilon L`. For every subset `J` of at least `epsilon L` free positions, at least `c_epsilon |C|` of the integers `n` in `C` have a representation `n=p+2^j` with `j in J`, prime `p>=2^(L-2)`, and `p` in the same cylinder. One can take the representation without any carry: `p_j=0`, `n_j=1`, and all other digits agree. The implied constant and the minimum `L` do not depend on the fixed digits or the positions.

At least `c'_epsilon |C|` of the inputs can also be required to be composite: the count of primes in `C` itself is `O(|C|/L)` by the same prescribed-bit theorem. This gives a large explicitly constructed family in every such cylinder: generate its primes, and set one of the designated zero digits to 1. The image, not the entire cylinder, is proved to have budget one; membership in the image uses prime seeds. The cylinder hypothesis is entirely digital. Without a long free block the same argument gives `>> |C|/L`, by using just one `j` and the first-moment calculation below. No claim of full coverage of any prime-independent large cylinder is made.

### First moment

Let `R(n)` count the indicated representations. For each `j in J` they correspond bijectively to primes in `C` with bit `j` set to 0. Hence `[p>=2^(L-2)]` is automatic (in fact `p>=2^(L-1)` in this construction). Use [Bourgain's prescribed-bit theorem, §1](https://arxiv.org/pdf/1307.0398) with `rho` less than half its absolute constant; bit 0 already equals 1, and fixing one additional bit remains in range for all large `L`. If `C` has `d` free bits then there are uniformly `(1+o(1)) 2^d/log(2^L)` primes in each of these half-cylinders. Summing over `J` gives `sum_{n in C} R(n) >>_epsilon |C|` and `sum_{n in C} R(n) << |C|`.

### Two-prime estimate in a free block

Write `S(D)=prod_{ell | D, ell odd prime} (1+1/(ell-2))` for a nonzero integer `D`. Uniformly in an offset `A`, a nonnegative `a`, and distinct `j,k`, the number of `0<=y<H` for which both `A+2^a y-2^j` and `A+2^a y-2^k` are primes exceeding `H^(1/4)` is

```
<< H S(2^j-2^k)/(log H)^2.
```

Here `H` is an integer tending to infinity. To prove this, sieve by odd primes only. For an odd prime `ell`, the product of the two forms has `nu(ell)=1` root modulo `ell` if `ell | (2^j-2^k)`, and 2 otherwise, since `2^a` is invertible. For odd squarefree `d`, by the Chinese remainder theorem the root count is multiplicative, and the number of `y` in the range with `d` dividing the product is `H g(d)+O(nu(d))`, where `g(d)=nu(d)/d`.

Here are the upper-bound sieve details. Put `D_0=floor(H^(1/4))`, let all `d,l,e,m` in the sieve sums be odd squarefree, and define multiplicatively `v(ell)=g(ell)/(1-g(ell))`. Put `G=sum_{l<=D_0} v(l)`. For real weights `lambda_d` supported on `d<=D_0` with `lambda_1=1`, the square of the sum of `lambda_d` over the divisors of the product majorizes the simultaneous prime indicator in the claim: at a counted pair neither prime has any divisor in `[2,D_0]`. The sum of these squares over `y` is

```
H sum_{d,e} lambda_d lambda_e g(lcm(d,e)) + O(sum_{d,e} |lambda_d lambda_e| nu(lcm(d,e))).
```

Since `g(lcm(d,e))=g(d)g(e) sum_{l|gcd(d,e)} 1/v(l)`, its main coefficient is `sum_l z_l^2/v(l)` with `z_l=sum_{l|d} lambda_d g(d)`. Take `z_l=mu(l)v(l)/G` on `l<=D_0` and invert on multiples. This gives `lambda_1=1`, main coefficient `1/G`, and

```
lambda_d = mu(d) v(d)/(g(d)G) sum_{m<=D_0/d, gcd(m,d)=1} v(m).
```

Since `sum_{e|d} v(e)=v(d)/g(d)`, the same numerator without sign counts the terms indexed by `em<=D_0` of `G`, each once, so `|lambda_d|<=1`. Thus the error is at most `O((sum_{d<=D_0} tau(d))^2)=O(D_0^2 log^2 D_0)` using `nu(lcm(d,e))<=nu(d)nu(e)`. This is negligible compared with `H/(log H)^2`.

For the required lower bound on `G`, put `z=D_0^kappa` for a sufficiently small fixed positive `kappa`. Give each odd prime `ell<=z` independent inclusion probability `g(ell)`, and let `l` be their selected product. Its distribution is proportional to `v(l)` on the divisors of their product, with total weight `M=prod_{3<=ell<=z}(1-g(ell))^-1`. Also `E(log l) <= 2 sum_{ell<=z} log(ell)/ell << log z`, by Chebyshev's bound and partial summation. Choosing `kappa` small makes `E(log l)<=log D_0/2`. By Markov's inequality, `G>=M/2`. Finally, Mertens' theorem and the generic local factors give

```
M >= prod_{3<=ell<=z}(1-2/ell)^-1 / S(2^j-2^k) >> (log H)^2 / S(2^j-2^k).
```

Indeed `(1-2/ell)^-1 >= (1-1/ell)^-2`; each odd prime dividing the difference changes the generic factor by `(ell-2)/(ell-1)`, and dropping the cutoff for these corrections only decreases the lower bound. This proves the two-prime estimate, uniformly in all offsets, powers, and block locations.

### Romanoff weight bound

For every `T>=1`, `sum_{1<=t<=T} S(2^t-1) << T`. For odd squarefree `v`, put `w(v)=prod_{ell|v}1/(ell-2)`, and let `ord_v(2)` be the order of 2 modulo `v` (define the order for `v=1` to be 1). Expand the products and count multiples of the order; the sum is at most `T sum_v w(v)/ord_v(2)`. This last series converges: for integer `U>=2`, all primes in any `v` with order at most `U` divide `P_U=prod_{t<=U}(2^t-1)`, with `log P_U=O(U^2)`. The weights of these `v` sum to at most `prod_{ell|P_U}(1+1/(ell-2)) << log U`. For the primes `ell<=U^2`, this follows from Mertens, since `1+1/(ell-2)=1+1/ell+O(1/ell^2)`; for the primes `ell>U^2`, the sum of their reciprocals is `O(1/log U)` by the bound on `log P_U` and the resulting bound on their number. Divide the order range into `[2^u,2^(u+1))` and sum `O((u+1)2^-u)`, plus `v=1`. This proves the claim.

### Second moment and conclusion

With `h` consecutive free positions starting at position `a`, each assignment of the other `d-h` free bits makes `n=A+2^a y`, `0<=y<2^h=H`. In the off-diagonal `j,k` contribution, ignore the restrictions on bits `n_j,n_k` but count only primes exceeding `H^(1/4)`. This omits none of the legitimate pairs, since both primes in `C` have their leading bit 1. The two-prime estimate across `2^(d-h)` choices then gives `<<_epsilon |C| S(2^j-2^k)/L^2`. For distinct `j,k` this weight is `S(2^|j-k|-1)`. Each positive gap has at most `2L` ordered pairs, so the Romanoff weight bound gives `sum_{n in C} R(n)^2 <<_epsilon |C|`, including the first moment on the diagonal. Cauchy–Schwarz gives the stated positive relative fraction.

### Even cylinders

A corresponding statement with budget two holds in even cylinders with the same hypotheses, allowing constants to change. Ensure the lowest occupied bit above bit 0 is at a fixed position `i`: consider the smallest `i>=1` that is not forced to zero, and fix it to 1 if it is free, losing at most half the cylinder; this `i` exists since the leading digit is 1. Subtracting 1 from these even integers flips just the now-fixed positions `0,...,i`, and is a bijection to a cylinder of odd integers. For large `L`, `i<L-1` because the original cylinder had a linear number of free bits. Removing the single new fixed position from a long free block leaves a consecutive subblock of length at least `(h-1)/2`; similarly at most one position is lost from `J`. At most half of the original allowed fraction of fixed positions may be used in the even hypothesis, so the addition of one fixed bit remains within the odd theorem for all large `L`. Apply the odd theorem and append `2^0` to the shift to recover the original even inputs.
