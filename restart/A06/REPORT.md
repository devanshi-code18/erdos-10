# A06 report: weakest hypotheses implying Erdos #10 (v2, 2026-12-13)

Headline (PROVED, Theorem A*): the 37-sieved Cramer-Granville threshold hypothesis for ODD n and THREE powers of 2,
  H_odd(T_0): "for large odd n, if R(n)/(V_37 ln n) >= T_0(n) then some n - (2^{a}+2^{b}+2^{c}), 1 <= a,b,c < log2(n/6),
  is prime" (R(n) = number of these members coprime to 2*3*...*37),
with any T_0 = o(log^2 n), in particular the Borel-Cantelli-calibrated T_0 = (1+eps) ln n, implies YES with budget 4
(odd n: 3 powers; even n: 4 powers). Budget 4 is optimal.
Sharpness (PROVED, Theorem B, self-contained): with TWO distinct free exponents (odd n, two powers; equivalently even n,
three powers) the hypothesis is false for T_0 = o(log n): at Crocker's n = 2^{2^m}-1 every n - 2^b - 2^c (b<c) is a proper
multiple of a Fermat number F_{v_2(c-b)}, while the 37-sieved prediction grows like log n (CHECKED: 0 primes vs 34.9 predicted
at m = 7). Repeat-allowed variant: CITED Ding-Sun-Zhao.
Refinement (PROVED, Prop F + Theorem A*_hyb): the hypothesis may also sieve by every prime of order <= 16 and every prime of
order <= log2 n above exp((log n)^{2/3+o(1)}) (Heath-Brown-Konyagin bound), still giving YES(4).
Barrier (PROVED, BARRIER.md): GRH-strength progression estimates, EH, Montgomery (all moduli incl. 2^m, 2^m-1),
pair correlation (Goldston-Montgomery form), uniform Hardy-Littlewood, Bateman-Horn, Schinzel, Cramer gaps all transfer
to a sparse subset of the primes (deletion of exp(O((log log x)^2)) primes) for which NO holds. So none implies YES at any
bounded budget through prime counting, and a NO answer contradicts none of them in that sense.

## Ranking (strongest first)
| hypothesis | gives | distance from known results |
|---|---|---|
| uniform asymptotic s = Pred (1 + O(log^{-eta})) for the odd 3-power family | YES(4) | asymptotic count of primes in a set of size ~(log n)^3; nothing is known for any explicit polylog-size set |
| LIL lower tail s >= Pred - sqrt(c Pred ln n) | YES(4) | Chernoff-calibrated; numerics: actual/predicted in [0.87, 1.10] on adversarial and random n up to 2^64 |
| H_odd(T_0) (37-sieve, or hybrid sieve with large structured primes), T_0 = (1+eps) ln n (weakest reached) | YES(4) | holds a.s. in the 37-sieved random model (Thm C); its case n = 2^L - 1 asserts an L-bit prime with at most 3 zero digits for every large L (open; Bourgain 2015 prescribes only <= cL binary digits, arXiv 1307.0398) |
| H_odd(T_0) off a set of size O((log X)^B) | YES(5 + floor B) (Thm A') | weaker; pointwise on all but polylog many odd n |
| same with 2 free exponents, T_0 = o(log n) | (would give YES(3)) | FALSE (Thm B) |
| Cramer gaps in progressions mod 2^j | f(n) <= c log2 log n + 2 (Prop E) | relativizes: no bounded budget |
| Montgomery-type short intervals in APs mod 2^j | f(n) <= eps log2 n + 2 | relativizes |
| GRH, EH, Montgomery, pair correlation, uniform HL, Bateman-Horn, Schinzel | no bounded budget via counting | relativize (Thm D) |
| unconditional | f(n) <= 0.258 log2 n | Jarviniemi (shared fact) |

## Where H_odd sits among named conjectures
H_odd is a pointwise prime-count conjecture for an exponential family, calibrated by a Cramer-Granville model with local factors.
That is the class of the Lenstra-Pomerance-Wagstaff conjecture for Mersenne primes (whose constant comes from the fact that every
prime factor of 2^p - 1 is 1 mod 2p, i.e. from primes of small order of 2, the same structured primes as here) and of the
Wagstaff-type heuristics for k 2^n +- 1. Conjectures of this class are not relativizing (they count polylogarithmically many or
fewer primes, so sparse deletions change them), which Theorem D' shows is necessary. H_odd is the three-parameter member of the
class, with the local model at primes <= 37 (or the hybrid model of Thm A*_hyb).

## Converse
NO forces infinitely many odd n with Pred(n) >= 2.6e-10 (log2 n)^2 and no prime in the family (or, at even n, the same for
n - 1): contradicts H_odd for every T_0 = o(log^2 n), its LIL/asymptotic strengthenings, and the 37-sieved random model
(a.s. finitely many such n). By Thm D it contradicts no averaged named conjecture.

## Structural reading
Free exponents phi: prediction ~ (log n)^{phi-1}. phi = 2 sits exactly at the Borel-Cantelli edge (failures expected and
proved to occur); phi = 3 is far above it. Odd n with 3 powers and even n with 4 powers both have phi = 3: this is why the
conditional budget is 4 and why 4 matches the data (first n needing 4 is even; every odd n <= 2^35 needs <= 3).

## Open
Structured local lemma: replace P_37 by 2 prod{q : ord_q(2) <= L}. Needed: R^Q(n) >= V_Q (log n)^{1+eps} for odd n.
Done: primes of order <= 16 (avoidance, CHECKED) and primes above exp((log n)^{2/3+o(1)}) (Prop F). Left: order in (16, L] and
size below exp((log n)^{2/3+o(1)}); generic primes in (37, L^{O(1)}]. Lowering Prop F needs J_q = #{u+v = y in <-1,2>} = O(d^{o(1)})
for tiny subgroups (only d^{2/3} is known).
Obstacle: primes in (37, L^{O(1)}) have divergent sum of 1/q and the exponent classes are correlated across q (as in Crocker's
Fermat-prime covering at phi = 2); union bounds fail, and a lower-bound sieve needs multiplicative densities that this family
does not have. Numerics: R^Q/R in [0.75, 0.87] for odd n.

Files: THEOREMS.md, BARRIER.md, PLAN.md, avoid37*.py/json + verifiers, avoidS.py, family_stats.py, odd_k3.py, scan*.py, data_*.txt.

## Notes
- OD3 (every large odd n is p + at most 3 powers of 2) is strictly stronger than YES(4) and is what H_odd gives
  (Theorem A*). Data: the first odd n needing 3 is 1117175145 and no odd n <= 2^35 needs 4 (prior report's exhaustive run).
- Distance marker (context, not a claim proved here): the sparsest explicit families known to contain primes have size
  x^{c} with c > 0 (short intervals x^{0.525}; x^3 + 2y^3, size x^{2/3}; Bourgain's prescribed binary digits, <= cL fixed digits).
  The families in H_odd have size ~(log x)^3, and the Mersenne case n = 2^L - 1 fixes L - 3 binary digits.
- Plausibility of H_odd against structured coverings (HEURISTIC): a covering of all triples by primes of order d >= 17 needs
  sum_q max_x mu_q^{*3}(x) >= 1, and max mu_q^{*3} <~ (1 + J_q)/d^2; with the true sizes of omega(2^d - 1) this sum is about 0.5,
  while the worst case allowed by omega(2^d - 1) <= d/log2 d is ~2.08 (ln ln L - 1.04). Closing this gap rigorously is the
  structured local lemma.
