# A12 wildcard: working notes

Notation. k(n) = min_{p<=n prime} s_2(n-p). E_h = {n : k(n) > h}. L = bit length of n. F_r = 2^{2^r}+1.

## Route survey (cold read; one line each)
1. Ergodic averages along B_k (sums of <=k powers of 2). DEAD END: B_k is not a good averaging set (Liouville-type theta with
   2^a theta concentrated near 0 mod 1); for primes the binary count is exactly the circle method; no "every n" content.
2. Dense-model transference. DEAD END: binary problem, so U^2 transference = circle method with Vinogradov minor arcs; gives
   only density statements (Gallagher), never every n.
3. Furstenberg correspondence. DEAD END: the pattern n - B_k(n) has unbounded support; truncation loses the diagonal n.
4. Additive complements (Lorentz/Ruzsa). DEAD END for #10: they construct complements adapted to P; B_k is fixed and its size
   (log x)^k already exceeds the random threshold (log x)^2; the issue is arithmetic structure, not size.
5. Automata / Buchi arithmetic, Mueller PNT for automatic sequences. DEAD END: gives asymptotic frequencies of primes in automatic
   sets; 1_{B_k} has zero density, so frequencies are 0 and say nothing at one scale.
6. Model theory / overspill. DEAD END: #10 is Sigma_2; saturation only gives n in E_K with nonstandard K, whose standard
   content is trivial.
7. Mahler functions / transcendence of sum z^{2^a}. DEAD END: positivity of coefficients of F_P * G_k is not a transcendence
   question.
8. Exponential-polynomial prime values n - sum 2^{a_i} on [0,L]^k (Birch analogue). DEAD END: L^k points versus values of size 2^L;
   every prime-detection method needs a set of size N^{c}; level of distribution of n - B_k(n) is at most its size (polylog).
9. Kolmogorov complexity. DEAD END: incompressibility gives existence of complex primes, not of primes in a simple set.
10. Hilbert cubes in composites. DEAD END: composites (density 1) contain all such configurations; no counting contradiction.
11. Expander mixing on Cay(Z_N, B_k). DEAD END: second eigenvalue ~2^{-k} at xi = N/3 etc.; it is a crude large sieve, needs
    major-arc arithmetic = Gallagher.
12. Structured (cyclotomic) targets: Mersenne n = 2^L - 1, Fermat-divisible n. CHOSEN. Every known lower-bound construction
    (Crocker, Pan, Ding-Sun-Zhao) is a cyclotomic-divisibility construction, and the Mersenne family is a necessary-condition
    test for any YES proof. Least mined for budget >= 3; it decides whether the truth is k = 3 (odd) / 4 (even),
    the Granville-Soundararajan conjecture.

## Results

### R1 (PROVED). Fermat lemma for Mersenne targets.
Let L = 2^v, v >= 2, n = 2^L - 1. For 0 <= a < b <= L-1, n - 2^a - 2^b is composite. Hence
k(n) <= 2 iff n - 2^c is prime for some 0 <= c <= L-1. Equivalently: no L-bit prime has exactly two zero bits when L is a
power of 2.
Proof (v >= 3). h = b-a in [1, L-1], r = v_2(h) <= v-1. Since 2^{r+1} | L, F_r | 2^{2^{r+1}} - 1 | 2^L - 1. Also 2^{2^r} = -1
mod F_r and h/2^r odd give 2^h = -1 mod F_r, so F_r | 2^a(1+2^h) and F_r | n - 2^a - 2^b. Size: n - 2^a - 2^b >= 2^{L-2} - 1
> 2^{L/2} + 1 = F_{v-1} >= F_r for L >= 8, so the remainder is a proper multiple of F_r. Remaining shifts with <= 2 ones (after
carrying): b = 0 (3 | n), b = 2^c (including 2^a + 2^a). QED. (v = 2 fails: 15 - 2 - 8 = 5 = F_1.)
General form: for any L, if an L-bit prime has exactly two zeros at gap h, then h != d/2 mod d for every even d | L
(the full cyclotomic obstruction: q | Phi_d(2), ord_q 2 = d, q | 1+2^h iff h = d/2 mod d).

### R2 (CHECKED). Mersenne targets L = 2^v, v = 3..12: some 2^L - 1 - 2^c is a BPSW probable prime (counts 5,3,8,3,5,2,6,9,3,2).
Command: python3 code/mersenne_pow2.py 12 (output code/mersenne_pow2.out). So k(2^L-1) <= 2 for these (PRP, not proved prime).

### R3 (CHECKED). Odd exceptions at budget 2 below 2^32 are all multiples of 2^16 - 1 = F_0F_1F_2F_3.
Exactly 7 odd n < 2^32 are not p + (at most 2 powers of 2), p <= n:
1117175145, 2544265305, 3147056235, 3366991695, 3472109835, 3621922845, 3861518805; each is 0 mod 65535.
Extension to 2^36 (complete, exact sieve): 33 odd exceptions below 2^36 = 6.87e10. ALL 33 are 0 mod 255 = F_0F_1F_2;
30 of 33 are 0 mod 65535 = F_0F_1F_2F_3 (exceptions 4848148485, 5415281745, 42671808885); none is 0 mod 65537.
Counts by bit length L = 31..36: 1, 6, 6, 4, 6, 10. Each of the 33 has >= 414 representations p + 2^a+2^b+2^c (a<b<c, a>=1)
(code/three.py): Granville-Soundararajan holds for them with a wide margin. Fermat primes F_0..F_4 divide ~45% of their 3-shifts.
Command: code/e2odd2 68719476736 > code/e2odd_2p36.txt.

### R4 (HEURISTIC, with explicit constant). Fermat engine law for odd budget-2 exceptions.
Model: odd n with W_j = 2^{D}-1 | n, D = 2^j, kills every 2-shift with gap h, v_2(h) < j (R1 mechanism). Survivors:
L single shifts plus sum_t (L - tD) pairs with gap tD, about L + L^2/(2D). Each survivor is odd and coprime to W_j:
P(prime) ~ (2/(L ln 2)) * prod_{r<j} F_r/(F_r - 1) ~ 4/(L ln 2). Poisson: P(no prime) ~ exp(-(4/ln 2)(1 + L/(2D))).
Density of the class ~ 2^{-D}. Optimizing D: D* ~ sqrt(2L)/ln 2, giving
   #{odd n <= X in E_2} = X exp(-(2 sqrt 2 + o(1)) sqrt(log_2 X)) up to the power-of-2 restriction on D and local-factor fluctuations.
Consistency: L = 32, D = 16 predicts ~3 in [2^31, 2^32); observed 6. Ding-Sun-Zhao prove >= X exp(-(4+eta) log X logloglog X / loglog X);
the heuristic says the truth is X exp(-Theta(sqrt(log X))), still density 0 (answers Erdos' positive-density question NO, heuristically).
Check against data: sampled survivor-prime counts (code/sample.py, sample2.py) match lambda exactly (L=33: 14.2 for D=8, 8.5 for D=16),
but counts are underdispersed (var/mean ~0.85), so Poisson overstates P(no prime) (by ~e^{0.1 lambda}); D=16 predictions are within
a factor ~2 of observed counts, D=8 overpredicted ~10x. Divisibility structure (all exceptions 0 mod F_0F_1F_2, most 0 mod F_0..F_3)
matches the engine; the sqrt(log X) shape is unchanged by the binomial correction.

### R5 (CHECKED, numbers) No Fermat engine at budget 3.
rho_k(q) := max_r P(sum of k uniform powers of 2 = r mod q). For even d = ord_q 2: rho_2(q) = 1/d (r = 0, the engine) while
rho_3(q) ~ 3/d^2 for sparse q (r = 2^c: a cancelling pair plus one more term). Table: code/rho.py 200000 40.
Consequence (HEURISTIC): divisibility by Fermat-type primes kills at most about half of all 3-shifts; at budget 3 a survivor set of size
>> L^3/log L remains, expected primes >> L^2/log L, so odd E_3 is (heuristically) finite. Supports Granville-Soundararajan.

### R6 (PROVED with a finite exact computation; CHECKED). Fermat-type primes cannot certify budget-3 exceptions.
Statement. Let 16 <= L <= 4096 and let n be any integer. Let Q_L = primes q with ord_q(2) a power of 2 and ord_q(2) <= L
(= the prime factors of F_r with 2^{r+1} <= L). Then
   #{(a,b,c) in [0,L)^3 : some q in Q_L divides n - 2^a - 2^b - 2^c} <= 0.704 L^3,
and <= 0.664 L^3 + o(L^3) as L -> 4096 range grows (B(4096) = 0.6634). For unordered distinct triples the killed fraction is
<= 0.704 L^3/(L(L-1)(L-2)) (<= 0.73 for L >= 100).
Proof. Union bound over q in Q_L. For fixed q with d = ord_q 2 the condition depends only on (a mod d, b mod d, c mod d); with
w_x = #{a in [0,L) : a = x mod d}, the number of bad triples is sum_{x,y,z} w_x w_y w_z [2^x+2^y+2^z = n mod q] <= max_rho of the
same sum. code/boxB.py evaluates this maximum exactly for every q with d <= 128 and every L in [16,4096]; for d >= 256 it uses
max_rho N_q(rho) <= d^3 rho_3(q) and the period-cover bound rho_3(q)(ceil(L/d) d)^3, with rho_3(q) <= (1+M_q)/d^2 where
M_q = max_{s!=0} #{(h1,h2) in H^2 : h1+h2 = s} is computed exactly (H = <2> mod q contains -1, so r_{H+H}(0) = d and
N_q(rho) = sum_{h3} r_{H+H}(rho-h3) <= d + d M_q). Max over L of the resulting sum: 0.7030 (at L = 17). QED.
Inputs: complete factorizations of F_5..F_11 (standard; each factor checked BPSW-PRP and the product checked equal to F_r in
code/kappa3.py). Output: code/kappa3.out, code/boxB.out.
Meaning. Crocker/Pan/DSZ certify every 2-shift composite with exactly these primes (R1: n = 0 mod F_0...F_{j-1} kills all gaps
with v_2(h) < j). R6: the same prime class can never certify more than ~70% of the 3-shifts of any n, for any choice of n mod q.
So an odd budget-3 exception (a counterexample to Granville-Soundararajan) cannot come from the Fermat engine; it needs a
different compositeness source for >= 30% of the ~L^3/6 three-shifts.
Limits. (i) Primes of order > L act on the box without periodic structure (each kills <= L^2 triples) and are not covered.
(ii) Adding odd-order and mixed-order small primes breaks the union bound (3,5,7,11,13,17 already give sum rho_3 > 1), so R6 is
specific to 2-power orders; the general finite-family statement at K = 3 is the prior report's open case (CHECKED there to 10^4).
(iii) All L (PROVED modulo one cited bound). Garcia-Voloch (1988), as stated in Mattarei, arXiv math/0511339 (abstract): for p prime, a != 0, n | p-1 with
(n-1/2)^4 >= p-1, #{(x,y) in F_p^2 : x^n+y^n = a} <= 4 n^{4/3}(p-1)^{2/3}. With G = n-th powers, |G| = d = (p-1)/n, each g has n
preimages, so #{(g1,g2) in G^2 : g1+g2 = a} <= 4 d^{2/3} for every a != 0 (cosets included). For q | F_r, d = 2^{r+1},
q = 2dk+1: if k >= d^{1/3}/2+1 the hypothesis holds ((2k-1)^4 > 2dk), so M_q <= 4 d^{2/3} (here n = (q-1)/d = 2k and (2k-1/2)^4 > (2k-1)^4 > 2dk = q-1); there are at most
(2^r+1)/((4/3)(r+1)) such q (each >= d^{4/3}, product <= F_r). The other q (k < d^{1/3}/2+1) number <= d^{1/3}/2+1 and have
M_q <= d. Tail T(r) = (d^{1/3}/2+1)(1+d)/d^2 + ((2^r+1)/((4/3)(r+1)))(1+4d^{2/3})/d^2; sum_{r>=12} T(r) = 0.026.
With box factors (ceil(L/d)d/L)^3 (worst at L = 2^m+1), code/tail.py gives sup_{L>4096} B(L) <= 0.729.
Hence for EVERY L >= 16: Fermat-type primes of order <= L certify at most 0.73 L^3 of the triples, for every n.

### R7 (CHECKED numerics + HEURISTIC). Engine criterion: excess kill sums S_k(Q) = sum_{q<=Q} (rho_k(q) - 1/q).
rho_k(q) computed exactly by FFT on Z_q for every prime q < 2*10^5 (code/engine_sum.py, output engine_sum.out):
   Q:    10^2   10^3   10^4   5*10^4  10^5   2*10^5
   S_2:  0.557  1.090  1.727  2.193   2.464  2.751   (grows ~linearly in log Q: rho_2(q) >= 1/ord_q(2) for even order)
   S_3:  0.177  0.230  0.271  0.289   0.300  0.310   (increments per decade 0.053, 0.041, 0.029: converging)
Largest S_3 terms: 7 (0.079), 3 (0.042), 31, 73, 257, 127, 89, 23, 17, 683, 2731, 241 (all small order).
Reading. Against k-shifts, a prime q kills its best residue class at rate rho_k(q) while survivors gain the boost q/(q-1);
the net depletion of the singular series is exp(-sum (rho_k - 1/q)) for independent primes, and at most 1 - sum rho for tiling
primes (R6). k = 2: the excess diverges and Fermat primes tile (R1): systematic depletion to O(1) expected primes, i.e. the engine.
k = 3: the excess converges (~0.35) and tiling is capped by R6; so every n keeps >> L^2 expected 3-shift primes.
Coordinate-descent search for the minimal truncated singular series (code/minsing.py, box exponents 1..63 or 1..511):
k = 2: 0.175 (y=20), 0.127 (50), 0.046 (100), 0.000 (300, box 63: a complete covering of all 2-shifts by primes <= 300);
k = 3: 0.69 (20), 0.64 (50), 0.60 (100), 0.50 (300); box 511: 0.70 (50), 0.77 (300), 0.57 (1000) (local search, noisy).
HEURISTIC consequence: odd budget-3 exceptions need luck against lambda_3 >= c L^2: finitely many. Supports Granville-Soundararajan
and the prediction lim sup k(n) = 4.

### R4' (HEURISTIC, validated). Local-factor model (code/model3.py): P(odd n in E_2) = prod_{shifts s} (1 - p_s),
p_s = (2/ln(n-s)) prod_{3<=q<400} [q !| n-s] q/(q-1), averaged over n in each engine class (n = 0 mod 2^D-1, F_j !| n, D = 8,16,32).
Predicted counts of odd E_2 in [2^{L-1}, 2^L), L = 31..36: 1.1, 4.3, 3.4, 4.4, 6.9, 10.3 (total 30.3); observed 1, 6, 6, 4, 6, 10
(total 33). Extrapolation (code/model5.py, log n approximation): -ln(density of odd E_2 at L bits)/sqrt(L) = 3.54, 3.41, 3.27,
3.23, 3.18, 3.23, 3.27, 3.31, 3.24 for L = 36, 48, 64, 80, 96, 128, 160, 192, 256; the D = 16 engine dominates up to L ~ 256.
Conjecture: #{odd n <= X : n != p + (<= 2 powers of 2)} = X exp(-(c + o(1)) sqrt(log_2 X)), c ~ 3.2 on this range
(power-of-2 restriction on D makes c oscillate slowly). Same model at budget 3: lambda_3 ~ 0.44 L^2 even for engine n,
so the expected number of odd budget-3 exceptions above 2^20 is < 10^{-100}: Granville-Soundararajan is heuristically safe.
R2 extended: one-zero PRPs 2^L-1-2^c exist for L = 2^13 (c = 154) and 2^14 (c = 580) (code/mers_par.py).
