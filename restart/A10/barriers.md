# A10: barrier theorems

Notation. s_2 = binary digit sum. For Q ⊂ N (a set of "primes"):
f_Q(n) = min{ s_2(n-q) : q in Q, q <= n } (min of empty set = infinity),
E_k^Q(x) = #{ n <= x : f_Q(n) > k },  YES(Q): exists k, f_Q(n) <= k for all large n.
P = primes. W_Q(n,k) = { q in Q, q <= n : s_2(n-q) <= k } (witnesses). L = floor(log_2 n).
"m is a sum of at most k powers of 2 (repeats allowed)" iff s_2(m) <= k (merge equal powers; split 2^a = 2^{a-1}+2^{a-1}).

## Lemma 1 (counting). PROVED
#{ m in [0,n] : s_2(m) <= k } = sum_{j<=k} C(L+1, j) <= (L+2)^k.
Proof. m <= n < 2^{L+1} has at most L+1 bits; choose its j ones. C(N,j) <= N^j/j! <= C(k,j) N^j for j <= k,
so the sum is <= sum_j C(k,j) N^j = (N+1)^k with N = L+1. ∎

## Lemma 2 (amplification; any Q). PROVED (also in the prior run, Lean)
If f_Q(n) > h+d then f_Q(n-s) > h for every s in [0,n-1] with s_2(s) <= d.
Proof. q <= n-s and s_2(n-s-q) <= h give n-q = (n-s-q)+s and s_2(n-q) <= s_2(n-s-q)+s_2(s) <= h+d. ∎
Corollary 2'. If E_h^Q(x) <= A (log x)^C for all large x, then f_Q(n) <= h + floor(C) + 1 for all large n.
Proof. d = floor(C)+1. If f_Q(n) > h+d, the C(L-1, d) values s < 2^{L-1} with s_2(s) = d give distinct
exceptional n - s in [n/2, n], so E_h^Q(n) >= C(L-1,d) >> (log n)^d, contradiction for large n. ∎

## Theorem Y1 (deletion threshold). PROVED
(a) Robustness. If YES(P) holds with budget K and D ⊂ P has #(D ∩ [1,x]) <= A (log x)^C for large x,
    then YES(P \ D) holds with budget K + floor(K + C) + 1.
(b) Fragility. For every nondecreasing w(x) -> infinity there is D ⊂ P with
    #(D ∩ [1,x]) <= (3 log_2 x)^{w(x)+1} for all large x such that, for every fixed k,
    f_{P\D}(n) > k for infinitely many n. So YES(P \ D) fails.
(c) Fixed budget. For each K there is D_K ⊂ P with #(D_K ∩ [1,x]) <= (3 log_2 x)^{K+1} and
    f_{P\D_K}(n) > K infinitely often.
(d) Exceptional-set tradeoff, sharp up to x^{o(1)}:
    (i) every D ⊂ P: E_K^{P\D}(x) <= E_K^P(x) + (log_2 x + 2)^K #(D ∩ [1,x]);
    (ii) for 0 < theta < 1, eps > 0, K fixed: there is D with #(D ∩ [1,x]) <= x^{theta+eps} and
         E_K^{P\D}(x) >= x^theta for all large x.
So YES is invariant under deleting (log x)^{O(1)} primes and is destroyed by deleting (log x)^{w(x)}
primes, any w -> infinity. The threshold is exactly polylogarithmic.

Proof. (a) Every n <= x with f_{P\D}(n) > K and n >= n_0 has all its witnesses (at least one, <= n) in D;
each p in D is a witness for at most (log_2 x + 2)^K values n <= x (n = p + m, Lemma 1). Hence
E_K^{P\D}(x) <= n_0 + A (log x)^C (log_2 x + 2)^K, polylogarithmic; apply Corollary 2' to Q = P \ D.
(d)(i) is the same count.
(b) Let N_j = 2^j, n_j = 2^{N_j} - 1, k_j = floor(w(2^{N_j/2 - 1})) capped at N_j/2. D = union of W_P(n_j, k_j).
Then f_{P\D}(n_j) > k_j and k_j -> infinity. Location: if p <= n_j and p < 2^b, then
n_j - p = (2^{N_j} - 2^b) + (2^b - 1 - p) has s_2 >= N_j - b. So p in W(n_j,k_j) forces p >= 2^{N_j - k_j - 1}
>= 2^{N_j/2 - 1}. Count: D ∩ [1,x] meets W(n_j,k_j) only if x >= 2^{N_j/2-1}, i.e. N_j <= 2 log_2 x + 2,
and then k_j <= w(x). Each W(n_j,k_j) has at most (N_j + 1)^{k_j} <= (2 log_2 x + 3)^{w(x)} elements
(Lemma 1), and at most log_2 log_2 x + 2 indices j qualify. Total <= (3 log_2 x)^{w(x)+1} for large x.
(c) Same with k_j = K.
(d)(ii) Let delta = eps/(2(theta+eps)). Call n admissible if, with b = ceil((1-delta) log_2 n) and
H = floor(n/2^b), both s_2(H) and s_2(H-1) exceed K. If p <= n, p < 2^b and s_2(n-p) <= K: m = n - p lies in
(n - 2^b, n], so floor(m/2^b) is H or H-1, and s_2(m) > K. Contradiction; so all witnesses of an
admissible n exceed 2^b >= n^{1-delta}. Admissible n are a positive proportion of each [2^t, 2^{t+1}) for
t large (H ranges over about 2^{delta t} values; all but O(t^K 2^{...}) have weight > K, and the same for
H-1). Pick T: in each block [2^t, 2^{t+1}) the ceil(2^{theta(t+1)}) smallest admissible n. Then
x^theta <= #(T ∩ [1,x]) <= C_theta x^theta for large x. Delete D = union over n in T of W_P(n,K). Then E_K^{P\D}(x) >= #(T ∩ [1,x]) >= x^theta. A deleted
p <= x lies in W(n,K) with p >= n^{1-delta}, so n <= x^{1/(1-delta)}; hence
#(D ∩ [1,x]) <= C_theta x^{theta/(1-delta)} (2 log_2 x + 2)^K <= x^{theta + eps} for large x, since
theta/(1-delta) <= theta + 2 theta delta < theta + eps. ∎

### What Y1 says a YES proof must use
Call a property Pi of subsets Q ⊂ N h(x)-robust if Pi(P) implies Pi(P \ D) whenever #(D ∩ [1,x]) <= h(x).
Corollary Y1'. If Pi is (log x)^{w(x)}-robust for some w -> infinity, then "Pi(Q) => YES(Q) for all Q"
is false whenever Pi(P) holds (take Q = P \ D from (b)).
If Pi is x^{theta+eps}-robust, Pi cannot imply "E_K^Q(x) <= x^{theta}" (from (d)(ii)).
Robust examples (each perturbs a counting statement by at most #D ∩ [1,x], so the stated form survives
with the implied constant doubled), in the regime theta + eps < the error exponent:
- PNT for Q with any error >= x^{eta}: RH-strength pi_Q(x) = li x + O(x^{1/2} log x) is x^{1/2}-robust.
- GRH-strength pointwise APs uniform in q <= x: x^{1/2}-robust.
- Bombieri–Vinogradov / Elliott–Halberstam level theta_0 with savings (log x)^{-A}: x^{1-theta_0-eps}-robust.
- Short intervals [x, x+x^c] with relative error (log x)^{-A}: x^{c-eps}-robust.
- Exponential sums sum_{q in Q, q<=x} e(alpha q) << x^{1-eta}: x^{1-eta}-robust.
- Primes with restricted digits (Maynard: count x^{c}/log x): x^{c-eps}-robust; Friedlander–Iwaniec
  x^2+y^4 (count x^{3/4}/log x): x^{3/4-eps}-robust; Piatetski-Shapiro primes similarly.
- Density statements on n: "E_k(x) = o(x)" (Gallagher type) and "E_k(x) <= x^{theta}" are robust for
  deletions x^{theta - eps}/(log x)^k by (d)(i).
- Järviniemi-type short-interval bounds behind f(n) <= 0.258 log_2 n: interval counts of size x^{0.45} with
  exceptional sets x^{0.18}: robust at x^{0.18-eps}; they cannot by themselves give o(log n).
Non-robust: any statement detecting a prime in a family of sets of size (log x)^{O(1)} uniformly
(e.g. "n - S_k contains a prime", "an L-bit prime with <= k zeros exists for every L").
Conclusion: a YES proof must contain a prime-detection statement in sets of polylogarithmic size, valid
for every n (not on average). No known theorem about primes is of that kind.
Y1(e) Two explicit corollaries. PROVED
- Subpolynomial exceptional sets do not suffice: if E_K^P(x) = x^{o(1)} for every K, then Q = P \ D from (b) still has
  E_K^Q(x) <= E_K^P(x) + (log_2 x + 2)^K (3 log_2 x)^{w(x)+1} = x^{o(1)} for every K (by (d)(i)), yet YES(Q) fails.
  With Corollary 2' the threshold is exactly polylogarithmic: E_h = O((log x)^C) at one h gives YES.
- Moment (circle-method mean-square) inputs are robust: if Q' = Q \ D then r_k^{Q'}(n) = r_k^Q(n) - #{p in D : s_2(n-p) <= k},
  so for any weights M(n) and p >= 1, |S_p(Q') - S_p(Q)| <= p (2L^k)^{p} #(D ∩ [1,x]) (L+2)^k where
  S_p(Q) = sum_{n<=x} |r_k^Q(n) - M(n)|^p (each deleted prime changes at most (L+2)^k values r(n), each by 1, and
  |r - M| <= L^k + |M|, |M| <= L^k WLOG). So any bound S_p <= V(x) with V(x) >= (log x)^{w(x)+(p+1)k+1} survives the
  deletion of (b) and cannot imply YES. Chebyshev from such a bound gives at best E_k(x) <= V(x)/min M^2.
Y1(f) Quantitative version for growing budgets. PROVED
Let 0 < c < 1/2 and beta > H_2(c) (binary entropy). There is D ⊂ P with #(D ∩ [1,x]) <= x^beta for large x and
f_{P\D}(n) > c log_2 n for infinitely many n. Hence an x^beta-robust property cannot imply
"f(n) <= c log_2 n for all large n" when H_2(c) < beta.
Proof. n_j = 2^{N_j} - 1, N_j = 2^j, k_j = floor(c N_j), D = union of W(n_j, k_j); then f_{P\D}(n_j) >= k_j + 1 > c log_2 n_j.
Fix x, b = ceil(log_2(x+1)). A deleted p <= x from W(n_j, k_j) has m = n_j - p >= 2^{N_j} - 2^b: if N_j > b the top
N_j - b bits of m are 1, so its low b bits carry weight <= k_j - N_j + b <= b(1 - (1-c)N_j/b) <= c b; the number of
such m is <= sum_{i <= cb} C(b, i) <= 2^{H_2(c) b}. If N_j <= b, |W(n_j,k_j)| <= 2^{H_2(c) N_j} <= 2^{H_2(c) b}. Only j with
N_j - b <= k_j, i.e. N_j <= (b+1)/(1-c), contribute: O(log log x) indices. Total <= x^{H_2(c)+o(1)}. ∎
Values of H_2^{-1}(beta): beta = 0.18 -> 0.027, 0.25 -> 0.042, 0.45 -> 0.094, 0.5 -> 0.110, 0.75 -> 0.215,
0.824 -> 0.258, 0.9 -> 0.316. So RH-strength inputs alone (x^{1/2}-robust) cannot prove f(n) <= 0.11 log_2 n, and
inputs robust at x^{0.824} cannot beat Järviniemi's 0.258 (H_2(0.258) = 0.8237).
Hostile check: (a) uses Corollary 2' for Q = P \ D; that corollary needs no property of Q. (b) The
location argument is what keeps deletions near n_j; without it W(n,k) could contain small primes.

## Theorem Y2 (divisor-data barrier, sharp at sqrt n). PROVED
Let n >= 10^4, A ⊂ [n/2, n] ∩ Z with |A| <= sqrt(n)/(4 log n), and 2 <= D <= sqrt(n)/3. There is a bijection
phi: A -> B ⊂ [n/2, n], B containing no prime, with: for every a in A and every integer 1 <= d <= D,
d | a iff d | phi(a); phi(a) = a when a is composite.
Sharpness: for D >= sqrt(n), the data (1_{d|a})_{d<=D} decide primality of every a in [n/2,n].
Proof. Keep composite a. For prime a (a > n/2 > D, so no d in (1,D] divides a) choose phi(a) = q_1 q_2 with
q_1 the least prime > D (q_1 <= 2D, Bertrand) and q_2 a prime in [n/(2 q_1), n/q_1]. Then q_2 >= n/(4D) >=
3 sqrt(n)/4 > D, so no d in (1, D] divides q_1 q_2 except possibly d = q_1 > D: excluded. The interval holds
at least 3X/(5 log X) >= sqrt(n)/(4 log n) primes, X = n/(2q_1) >= 3 sqrt(n)/4 (Rosser–Schoenfeld,
X >= 20.5), so distinct choices exist. ∎
Consequence (sieve-only). Any argument whose input about the candidate set A = {n - m : s_2(m) <= k} is the
divisibility of its elements by integers <= sqrt(n)/3, even exactly and elementwise, cannot prove A contains
a prime: the same input is produced by a prime-free B. Every sieve
of level D <= sqrt(n)/3 that uses only the counts |A_d| (Selberg, beta, Brun and other combinatorial sieves, Type I
sums) is in this class. (The large sieve uses residues beyond 0 and is not covered by this statement.) For A itself |A| <= (L+2)^k; HEURISTIC remark: a set of X integers has no level of distribution beyond
X^{1+o(1)} (most d > X^{1+eps} with A_d >= 1 have expected count < 1), so usable sieve data on A stop at
(log n)^{O(k)}, far below sqrt(n).

## Theorem Y2(r) (divisor data cannot certify almost-primes below n^{1/(r+1)}). PROVED
Fix r >= 1. There is c_r > 0 such that for n large, A ⊂ [n/2, n] with |A| <= n^{1/(2r+2)}, and D <= c_r n^{1/(r+1)},
there is a bijection phi: A -> B ⊂ [n/2, n] with d | a iff d | phi(a) for all d <= D, and Omega(b) >= r+1 for every
b in B (no element of B has <= r prime factors). Sharp: if D >= n^{1/(r+1)}, an element of [n/2, n] with no prime
factor <= D has Omega <= r, so the data certify P_r elements.
Proof. Keep a with Omega(a) > r. Otherwise write a = g a' (g the D-smooth part), Omega(g) = s0. Put
t = r + 1 - s0 >= 1 and X = n/(2g). Since a' > 1 has all prime factors > D (or a' = 1 and then g = a, s0 <= r and
g >= n/2 forces s0 log D >= log(n/2)... handled below), take q_1 < ... < q_{t-1} the least primes > D
(q_i <= 2^i D by Bertrand iterated, so their product is <= 2^{t^2} D^{t-1}) and q_t a prime in
[X/P, 2X/P], P = q_1...q_{t-1}. Then b = g q_1...q_t is in [n/2, n], has the same D-smooth part g (all q_i > D),
hence the same divisibility by every d <= D, and Omega(b) = s0 + t = r + 1. Need q_t > D and enough choices:
X/P >= n/(2g 2^{t^2} D^{t-1}); g is D-smooth with Omega(g) = s0, so g <= D^{s0}, giving
X/P >= n/(2^{t^2+1} D^{r}) >= n^{1/(r+1)} / (2^{(r+1)^2+1} c_r^r). With c_r^{r+1} < 2^{-(r+1)^2-1} this exceeds
D <= c_r n^{1/(r+1)}, so q_t > D; and [X/P, 2X/P] holds >= X/(2P log X) >> n^{1/(r+1)}/log n > 2|A| primes,
enough for images distinct from each other and from the kept elements. (Case a' = 1: g = a <= D^{s0} <= D^r < n/2 for c_r small, impossible as
a >= n/2.) ∎
Reading (A03). Sieving the candidate set n - S_k alone can certify "P_r + k powers" only with divisor information
up to n^{1/(r+1)}, while |n - S_k| = (log n)^{O(k)}; sieve-only arguments on this set need r >> log n/(k log log n).

## Theorem Y3 (residue data mod small primes, covering the large sieve). PROVED
Let eps > 0, n large, P = prod_{p <= Q} p with P <= n^{1-eps} (so Q <= (1 - eps + o(1)) ln n), and A ⊂ [n/2, n] with
|A| <= n^{eps/2}. There is an injection phi: A -> [n/2, n] with phi(a) ≡ a (mod P) for every a and no prime in
phi(A). Hence every statistic of A built from residues modulo divisors of P (large sieve, Type I sums, local
densities, singular series truncated at Q) is shared by a prime-free set.
Proof. Keep composite a. For prime a, the class a mod P meets [n/2, n] in >= n/(2P) - 1 >= n^{eps}/3 integers; by
Brun–Titchmarsh at most 2(n/2)/(phi(P) log(n/(2P))) <= (n/(2P)) (2P/phi(P)) / (eps log n - 1) = o(n/P) of them are
prime (P/phi(P) << log log n). So >= n^{eps}/4 composites are available in each class, more than |A|. ∎
Note. Y2 matches divisibility by all d <= sqrt(n)/3 but not residues; Y3 matches all residues but only modulo
primes up to ~ln n. Neither kind of local information reaches primality.

## Theorem Y4 (YES implies a statement about primes with few binary zeros). PROVED (implication)
If f(n) <= K for all large n, then for every large L there is a prime of bit length in [L-K, L] with at most K
zeros in its binary expansion (in particular infinitely many such primes).
Proof. Take n = 2^L - 1 and p <= n with s_2(n - p) <= K. Writing p with L binary digits (leading zeros allowed),
n - p is the bitwise complement, so the L-digit expansion of p has <= K zeros; leading zeros count, so the bit length
of p is >= L - K and its own expansion has <= K zeros. ∎
Reading. The set of L-bit integers with <= K zeros has size O(L^K) = (log x)^K. Current digit-restriction theorems
for primes (Maynard's missing digits, Bourgain's prescribed binary digits) handle sets of size x^{c}; a YES proof must
in particular detect primes in these polylogarithmic Mersenne-type families, for every length. (A07: certificates for
L <= 3000 show z(L) <= 2.)

## Theorem N1 (fixed coverings, explicit). PROVED (cites Jacobsthal bounds)
[0, 2^k) ⊂ S_k. Hence if M is odd and 2^k >= g(M) (Jacobsthal function), every residue r has some m < 2^k,
s_2(m) <= k, with gcd(r - m, M) = 1. A covering obstruction modulo M (n ≡ r mod M forces every n - m to share
a factor with M) blocks only budgets k < log_2 g(M) <= 2 log_2 omega(M) + O(log log omega(M)) (Iwaniec 1978:
g(M) << (omega log omega)^2). Explicit, weaker than the prior run's absolute (inexplicit) K.
Same bound with n-dependent residues if all moduli are <= y: k < log_2 g(prod_{3<=q<=y} q) = 2 log_2 y + O(log log y).

## Theorem N3 (root-of-unity counts; norm lemma). (i), (ii) PROVED; (iii) VACUOUS (see correction)
Let q be an odd prime, d = ord_q(2), zeta = e^{2 pi i/d}. For r mod q and k >= 1 let
F_k(r) = #{ (a_1..a_k) in (Z/d)^k : 2^{a_1} + ... + 2^{a_k} ≡ r (mod q) }.
(i) Root-of-unity count: N_k(beta) = #{ (a_i) in (Z/d)^k : sum zeta^{a_i} = beta } satisfies
    N_1 <= 1, N_2(beta) <= 2 if beta != 0, N_2(0) = d [d even] (0 if d odd), and N_k(beta) <= 4 d^{k-2}
    for k >= 3, d >= 2.
(ii) Norm lemma: if Sum c_i 2^{e_i} ≡ 0 (mod q) with integers c_i, Sum |c_i| = S, and q > S^{phi(d)}, then
    Sum c_i zeta^{e_i} = 0.
(iii) Consequently, if q > (2k)^{phi(d)}, all solutions of the congruence share one value beta of
    sum zeta^{a_i}, so F_k(r) <= N_k(beta): the killed fraction F_k(r)/d^k is <= 1/d for k = 2 (equality only
    for r ≡ 0, d even, i.e. -1 in <2> mod q) and <= 4/d^2 for k >= 3.
Proof. (i) Two roots of unity with sum beta != 0 lie on both |z| = 1 and |z - beta| = 1: at most 2 points.
For beta = 0, zeta^b = -zeta^a needs d even, d solutions. For k >= 3, fix a_1..a_{k-2}; with
gamma = beta - sum_{i<=k-2} zeta^{a_i}, the pair count is <= 2 unless gamma = 0, when it is <= d. So
N_k(beta) <= 2 d^{k-2} + d N_{k-2}(beta). N_1 <= 1 gives N_3 <= 3d; N_2 <= d (d >= 2) gives N_4 <= 3d^2; if
N_{k-2} <= c d^{k-4} with c <= 4 then N_k <= (2 + c/d) d^{k-2} <= (2 + c/2) d^{k-2} <= 4 d^{k-2}.
(ii) q | Phi_d(2) (as d = ord_q 2), so Phi_d mod q has the root 2 and (Kummer–Dedekind; q ∤ d since d | q-1)
there is a prime ideal Q of Z[zeta] of norm q with zeta ≡ 2 mod Q. Then alpha = Sum c_i zeta^{e_i} is in Q.
If alpha != 0, q divides |N(alpha)| = prod_sigma |sigma(alpha)| <= S^{phi(d)} < q: contradiction.
(iii) Two solutions give a relation with S = 2k; apply (ii). ∎
CORRECTION (hostile check). (iii) never applies for k >= 2: q | Phi_d(2) and |2 - zeta| <= 3 give
q <= Phi_d(2) <= 3^{phi(d)} < (2k)^{phi(d)}; the AM-GM form of the norm bound still needs q > ~2.4^{phi(d)}.
So numeric congruences mod primes q are NOT reduced to cyclotomic identities by (ii). What survives: (i) is the
count used for polynomial (cyclotomic) certificates in N5; (ii) is a lemma with no application here.
Reading. The Crocker / Fermat mechanism for two powers is the codimension-one cancellation 2^a + 2^b ≡ 0
mod F_j (a - b ≡ 2^j mod 2^{j+1}): n ≡ 0 mod 2^{2^r} - 1 kills all pairs with a ≢ b mod 2^r, a fraction
1 - 2^{-r} at cost 2^r bits. As polynomial identities (N5), three or more powers vanish on at most a 3/d^2
share per d; for numeric congruences mod q no such bound is proved (numerically the kill fraction is ~1/q,
and the exact minima in MODEL.md show no class below ~0.7 at three powers). Data: all 33 odd n < 2^36 with f(n) = 3 are ≡ 0 mod 255 =
3·5·17 and 30 of them ≡ 0 mod 65535 (CHECKED, data/fodd36.txt): the budget-2 exceptions are exactly the
Fermat mechanism.

## Lemma N4 (Fermat collapse at two powers). PROVED
Let u = 2^r and 2^u - 1 | n. For a pair m = 2^a + 2^b with a ≢ b (mod u), F_j = 2^{2^j} + 1 divides n - m,
where j = v_2(b - a) < r. Proof: F_j | 2^{2^{j+1}} - 1 | 2^u - 1 | n; b - a = 2^j t with t odd, so
2^{b-a} ≡ (-1)^t = -1 (mod F_j) and F_j | 2^a(1 + 2^{b-a}). ∎
So in the class n ≡ 0 mod 2^u - 1 (density 2^{-u}) every budget-2 candidate pair except the ~L^2/(2u) with
u | b - a is composite (when n - m > F_j); singles 2^a and the surviving pairs remain.
Converse structure (Fermat necessity). For the pair family P_j = {2^a F_j : a >= 0} and a prime q:
if q | F_j, q kills P_j entirely when q | n and not at all otherwise; if q ∤ F_j, q kills one residue class of
a mod ord_q(2) or none. So a congruence certificate killing P_j for a < A either has a prime factor of F_j
dividing n or contains a covering of [0, A) by classes with moduli ord_q(2). (Each a single-power-type
covering, as for p + 2^a.)
At three powers the class is harmless: CHECKED/HEURISTIC, the representation counts r_3(n) of n ≡ 0 mod 255
are larger than average (min over 2·10^6 samples at L = 28: 279 versus 234 for uniform n).

## Theorem N5 (cyclotomic certificates block two powers and no budget k >= 3). PROVED + CHECKED (finite computation)
Class. A cyclotomic certificate for n at budget k is a polynomial F in Z[x] with F(2) = n and, for every
candidate m = 2^{a_1} + ... + 2^{a_k} (distinct a_i >= 1, m < n), some d >= 2 with
Phi_d(x) | F(x) - (x^{a_1} + ... + x^{a_k}) in Z[x]  (then Phi_d(2) >= 3 divides n - m).
Crocker's construction is of this form at k = 2: F = x^N - 1 (N = 2^s), d = 2^{j+1}, j = v_2(a_1 - a_2).
Theorem. Fix k >= 3 and put U_k = min_D [ sum_{d=2}^{D} kappa_k(d) + sum_{d>D} (2 + [d even])/d^2 ],
kappa_k(d) = max_beta #{a in (Z/d)^k : sum zeta_d^{a_i} = beta} / d^k. If deg F = o(L^2), L = floor(log_2 n),
then the fraction of k-sets {a_i} ⊂ [1, L-2] that carry a cyclotomic certificate is <= U_k + o(1) as n -> oo.
CHECKED (code/kappa_exact.py, exact arithmetic in Z[x]/Phi_d): U_5 = 0.7694 (D = 30), U_6 = 0.748.
So for n large, every F with deg F = o((log n)^2) leaves >= 23% of the budget-5 candidates uncertified:
cyclotomic (Crocker-type) certificates cannot prove NO.
Three powers (sharp: Crocker's certificate works at two). The plain union bound fails at k = 3 (U_3 = 1.156),
but a joint computation closes it. Uniform (a,b,c) mod 840: the events for d in G = {2,3,4,6,8} depend on
residues mod 24, those for d = 5 and d = 7 on residues mod 5 and 7, so they are independent for every choice
of the beta_d. Hence the certified fraction is <= 1 - s_G (1 - kappa_3(5))(1 - kappa_3(7))
+ sum_{9 <= d <= D} kappa_3(d) + sum_{d > D} (2 + [d even])/d^2 + o(1), with
  s_G = min over all (beta_d)_{d in G} of the survival = 4107/13824 = 0.29709 (exact, code/cyclo_exact.py:
        values in Z[x]/Phi_d, histogram over 24^3 triples, fiber transform over all 2,273,280 value tuples),
  kappa_3(5) = 0.048, kappa_3(7) = 0.01749 (exact), kappa_3(d) for 9 <= d <= D: rigorous upper bounds
        (code/kappa3.c: grid buckets with neighbourhood sums, which can only overcount), D in data/kappa3_400.txt.
Result with D = 243 (data/kappa3_bound.txt): s_G(1-kappa5)(1-kappa7) = 0.27788, sum_{9..243} kappa_3 <= 0.21282,
tail <= 0.01027, so the uncertified fraction is >= 0.0548 - o(1). So at three powers at least ~5% of candidates carry no cyclotomic certificate.
The adversary in s_G may pick the beta_d independently; actual F(zeta_d) are more constrained, so this only helps.
Four powers: same method, s_G^{(4)} = 132552/331776 = 0.39952 (exact), kappa_4(5) = 0.0384, kappa_4(7) = 0.0100,
and kappa_4(d) <= kappa_3(d) (below): uncertified fraction >= 0.39952·0.9616·0.99 - 0.21282 - 0.01027 = 0.157.
All k >= 5: kappa_k(d) <= kappa_{k-1}(d), since N_k(beta) = sum_a N_{k-1}(beta - zeta^a) <= d max N_{k-1};
so U_k <= U_5 = 0.7694 and >= 23% of candidates are uncertified.
Summary: cyclotomic certificates block budget 2 (Crocker) and no budget k >= 3.
Proof. (a) N_k(beta) := #{a in (Z/d)^k : sum zeta^{a_i} = beta} <= (2 + [d even]) d^{k-2} for k >= 3: as in N3(i),
N_3(beta) = sum_a N_2(beta - zeta^a) with N_2(gamma) <= 2 for gamma != 0 and N_2(0) = d [d even], and gamma = 0
for at most one a; so N_3 <= 2d + d[d even]; then N_k <= d^{k-3} max N_3.
(b) A certificate at d needs phi(d) <= deg(F - m(x)) <= max(deg F, L) =: X (F - m(x) != 0 since its value at 2 is
n - m > 0). Count ordered tuples of distinct a_i in [1, L-2]^k certified at d:
  d <= D (fixed): <= kappa_k(d) d^k ceil(L/d)^k = kappa_k(d) L^k (1 + O(D/L))^k;
  D < d <= L/(k w) (w -> oo slowly): <= (2 + [d even]) d^{k-2} (L/d + 1)^k <= (2 + [d even]) L^k d^{-2} e^{1/w};
  L/(k w) < d <= L: <= 3 d^{k-2} (2L/d)^k; summed: <= 3·2^k L^k · 2kw/L = o(L^k);
  d > L, phi(d) <= X: residues are the exponents themselves; fixing a_4..a_k, the argument of (a) with a_1 in [1,L)
  gives <= 3L, so <= 3 L^{k-2} per d, and #{d : phi(d) <= X} = O(X) = o(L^2): total o(L^k).
Divide by the (1 - O(k^2/L)) L^k ordered tuples. ∎
Hostile check. Candidates with exactly k distinct bits have a unique representation as a sum of <= k powers
(any other has P(1) > s_2(m)), so the polynomial x^{a_1}+...+x^{a_k} is forced; this is why repeated exponents
are excluded. Without a degree bound the condition for one m approaches numeric divisibility Phi_d(2) | n - m (for each such
m some F with F(2) = n has Phi_d | F - m(x)); numeric congruences are the setting of N1 and the prior run.

## Theorem N6 (mixed certificates: cyclotomic identities plus congruences mod bounded primes). PROVED
Fix y. Allow each candidate m to be certified either by a cyclotomic identity as in N5 (deg F = o(L^2)) or by a
prime q <= y with q | n - m. Then there is k(y) such that for every k >= k(y) and n large, a positive share of the
budget-k candidates is certified by neither. So a NO proof cannot rest on cyclotomic identities plus congruences
mod primes of bounded size; its moduli must grow with n.
Proof. Let Q = odd primes <= y, Lambda = lcm(ord_q 2, 1..D). As L -> oo, k-tuples of distinct exponents in [1, L-2]
are asymptotically iid uniform mod Lambda. (a) Congruences: the vector (sum 2^{a_i} mod q)_{q in Q} is a k-step
random walk on prod Z/q whose step law mu has |mu^(t)| < 1 for t != 0 (if the phase sum_q t_q 2^a / q were
constant in a, then a = 0, 1 give sum_q t_q / q in Z, so every t_q ≡ 0). Hence it tends to uniform as k -> oo, and
the share killed (one forbidden residue n mod q per prime) tends to 1 - prod_{q in Q}(1 - 1/q) < 1.
(b) Cyclotomic: kappa_k(d) -> 0 as k -> oo for each d >= 2 (Re zeta_d^a is non-degenerate, so by
Kolmogorov–Rogozin sup_beta P(sum = beta) <= C_d / sqrt(k)); with the k-uniform tail
sum_{d > D} (2 + [d even])/d^2 this gives U_k -> 0. Union of (a) and (b): killed share <= 1 - prod(1 - 1/q) +
o_k(1) + U_k + o_L(1) < 1 for k >= k(y), L >= L_0. ∎

## Theorem N7 (addition barrier for NO, conditional on an exceptional-set bound). PROVED (as an implication)
Suppose E_K^P(x) <= x^theta for some K and theta < 1 (A02's target; the model says much more). Then there is a set A
of composites with #(A ∩ [1,x]) <= x^theta, every element free of prime factors <= c_B (log log x)^B, such that
Q = P ∪ A satisfies YES with budget max(K, J_B) (J_B, c_B from the prior run's bounded-powers theorem: for large odd
n some s <= n/2 with s_2(s) <= J_B leaves n - s free of primes <= c_B (log log n)^B; even n via n - 1).
Proof. For each large n with f_P(n) > K put t_n = n - s_n with s_n as above (t_n composite or prime; if prime, n was
not exceptional at J_B, so take t_n only when composite). A = {t_n}. Then f_Q(n) <= J_B for those n and
#A ∩ [1,x] <= E_K^P(x). ∎
Reading. Under that bound, any property of P preserved by adding x^theta composites that have no small prime
factors (counting statements with error >= x^theta, all local statistics mod small primes) cannot imply NO.
Unconditionally (Gallagher: E_K(x) <= eps x for K >= K(eps)) the same holds for properties robust under adding
eps x such composites for every eps > 0.

## Theorem N8 (numeric congruences: codimension one exists only at two powers, only for even order). PROVED
(cites Garcia–Voloch 1988 / Heath-Brown–Konyagin 2000: for a subgroup H of F_q^* of order d <= q^{3/4} and c != 0,
|H ∩ (H + c)| <= C d^{2/3}, C absolute.)
Let q be an odd prime, d = ord_q(2), H = <2> mod q, r = n mod q, and F_k(r) as in N3. Then:
(i) F_2(0)/d^2 = [d even]/d (q | n kills exactly the pairs with b - a ≡ d/2 mod d, since -1 ∈ H iff d is even);
    for r != 0, F_2(r) = |H ∩ (r - H)|, so F_2(r)/d^2 <= C d^{-4/3} when d <= q^{3/4} (and <= 1/d always).
(ii) For every r, F_3(r) = sum_a F_2(r - 2^a) <= C d^{5/3} + d (at most one a has r ≡ 2^a, contributing F_2(0) <= d),
    so F_3(r)/d^3 <= C d^{-4/3} + d^{-2} when d <= q^{3/4}; for d > q^{3/4}, F_3(r)/d^3 <= 1/d < q^{-3/4}.
Proof. (a,b) -> (2^a, 2^b) is a bijection (Z/d)^2 -> H^2. 2^a + 2^b ≡ r means x + y = r with x, y in H, i.e.
x ∈ H ∩ (r - H); for r != 0 and -1 in H this is H ∩ (H + r') with r' = r (as -H = H); if -1 is not in H, -H is the
other coset and x ∈ H ∩ (r - H) with |H ∩ (r - H)| = |(-H) ∩ (H - r)|, a translate count for a coset, same bound
(the cited estimate is for x - y = c with x, y in a coset pair of H; HYPOTHESIS that the citation covers the coset
case as stated — Heath-Brown–Konyagin's argument does). (ii) sums (i) over the first exponent. ∎
Reading. A single congruence kills a positive share ~1/d of the two-power candidates only through q | n with d even
(Fermat-type, most efficient for prime factors of Fermat numbers, where d ≈ 2 log_2 q); at three powers every prime
with d <= q^{3/4} kills at most O(d^{-4/3}) of the triples — the numeric counterpart of N5. Union bounds over many primes
still fail (generic kills ~1/q sum to log log), so this does not by itself exclude congruence certificates.
Numerical check of the cited bound (all primes q < 60000 with 4 <= d <= q^{3/4}): max_{r != 0} F_2(r)/d^{2/3} = 1.34
(q = 1553, d = 194).
