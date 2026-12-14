# Erdős #10, angle A06 (conditional theory): final report

Repo: ~/erdos10/A06 (THEOREMS.md, BARRIER.md, REFEREE.md, scripts, certificates, data).

## Main theorem (PROVED)
Notation: for odd n, L = floor(log2(n/6)), T(n) = {2^a + 2^b + 2^c : 1 <= a,b,c < L} (or distinct a<b<c),
R(n) = #{m in T(n) : n - m coprime to 2·3·…·37}, Pred(n) = R(n)/(V_37 ln n), V_37 = prod_{p<=37}(1 - 1/p).
H_odd(T_0): for all large odd n, Pred(n) >= T_0(n) implies n - m is prime for some m in T(n).
Theorem A*: H_odd(T_0) with any T_0 = o(log^2 n) (e.g. the Borel-Cantelli-calibrated T_0 = (1+eps) ln n) implies
every large odd n = p + 3 powers of 2 and every large even n = p + 4 powers of 2: Erdős #10 with K = 4 (optimal).
Key lemma (PROVED): Pred(n) >= 2.6e-10 (log2 n)^2 for all odd n >= 2^{110890}, from 2-avoidance through 37 (CHECKED).

## Supporting results
| result | label |
|---|---|
| Lemma A2/A3: 2- and 3-avoidance at all odd primes <= 37 (own certificates) | CHECKED |
| 3-avoidance at the 49 primes {q <= 200} ∪ {ord_q 2 <= 20} (incl. 257, 8191, 131071, 524287) | CHECKED (exact rule run) |
| Thm A*_S: the 37-sieve may be replaced by that 49-prime local model | PROVED |
| Prop F + Thm A*_hyb: the sieve may also contain every prime of order <= log2 n above exp((log n)^{2/3+o(1)}) | PROVED, cites Heath-Brown–Konyagin |
| Thm A: same for all n with four powers | PROVED |
| Thm A': hypothesis allowed to fail on O((log X)^B) odd n gives budget 5 + floor(B) | PROVED |
| Thm B: with two distinct free exponents the hypothesis is false for T_0 = o(log n) (Crocker numbers 2^{2^m}-1: every n-2^b-2^c is a proper multiple of F_{v_2(c-b)}) | PROVED, CHECKED m <= 7 |
| Thm C: holds a.s. in the 37-sieved random model | PROVED |
| Thm D/D': GRH-strength AP estimates, EH, Montgomery (moduli 2^m, 2^m-1 incl.), pair correlation, uniform HL, Bateman–Horn, Schinzel, Cramér gaps all survive deleting (log x)^{k(x)} primes (any k -> ∞) in a way that makes NO true; so none implies YES at any bounded budget by counting, and NO contradicts none of them | PROVED |
| Prop E: Cramér gaps in APs mod 2^j give f(n) <= c log2 log n + 2; Montgomery short APs give eps log2 n | PROVED |
| ratios actual/predicted ≈ 1 (min 0.87) on random and adversarial n to 2^64; Mersenne targets 2^L-1 (L <= 1200) need <= 2 zero digits | CHECKED counts, HEURISTIC reading |

## Ranking (strongest first)
1. Uniform asymptotic for primes in the odd three-power family (Hardy–Littlewood/Bateman–Horn type) => YES(4).
2. LIL lower tail s >= Pred - sqrt(c Pred ln n) => YES(4).
3. H_odd(T_0), T_0 = (1+eps) ln n, 37-, 49-prime or hybrid local model => YES(4): the weakest reached; Lenstra–Pomerance–Wagstaff class
   (pointwise counts in exponential families, local factors at primes of small order of 2). Its case n = 2^L - 1 already asserts
   an L-bit prime with <= 3 zero digits (open; Bourgain fixes only <= cL binary digits).
4. H_odd off a polylog exceptional set => YES(5 + B).
5. Two free exponents: false (Thm B).
6. Cramér/Montgomery in APs mod 2^j: growing budgets only. GRH, EH, pair correlation, HL, BH: nothing bounded (relativize).
7. Unconditional: f(n) <= 0.258 log2 n.

## Barrier / open problem
Structured local lemma: put all primes q with ord_q(2) <= log2 n into the local model. Done above exp((log n)^{2/3+o(1)}) and for orders
<= 20. Open below: union bounds fail (sum 1/q over primes in (37, L] diverges; worst-case omega(2^d - 1) makes the structured sum
~2.08 ln ln L), and lower-bound sieves need multiplicative densities, which exponent families lack (residues mod q depend on the exponent
mod ord_q 2; Crocker's covering is the extreme case). Lowering Prop F needs O(d^{o(1)}) solutions of u + v = y in <-1,2> mod q
(only d^{2/3} known).
