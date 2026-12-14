# NC_K(s0): no clique-free covering blocks a fixed budget (proof with explicit dependencies)

Status labels: [R] refereed SOUND in this project; [C] cited from the literature (source named); [P] proved here;
[S] sketch-level step, still to be written out or pinned; [O] open input.

## Statement
Notation:
- H large; n in [2^{H-1}, 2^H); t = (a_1..a_K) in [0,H)^K uniform; s(t) = sum 2^{a_i}; d_q = ord_q 2.
- A prime q is "dense" if d_q > Z0 and q < d_q^{10}, and "sparse" if d_q > Z0 and q >= d_q^{10}.
- A "common-period clique of size m" in P is a set of m dense primes q <= A'H whose orders all divide one integer L' with
  L' < (prod q)^{delta}.

Theorem NC_K(s0). For every A >= 1 and s0 >= 1 there are K, Z0, delta, A', c > 0 with the following property. Let P be a set
of odd primes with prod P <= 2^{AH} and no common-period clique of size > s0. Then for every n and every choice of residues r_q,
  #{t : s(t) != r_q (mod q) for all q in P} >= c·H^K/log H.
Corollary: no CRT covering with such P (W = prod P <= n^A) makes every n - (sum of K powers of 2) composite.

Dependencies:
- [R] uniform congruence avoidance (prior report) at budget K >= K_univ;
- [R] subgroup atom lemma at budget K >= K_{A'}, A' > 2;
- [C] Bourgain–Chang GAFA 16 (2006), Cor 4.5 (short orbits, few prime factors) and Thm 4.7;
- [C] Bourgain, J. Anal. Math. 97 (2005) [B3], known here only through B–C Remark 4.8 and Kim, IJNT (arXiv 1509.03768) Thm 2.3:
  complete subgroup sums mod any q, |H| > q^delta, saving q^{-eps(delta)}, uniform in omega(q);
- [C] linear (beta-)sieve lower bound and fundamental lemma (Iwaniec; Friedlander–Iwaniec, Opera de Cribro);
- [S] lemma PS and the pre-sifted composition (below);
- [O] none for the clique-free statement; dropping the clique-free hypothesis needs (b2).

## Proof
Step 0. Classes of P: head (d_q <= Z0); sparse; dense small (q < H^{gamma/s}); dense medium/large (H^{gamma/s} <= q <= A'H);
big (q > A'H, not sparse). Parameter order: A, then K >= max(K_univ, K_{A'}), then Z0, then s, gamma, eta0, then A', L.

Step 1, head [R][P]. The head events depend on t mod L0 = lcm{d <= Z0}, a fixed modulus. The head is finite with finitely many
residue choices, and each choice leaves a nonempty avoiding set in (Z/L0)^K by [R]. So the avoiding set G has
|G| >= u0·L0^K, u0 = u0(Z0,K) > 0. Fix a cell c in G; each a_i ranges over a progression mod L0 in [0,H). Up to O(L0/H),
the cells carry mass u0.

Step 2, sparse primes [R][P]. On a cell, 2^{a_i} ranges over a coset of <2^{L0}> mod q, of order >= d_q/L0. The atom lemma
gives Pr_cell(A_q) <= 1/q + C (d_q/L0)^{-A'}.
- d_q >= H^beta: sum over sparse q of 1/q + C(d_q/L0)^{-A'} is <= sum_{d >= H^beta} d(d^{-10} + C L0^{A'} d^{-A'}) = o(1/log H).
  Absolute union bound.
- d_q < H^beta: relative union bound. Pr(A_q and survive) = sum over classes b mod d_q in A_q of Pr(t = b)·Pr(survive | t = b).
  The inner factor is an upper-bound sieve on a progression cell mod L0·d_q <= H^{beta+o(1)}, bounded by (F/f)(1+o(1)) times
  the cell survival lower bound. Total factor (F/f)·sum_{d > Z0} d(d^{-10} + C L0^{A'} d^{-A'}) <= 1/4 for Z0 large. [S: the
  progression-cell sieve is the same argument as Step 3 with M <= H^{beta}.]

Step 3, dense primes: the sieve [C][S].
- Pre-sieve: small dense primes, fundamental-lemma weights lambda^±, level H^gamma, sifting limit H^{gamma/s}.
- Main sieve: medium/large dense primes, lower beta-sieve, level D = (A'H)^{2+eta}, sifting limit A'H. Since s_main = 2 + eta' > 2,
  f(s_main) > 0 (the margin table: positive iff the level exponent exceeds 2).
- Composition [S]: S >= sum_{d1} lambda^-_{d1} S(A_{d1}, P_main), then lower/upper main-sieve bounds by the sign of lambda^-_{d1}
  (pre-sifted combinatorial sieve, Opera de Cribro ch. 6; citation to pin).
Main term with the TRUE pre-sieve densities. Pre-sieve moduli d1 <= H^gamma are periodic in the box (period <= d1), so the box
law mod d1 is the complete-model law: nu(d1) = (1/d1)·sum_{d'|d1} S(d'), with S(d') = sum over primitive xi mod d' of
phi(xi)^K e(-xi r/d'), and phi the complete subgroup-orbit average.
- No clique in d' [C]: |<2> mod d'| >= d'^delta, so [B3] gives |phi| <= d'^{-eps(delta)}, hence |S(d')| <= d'^{1-eps3·K}.
- d' containing a clique of size <= s0 [C]: B–C Thm 4.7 with C0 = s0 + 1 gives the same with a smaller eps3.
- Lemma PS [S]: sum_e lambda^±_{d'e} g(e) = mu(d')·(V/V_{d'})·(1 + O(e^{-s} C^{omega(d')})).
- Hence the main term is V_pre·(1 + O(Z0^{2(1-eps3 K)}) + O(e^{-s})), with V_pre = prod over small dense q of (1 - nu(q)).
- Pre-sieve error terms need multi-prime upper bounds nu(d) <= 2^{omega(d)} prod nu(q). These follow from the same S-bounds
  (sum over at most 2^omega conductors). This is where clique-freeness is used.
Remainder of the main sieve, for d = d1·d2 with d2 | P_main, d2 <= D, omega(d2) <= (2+eta)s/gamma =: r.
- Fourier in the conductor d'1·d'2. Let M = lcm of the orders of d'1 (<= H^gamma). Move into the periodic part every q | d'2 with
  ord_q(2^M) < H^{eta0}; iterate (at most r steps). The periodic part then has period M' <= H^{gamma + r·eta0}.
- Non-periodic part nonempty: split a mod M'. The inner sums are B–C Cor 4.5 sums for theta = 2^{M'} modulo a product of
  <= r primes, each with ord(theta) >= H^{eta0} >= N^{delta'}, of length H/M' >= N^{delta'}. So |phi| <= H^{1-eps}·M'^{eps}/H. [C]
- Non-periodic part empty: the conductor is periodic and is already part of the exact complete law. There is no remainder,
  because the main sieve's densities on these moduli are taken from the complete law (same PS argument).
- Sum: sum_{d<=D·H^gamma} |R(d)| <= D·H^{gamma}·H^{-eps·(K-2)}·H^{o(1)} = o(1/log H) once K > (3+eta+gamma)/eps + 2.
Survivors from dense primes on the cell: >= (f(s_main)·(1 - 1/10) - o(1))·V_dense·|cell|, with V_dense >> 1/log H.

Step 4, big primes [C][P]. Constants A', L.
- A'H < q <= H^{2-2/K}: Korobov (d_q >= H) or B–C one prime (q^{1/10} <= d_q < H). Parseval:
  Pr(A_q) <= 1/q + max|phi|^{K-2}(1/H + 1/d_q).
- H^{2-2/K} < q <= H^L, d_q >= q^{1/L}: B–C one prime with eps = 1/L.
- q > H^L, d_q >= H: N_q <= H^{K-1}.
- Totals: A/(A' log2 H) + A/(L log2 H) + o(1/log H). Choose A', L with this below f·u0·e^{-gamma}/(8 log H)·(1+o(1)).
- Big primes with d_q < q^{1/L}: sparse once L >= 10, so Step 2.
Conclusion: survivors >= u0·(f(s_main)/2)·V_dense·H^K·(1 - o(1)) >> H^K/log H.

## What is open
(b2) Drop the clique-free hypothesis: a multi-prime upper bound nu_cm(d) <= C^{omega(d)} prod nu(q) for d <= H^gamma
containing an unbounded common-period clique of small dense primes, with matching control of S(d') in the PS main term.
This is G1's cluster lemma, unbounded cliques. Counting cliques (Zsigmondy) needs an Omega-type upper bound on dense prime
factors of 2^{L'} - 1. Treating a clique as one periodic unit needs joint laws of units with different periods, which is the same
obstruction one level up.

## What must still be pinned before a referee can sign off
1. The [B3] statement from the original paper (it is used only through two restatements).
2. Lemma PS and the pre-sifted composition (standard in spirit; precise source or proof needed).
3. The progression-cell sieve in Step 2 (routine repetition of Step 3).
4. Explicit dependence of the constants (K is ineffective: BGK-type eps in [R], [B3], B–C).

## Referee verdict (phase3-F3-NC_K): NC_K(s0) is NOT a theorem yet. The head/tail interface is the exact obstruction.
The referee's point (accepted). On a cell mod L0, a non-head prime q acts through the subgroup <2^{L0}> of size
t_q = d_q/gcd(d_q, L0), not through <2> of size d_q.
- For d_q = 2g with g | L0, t_q = 2: the K-sum on a cell takes <= 2^K values mod q, and the cell density is 0 or >= 2^{-K}.
- Zsigmondy gives such primes for every divisor g of L0 with 2g not dividing L0, i.e. at least about tau(L0) of them.
- Step 2's bound sum_{d>Z0} C L0^{A'} d^{-A'} <= 1/4 is false as written, and Step 3's use of [B3] / S(d') for <2> instead of
  <2^{L0}> is wrong for these primes.
- Smaller fixes, accepted: route Step 2's incomplete orbits through Step 4; fix the A/A' symbol clash; put the missing L0 factor
  in Step 4.

### Does the coordinator's "one periodic block" idea close it? No. Precise reason.
Idea: drop the cells and run the sieve on the joint exact law of the head together with every prime whose order shares a large
factor with L0, as one periodic block of period L_B = lcm of their orders.
1. The block is not closed under its own definition. Put t_q(L) = d_q/gcd(d_q, L). The primes that must join the block are those
   with small relative order t_q(L_B) <= T: their conditional densities, given the block's avoidance event, can be inflated up to
   min(1, 2^K/(u·q)), or up to C·t^{-A} per cell. Adding them multiplies L_B by lcm{t_q}. Since P may contain a Zsigmondy prime of
   order t·g for every divisor g | L_B and every small t, the adversary can force lcm{t_q} >= prod_{t prime <= X} t = e^{(1+o(1))X},
   so L_B > H^{1-eps} once X ~ log H.
2. Starting instead from the largest periodic head, all primes with order dividing L_Z = lcm(1..Z), Z = (1-eps) ln H (period
   ~H^{1-eps}, complete-model survival >= (log H)^{-C0} by the prior report's (5), no transfer needed), still leaves primes with
   t_q(L_Z) = 2: orders 2g, g | L_Z, v_2(g) = v_2(L_Z). There can be tau(L_Z) = H^{o(1)} of them, each with conditional
   density up to 2^K/(u·q) instead of 1/q. Their reciprocal mass is controlled only by sum_{g|L_Z} (1+log 2g)/(2g) (eq. (1)),
   which can be ~ log H · log log H in the worst case: far too large for a union bound and outside dimension 1 for a sieve.
3. Averaging over cells instead of conditioning does not help unconditionally. The correlation of A_q with the head event runs
   through t mod gcd(d_q, L), and the adversary chooses the head residues and r_q together. This is a covering-system
   cooperation between the head and its near-multiples, and the uniform congruence theorem controls it only in the complete
   model (periodic exponents), not in the box once the joint period exceeds H.
### Exact obstruction (what would close NC_K's interface)
HS (head-smooth interface). For some periodic head period L <= H^{1-eps}: the primes q in P with small relative order
t_q(L) in [2, T] have total conditional excess
  sum_q ( Pr(A_q | head avoids) - 1/q )_+  <= epsilon
uniformly over head residues and the r_q. Equivalently, near-head primes cannot cooperate with the head beyond their
reciprocal mass. HS would follow from either:
- (i) an upper bound on the number (or reciprocal mass) of primes of P with orders in {t·g : g | L, t <= T}: an Omega-type /
  primitive-divisor counting statement, open for the same reason as (b2); or
- (ii) a spread statement for the head-avoiding set G in its projections (Z/g)^K: open, because G is adversarial.
Status: NC_K(s0) is reduced to HS plus (b2) plus PS (pinned by G2 for blocked Brun weights). HS is G1's head-smooth obstruction;
enlarging the head recurses, as the referee said. I do not have a proof of HS.
