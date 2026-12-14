# F3 phase 4, milestone 1: the BBMST distortion method on exponent-side CRT

Labels: PROVED / CHECKED / HYPOTHESIS. [R] = refereed in this project, [E] = paper proof in the earlier report,
[C] = cited literature. Notation: H = log2 n, t = (a_1..a_K) uniform in the box [0,H)^K, d_q = ord_q 2,
A_q = {t : sum 2^{a_i} = r_q mod q}, prod P <= 2^{AH}.

## Verdict
- (1) The key lemma transfers verbatim to the COMPLETE exponent model, where t is uniform mod L = lcm(d_q). This is not new:
  the earlier report's proof of uniform congruence avoidance is exactly a Hough/BBMST distortion over the order-primes l
  (layers by P^+(d_q), delta_q = q^{-1/4}, leak E[alpha_q^2]/delta_q, density factor theta(n)) [E]. Its quantitative form (5)
  gives survival >= (log 3Z)^{-C0} for all primes with d_q <= Z, at a fixed budget K [E].
- (3) It does NOT transfer to the box. The method fails at its first structural requirement, not at the moment estimates.
  Exact point below.
- (2) A referee-ready unconditional NC_K is therefore not available by this route. What the method does give in the box is a
  new structured theorem (Theorem S below). It covers every prime set whose small-order part has a common period
  Q <= exp((log H)^c), with unbounded cliques and head-smooth structure allowed, plus the whole high-order tail.

## Where it fails (PROVED, the precise obstruction)
BBMST needs a filtration F_1 c F_2 c ... by coordinates (a mod Q_k), Q_k = prod_{l <= l_k} l^{v_l}. At stage k the conditional
law of the next coordinate (a mod l_k^{v}) given F_{k-1} must be uniform, and must be freely re-weightable.
- Key lemma: on any coordinate set S the distorted density is <= prod_{l in S}(1 + O(delta_l)) times uniform. It presupposes
  that the sample space is the product prod_l (Z/l^{v_l})^K with the uniform law, i.e. independence across the primes l of the
  exponent lcm.
- In the box, given a mod Q_{k-1}, each exponent ranges over a progression of length H/Q_{k-1}. The next coordinate is
  equidistributed only while Q_{k-1}·l_k^{v} <= H^{1-eps}. So the filtration stops at a total modulus ~H. Beyond it the
  coordinates are determined by the ones already chosen: a < H is one integer.
- Every event A_q not measurable w.r.t. some Q <= H^{1-eps} cannot be "decided" inside the filtration. It gets only
  first-moment control, E_nu[1_{A_q}] ~ 1/q. The method's power, the leak E[alpha^2]/delta at the deciding stage, needs
  re-weighting at that stage, so pair correlations alone cannot substitute. Q2 does give the second moments
  E_box[f_q f_q'] for large-order pairs, but there is no free coordinate left to distort.
- These undecided events carry unbounded mass. For P = all primes <= AH (affordable: prod <= 2^{AH}), almost all q in
  (ln H, H^{1-eps'}) have d_q >= q^{1/2} (Erdős–Murty) and orders not dividing any Q <= H^{1-eps}. So the undecided reciprocal
  mass is >= log((1-eps') log H / log log H) - O(1) ~ log log H. Union bounds fail.
- Shrinking the filtration does not help either. Relative bounds on cells mod Q fail for huge primes (q > H^L, d_q >= H) once
  Q is a power of H. On a cell each such prime can kill a fraction Q/H, and P may contain ~AH/(L log H) of them.
- Conclusion: in the box the distortion method can carry only a head of period Q <= H^{o(1)}. Everything else must be done
  by a sieve, and there the head-smooth interface (HS) and the cluster lemma (CL) reappear unchanged. The positive correlation
  of cliques is tolerated only inside the head.

## Theorem S (PROVED from [E], [R], [C]; new): coverings whose small orders share a sub-polynomial period
For every A >= 1 there are K, eps' > 0, c > 0 such that: if every q in P satisfies either
  (i) d_q | Q for one integer Q with log Q <= (log H)^c, or
  (ii) d_q >= H^{1-eps'},
then for every n and all residues, at least H^K·(log 3Q)^{-C0}/2 tuples avoid every A_q.
In particular no CRT covering of this shape makes every n - (sum of K powers of 2) composite. Class (i) includes:
- every fixed classical covering;
- coverings with growing period Q <= exp((log log n)^c);
- the Fermat engine up to level log2 Q;
- arbitrarily large common-period cliques, which the earlier assembly could not handle.
Proof.
1. Head (i). Its events depend on t mod Q. By (5) [E], in the complete model the avoiding set G in (Z/Q)^K has
   |G| >= (log 3Q)^{-C0} Q^K, for every residue choice, at budget K >= K_univ. Box cells mod Q have equal mass up to
   O(KQ/H), so box survival >= (log 3Q)^{-C0} - O(KQ/H).
2. Tail primes q <= A'H in (ii): a relative union bound on each cell (progressions a_i = c_i mod Q). On a cell, 2^{a} runs
   over a coset of <2^Q>, of order >= d_q/Q >= H^{1-eps'-o(1)}.
   - Bourgain–Chang Cor 4.5 with one prime (Σν = 1 < C0 = 2; theta = 2^Q; length H/Q) [C] gives
     max|phi_cell| <= H^{-eps''}.
   - Parseval gives Pr(A_q | cell) <= 1/q + max|phi|^{K-2}(Q/H + Q/d_q).
   - Summed over <= A'H/log H primes, the error is o(1) once K is large. The 1/q part is
     <= log(log(2(A'+1)H)/((1-eps') log H)) + o(1) = log(1/(1-eps')) + o(1) <= 1/4 for eps' <= 0.2 (mass lemma, as in Theorem B [R]).
   - The structured excess for H^{1-eps'} <= d_q < H is the atom lemma [R] on the coset: C(d_q/Q)^{-A'}, total o(1).
3. Big primes q > A'H in (ii): absolute bounds.
   - A'H < q <= H^{2-2/K}: Korobov or B–C one prime, total <= A/(A' log2 H) + o(1/log H).
   - H^{2-2/K} < q <= H^{L}: B–C one prime with fixed eps = (1-eps')/L, total o(1/log H).
   - q > H^L, d_q >= H: N_q <= H^{K-1}, total <= A/(L log2 H).
   - q > H^L, H^{1-eps'} <= d_q < H: atom lemma, N_q <= 2^K H^K (1/q + C d_q^{-A'}), total o(1).
   - These must be << the head survival (log 3Q)^{-C0} >= (log H)^{-c·C0}. Fixed A', L suffice once c·C0 < 1, which is the
     choice of c.
4. Total: survival >= (log 3Q)^{-C0}(1 - 1/4 - o(1)) - O(1/log H) >= (log 3Q)^{-C0}/2.
The constant c = c(C0) < 1/C0 is forced only by step 3 (fixed L in the B–C saving). Q can be as large as H^{o(1)} along a
slowly growing L if Bourgain's short-orbit saving eps(1/L) decays at most polynomially in 1/L (HYPOTHESIS EB).

## Inputs used
- [E] (5), the complete-model entropy bound (earlier report; a paper proof, not separately refereed in this project);
- [R] atom lemma; the Theorem B mass lemma;
- [C] Bourgain–Chang GAFA 2006 Cor 4.5 (one prime);
- Korobov (G3 K1).
Not used: Q2 for pairs, [B3], PS. They are needed only for the middle range, which Theorem S excludes by hypothesis.

## What is left for full NC_K
Primes of P with Q-not-dividing orders below H^{1-eps'}: the middle. There the box cannot host a distortion, union bounds
fail (mass ~ log log H), and the sieve brings back HS and CL. The coordinator's idea removes cliques and head-smooth
structure only inside a head of period H^{o(1)}. It cannot reach the middle, because the obstruction is the box itself:
log2 H bits per exponent against the l-coordinates of an order-lcm that is exponentially larger.
