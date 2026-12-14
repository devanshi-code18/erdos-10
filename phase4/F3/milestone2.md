# F3 phase 4, milestone 2: the middle range (coordinator ideas 1 and 2)

Labels: PROVED / HYPOTHESIS. [E] = paper proof in the earlier report (not separately refereed), [R] = refereed here,
[C] = cited. H = log2 n, t uniform in [0,H)^K, d_q = ord_q 2, A_T = intersection of A_q over q in T, prod P <= 2^{AH}.

## Verdict
- Idea (1), dyadic layering: does NOT close the middle. For each FIXED eta > 0 it yields Theorem S' below, at budget K = K(eta).
  But K(eta) -> infinity as eta -> 0, and orders H^{o(1)} remain uncovered.
- Idea (2), EB: does NOT close it either. The middle is not limited by the single-prime saving.
- Gain: Theorem S' strictly contains Theorem S. Its head is ALL primes with order <= exp((log H)^{c'}), whatever their
  periods, cliques and head-smooth primes included. Its tail is ALL primes with order >= H^{eta}, for every fixed eta.

## Theorem S' (PROVED from [E], [R], [C])
For every A >= 1 and eta in (0,1) there are K, c' > 0 such that the following holds. Let every q in P satisfy
d_q <= Z1 := exp((log H)^{c'}) or d_q >= H^{eta}. Then for every n and all residues,
#{t : no A_q} >= (eta/16)·(log 3 Z1)^{-C0}·H^K.

Proof.
1. Head, two-sided sandwich [E][P].
   - Let G = avoidance of the head primes, F its Boolean indicator in the report's block coding.
   - The report builds J with E(J - B)^2 <= eps/m for the OR B = 1 - F. Then P_- = 1 - (2J - J^2 + (1-J)^2·sum A_i) <= F
     (the report's lower polynomial) and P_+ = (1-J)^2 >= F, with E_V(P_+ - F) = E[B(1-J)^2] <= eps/m.
     (Where B = 0 we have J = 0; where B = 1, 2J - J^2 <= 1.)
   - Kernel averaging preserves both inequalities, and the coefficients are bounded by E_V|P_±| <= 1 + eps.
   - Monomials depend on t only through a_i mod M_i, with sum_i log2 M_i <= k = O_K((log Z1)^2), and there are 2^{O(k)} of them.
   - Transfer to the box ([E], valid when log H >= C1 (log 3Z1)^2, i.e. c' < 1/2): E_box P_± = E_R P_± + O(2^{O(k)}/H).
   - Hence rho := Pr_box(G) >= delta0 - 3eps, with delta0 = (log 3Z1)^{-C0} from (5) [E], and E_box(P_+ - P_-) <= 5eps.
   - Choose eps = delta0·eta^2/200. This only changes k by O(log(1/eta)).
2. Tail T1 = {q <= A'H, d_q >= H^eta}, by Bonferroni of fixed odd depth r [C][P].
   - For |T| <= r, E[P_- 1_{A_T}] <= Pr(G and A_T) <= E[P_+ 1_{A_T}] pointwise-sandwiched. Expand by monomials: conditional on
     a_i = b_i mod M_i, each phi_i is a progression sum with theta = 2^{M_i}.
   - ord_q theta >= d_q/M_i >= H^{eta - o(1)} > N^{delta}, with N = prod_T q <= (A'H)^r and delta = eta/(3r). The length H/M_i > N^delta.
   - Bourgain–Chang Cor 4.5 (C0 = r+1, CRAS 339 Thm 2.5) gives max|phi| <= H^{-eps''}, eps'' = eps(eta/(3r), r+1). By Parseval,
     Pr(G and A_T) = rho·prod_T 1/q + O(5 eps prod 1/q) + O(2^{O(k)} H^{-eps''(K-2)}).
   - Bonferroni (1_G times the alternating sum): survival over T1 >= rho(prod(1-1/q) - M^{r+1}/(r+1)!) - 5eps·e^M - o(1),
     where M = sum_{T1} 1/q <= log(1/eta) + o(1) and prod(1-1/q) >= eta(1 - o(1)).
   - Pick r odd with (log(1/eta)+1)^{r+1}/(r+1)! < eta/8, then K - 2 > (r+1)/eps'' + O(k/log H). The result is >= rho·eta/4.
3. A'H < q <= H^L: relative union bound with P_+ and Bourgain–Chang for one prime (delta = eta/(2L)). The mass
   sum 1/q <= A/(A' log2(A'H)) is o(1), so the loss is o(rho).
4. q > H^L.
   - If d_q >= H: Pr(A_q) <= 2/H, and there are <= AH/(L log2 H) such primes, total <= 2A/(L log2 H).
   - If H^eta <= d_q < H: by the atom lemma [R] with A_atom > 1/eta, total 2^K AH (H^{-L} + C H^{-eta A_atom}) = H^{-Omega(1)}.
   - Both are << rho·eta once c'·C0 < 1, with L = 10 fixed.
5. Total >= rho·eta/8 >= (eta/16)(log 3Z1)^{-C0}. Constraints: c' < min(1/2, 1/C0); K >= max(K_univ, K_{A_atom}, step 2).

Compared with Theorem S (milestone 1): Theorem S needed one common period Q for all small orders, and its tail started at
H^{1-eps'}. Theorem S' needs neither, because the BR polynomial replaces cells mod Q. The referee's cell-subgroup issue
(t_q = d_q/gcd(d_q,Q)) only touches tail primes, where t_q >= H^{eta - o(1)}.

## Why idea (1) stops at fixed eta (exact)
- The middle M = {Z1 < d_q < H^{eta} for every fixed eta} has reciprocal mass up to (1 - c') log log H - O(1). Every q in
  ((log H)^{2}, H^{o(1)}) may be in P, and almost all such q have d_q >= q^{1/2} (Erdős–Murty).
- A fixed-depth Bonferroni needs bounded mass. Mass m needs depth r ~ e·m, hence C0 = r + 1 ~ e(1-c') log log H in
  Bourgain–Chang, whose eps(delta, C0) has no lower bound uniform in C0.
- Layering does not make the losses summable: layer j (orders ~ H^{2^{-j}}) costs Bonferroni slack e^{-M_j}-type terms with
  M_j ~ j log 2, and each layer needs its own K_j -> infinity.
- For dense middle primes the sieve moduli are periodic (period <= H^{gamma}). So the box law is the complete law, and what is
  needed is complete-subgroup Fourier decay mod d' for <2^{M}>. [B3] gives it iff |<2^M> mod d'| >= d'^{delta}. That fails for:
  (a) common-period cliques (CL, G1/G2: unavoidable by Baker–Harman); and
  (b) gcd(d_q, M) large, where M ranges over the head-monomial moduli (HS, now inside the BR polynomial instead of on cells).
- For sparse middle primes, the atom excess C·t_q^{-A} with t_q = d_q/gcd(d_q,M) is again HS.

## Why idea (2) does not help (exact)
- EB, stated precisely: there are B, c_B > 0 with eps(delta, C0) >= c_B (delta/C0)^B in Bourgain–Chang Cor 4.5.
- Under EB, Theorem S' holds with eta = eta(H) -> 0 as long as K >= (log(1/eta))^{O(B)}, so K still grows. A fixed K
  cannot reach orders H^{o(1)}, because the Bonferroni depth grows with the middle mass. EB also does nothing for CL or HS,
  which are complete-sum (period) problems, not short-orbit savings.
- Literature status: explicit delta -> eps relations exist only for ONE prime and complete subgroup sums
  (Bourgain–Glibichuk–Konyagin; Shkredov, Shparlinski, Kerr; Murphy–Rudnev–Shkredov–Shteinikov), and they are effective
  for |H| >= p^{c} with specific c. I found no explicit polynomial-in-delta saving for short orbits or for C0 >= 3. Not
  verified against the sources in this round: I have no node, and the claim is only that it is not needed.

## Remaining gap for NC_K (exact)
Orders in (exp((log H)^{c'}), H^{o(1)}). What closes it is one statement: complete-model Fourier decay, or a multi-prime
upper bound nu(d) <= C^{omega(d)} prod nu(q), for moduli d made of these primes, relative to the subgroups <2^M>
(M a head-monomial modulus <= H^{o(1)}), including cliques. That is CL + HS. Neither layering nor EB touches it.
