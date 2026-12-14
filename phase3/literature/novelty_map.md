# Erdős #10: literature and novelty map

Private. Compiled 2026-12-13 by agent A11 for the phase-3 paper.
Sources were read at four levels, marked on every entry:
- **[P]**: primary text read. For Gallagher 1975 this was the first two pages only (Springer preview).
- **[A]**: arXiv abstract or introduction read.
- **[S]**: secondary source only (OEIS, erdosproblems.com, Wikipedia, a survey's statement).
- **[R]**: the restart's own referee file.

Search used: the arXiv API (math.NT, keywords "powers of 2/two", Romanov/Romanoff, Crocker, de Polignac, p+2^a+2^b; listings sorted by date through 2026-12-13); OEIS; erdosproblems.com #9, #10 and #11 (pages, LaTeX, forum, history); the Erdős Problem a Day report #10; Wikipedia; itsdavis.com/solved-conjectures (nothing on #9, #10 or #11 there).
Not read: Greaves 1986, Pintz 2006, Elsholtz–Schlage-Puchta 2018, Heath-Brown–Puchta 2002, Pintz–Ruzsa (all paywalled). Their results are quoted from Johnston–Trudgian 2026 [A] and Wikipedia [S].

## 0. Corrections the paper must absorb (read first)

1. **Gallagher 1975 is already quantitative.** His Theorem 1 [P] states: for k ≥ 1, N ≥ N_k, L = [log₂ N],
   Σ_{n≤N, n odd} (r_k(n) − 2L^k/log N)² ≪ (log² 2k / k) · N L^{2k−2}.
   Chebyshev's inequality gives E_k(N) ≪ N (log 2k)²/k for N ≥ N_k.
   - So "the first quantitative Gallagher bound" (brief) and "Gallagher states only existence of k(eps)" (A02 referee, A02-m1-m3.md) are wrong.
   - The correct novelty is narrower: exponential decay in k, effective constants, and uniformity over 3 ≤ k ≤ log X. Gallagher has polynomial decay ~ (log k)²/k, with N_k depending on k.
   - Gallagher also treats every base g ≥ 2: density → 1 inside the classes (n,g) = 1, (n − k, g − 1) = 1.
2. **RH, and GRH for Dirichlet L-functions, now have a Lean-verified formal proof.**
   - Alpöge with Claude released it on 20 Nov 2026 (about 17M lines).
   - Sernau et al. released a shortened version on 25 Nov 2026 (lsernau/grh-lean, 76k lines).
   - Independent kernel checks: Rubinstein (Waterloo), Sutherland (MIT), Arledge, and a dashboard by Naskręcki. All passed: 3 standard axioms only, plus nanoda and the `lake comparator --paranoid` checks. [S: math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/, Wikipedia]
   - No natural-language proof is published; Rubinstein's guides are explicitly unfinished.
   - Consequences:
     - (a) A04's R2, f(n) ≤ (0.236841 + o(1)) log₂ n "under RH", is now a theorem modulo that formal proof. The paper should say "unconditional, using the Lean proof of RH [AC26]" and keep the RH-free 0.2579761 (Järviniemi) as the classical bound.
     - (b) In the Linnik–Goldbach problem (two primes), the GRH results become unconditional: Li–Liu K = 5, Johnston–Trudgian K = 6.
     - (c) Erdős #10 stays open: no fixed-k one-prime result follows from GRH.
   - Also: OpenAI's quasi-RH (zero-free half-plane Re s > 7/8, Sept 2026) is superseded [S].
3. **The finite congruence question is Erdős's own (two powers).** Erdős [Er80] conjectured "with some trepidation" that for every finite set P of primes, every large n is m + 2^k + 2^l with m coprime to every p ∈ P. [S: erdosproblems #9 and its LaTeX source; W. Sawin's forum comment of 15 Jul 2026 corrects the page's wording to "not a multiple"]
   - This is exactly "no covering-congruence proof of Erdős #9". It is open.
   - The prior report's theorem is its K-power analogue with one absolute K, and it should be cited as such.
4. **The first n needing 4 powers is public.**
   - Bogdan Grechuk's example on erdosproblems #10 [S].
   - Its minimality was verified exhaustively in the Erdős Problem a Day report #10 (accessed 26 Jul 2026; two codes, range ≤ 1,117,175,146) [S].
   - Its odd predecessor 1,117,175,145 is in OEIS A156695 [S].
5. **The OEIS A387053 comment "a(2n) ≤ 6 on GRH (Johnston–Trudgian)" misreads that paper.** The paper's Theorem 1 uses two primes [A]. Do not cite it as a conditional Erdős #10 result. The Erdős Problem a Day report flags the same misreading.
6. **Status of #10.** I found no published fixed-k one-prime result, conditional or unconditional. No source claims a disproof.

## 1. Verdicts on the established results

| # | Result | Verdict | Closest prior work | What is new |
|---|---|---|---|---|
| 1 | E_k(X) ≪ X·e^{−k/200}, effective, 3 ≤ k ≤ log X | **PARTLY KNOWN** | Gallagher 1975 Thm 1: E_k(N) ≪ N(log 2k)²/k for N ≥ N_k [P] | Exponential rate in k; effective; uniform in k ≤ log X; matching weighted-prime barrier (A02 claim 8). No later quantitative one-prime bound found (A02 referee scan of about 90 citing papers [R]; my arXiv scan). |
| 2 | All but O_A(X/log^A X) n ≤ X are P₂ + at most k_A powers of 2 | **NEW** (no prior found) | Li–Pan 2008: 2^P + P₂ has positive lower density [A]. Ding–Li–Li 2026: P₂ + {a^a} has positive lower density [A]. Gallagher 1975 (primes, density → 1) | First density-one, let alone polylog-saving, statement for almost primes with a bounded number of powers of 2. Inputs: Greaves 1986, Bettin–Chandee (arXiv 1502.00769), Bourgain–Glibichuk–Konyagin, Bourgain–Chang [R]. |
| 3 | Ding–Sun–Zhao constant 4 → 32/9 | **NEW** (incremental) | Crocker 1971 (≫ log log x); Pan 2011 (≫ x·exp(−C₀ log x·log₄x/log₃x)); Ding–Sun–Zhao 2026 (4 + η) [A] | A second large primitive prime per order d ≡ 4 (mod 8), from the Aurifeuillian split of 2^{2m}+1, quantified by Hong 2022 [A]. No improvement on Ding–Sun–Zhao on arXiv through 2026-12-13. |
| 4 | Finite congruence avoidance (one absolute K beats any finite family of forbidden residues mod odd primes) | **PARTLY KNOWN** | Question: Erdős [Er80], for 2 powers (open). Per-prime tools: Bourgain–Glibichuk–Konyagin 2006, Bourgain 2009. Method: distortion for covering systems (Balister–Bollobás–Morris–Sahasrabudhe–Tiba, Invent. Math. 2022) | The uniform K-power theorem appears new. So does the 3-power version for all odd primes ≤ 10⁴ and for prime-power orders. Erdős's 2-power case stays open. |
| 5 | Equivalence: full problem ⇔ polylog exceptional set at a fixed budget ⇔ eventual bounded-budget coverage with p ≥ c·n | **NEW** (elementary) | Only the trivial "eventual ⇔ all n" reduction (Erdős Problem a Day report) [S] | Block amplification (an exception at budget h+d forces ≥ w^d exceptions at h); Lean-checked. No prior statement found. |
| 6 | Pointwise sieve with pairwise-coprime remainders (cutoff exp(c·√(log log n))) | **NEW** | Erdős's finite-P question [Er80] is its fixed-P limit. Nothing published with a growing cutoff | Growing cutoff, pointwise in n, pairwise coprime family. |
| 7a | First n needing 4 powers is 1,117,175,146 | **KNOWN** | Grechuk (erdosproblems #10); exhaustive minimality in Erdős Problem a Day #10 (2026); predecessor in OEIS A156695 | Only the Lean certificate of both exact budgets (FirstFour.lean) is new. |
| 7b | Exhaustive to 2^47: 8,898 n need 4, none needs 5 | **NEW** (range) | Largest public ranges: A156695 b-file, terms < 10¹² ≈ 2^39.9 (G. Resta); Greathouse's 255-divisibility observation to 2.5·10¹¹; Erdős Problem a Day to 1.1·10⁹ | New range 2^47; per-block counts; the Fermat class 2^32 − 1 clean to 2^63. **CHECKED here** (`crosscheck_A156695.py`): A07's E₂ list equals A156695 below 10¹² exactly, after removing terms t with t or t − 2 prime (204 = 204); every A156695 term > 5 is divisible by 255. |
| – | Subgroup atom lemma | **PARTLY KNOWN** | Bourgain–Glibichuk–Konyagin + Bourgain's flattening | A useful repackaging; referee: "not new in substance" [R]. |

### Suggested citation sentences (paper F5)

1. "Gallagher [Ga75, Theorem 1] proved a second-moment estimate for the number of representations which yields E_k(X) ≪ X(log 2k)²/k for X ≥ X_k. Theorem X improves the dependence on k to E_k(X) ≪ X e^{−k/200}, with effective constants, uniformly for 3 ≤ k ≤ log X. Theorem Y shows that inputs of this type cannot give more than exponential decay in k while k ≤ c log log X."
2. "Positive lower density for almost primes plus one power of 2 goes back to Li and Pan [LP08] (2^p + P₂) and was recently extended to P₂ + {a^a} [DLL26]. To our knowledge, Theorem Z is the first density-one statement for almost primes plus a bounded number of powers of 2."
3. "Crocker [Cr71] showed that ≫ log log x odd n ≤ x are not p + 2^a + 2^b. Pan [Pa11] raised this to ≫_ε x^{1−ε}, and Ding, Sun and Zhao [DSZ26] to x·exp(−(4+η) log x·log₃x/log₂x). We lower the constant 4 to 32/9 by using a second primitive prime divisor per order d ≡ 4 (mod 8), supplied by the Aurifeuillian factorization and Hong's bound [Ho22]."
4. "Erdős [Er80] conjectured, 'with some trepidation', that for each finite set P of primes every large n is m + 2^k + 2^l with m coprime to P. Equivalently, Problem #9 cannot be settled by covering congruences. This is open. Theorem W proves the analogue with an absolute number K of powers of 2, uniformly over all finite P and all forbidden residues."
5. "The integer 1,117,175,146 was observed by B. Grechuk to need four powers [erdosproblems #10]; its minimality was checked in [EPAD #10, 2026]. Our exhaustive search extends the range to 2^47 (8,898 integers need four powers, none five). It agrees exactly with the terms of OEIS A156695 below 10¹² computed by G. Resta."
6. "Under RH, f(n) ≤ (0.236841 + o(1)) log₂ n (Theorem V). Since RH now has a machine-checked proof [AC26], this bound is unconditional; we keep the classical unconditional bound (0.2579761 + o(1)) log₂ n, which follows from Järviniemi's estimate [Jä22, Thm 3.2]."

## 2. Map of the best known results

### One prime plus powers of 2

| Problem | Best known | Source |
|---|---|---|
| p + 2^k: positive lower density | Romanoff 1934 (Math. Ann. 109) | [S] |
| Romanoff constant (lower) | 0.107648 (Elsholtz–Schlage-Puchta, Math. Z. 288 (2018)); 0.10788 on recomputation by Johnston–Trudgian 2026; 0.10695 by Pintz's method (Johnston–Trudgian) | [A],[S] |
| Romanoff constant (upper / numerics) | upper density < 0.5 − 5.06·10⁻⁸⁰ (Erdős 1950); 0.49094 among odd n (Habsieger–Roblot 2006); numerical density ≈ 0.434 (Romani, Calcolo 20 (1983)) | [S] |
| Odd n not p + 2^k | positive density (van der Corput 1950); covering progression 7629217 mod 11184810 (Erdős 1950, Summa Brasil. Math. 2; OEIS A080340); the set is not a finite union of progressions plus a density-zero set (Y.-G. Chen, arXiv 2312.04120) | [S],[A] |
| Gaps without p + 2^n | ≫ log log X (Radomskii, arXiv 2609.38408, 2610.14127; earlier Kalmynin–Konyagin ≫ log log X/log log log X) | [A] |
| Additive complements of the primes | B(X) ≫ log X·log log X (Radomskii 2610.14127; Erdős #32, Ruzsa's Conjecture 2). No obstruction to #10: \|S_k(X)\| ≍ (log X)^k for k ≥ 2 | [A] |
| p + 2^a + 2^b | infinitely many odd failures (Crocker 1971, Pacific J. Math. 36); ≫ x^{1−ε} (Pan, Acta Arith. 2011; arXiv 0905.3809); x·exp(−(4+η)·log₃x/log₂x·log x) (Ding–Sun–Zhao, arXiv 2607.05357); positive upper density is Erdős #9, open | [A] |
| Bounded k, almost all n | density → 1 as k → ∞, with variance (log 2k)²/k (Gallagher, Invent. Math. 29 (1975), Thm 1; any base g) | [P] |
| Conjecture | 3 powers suffice for odd n, 4 for even (Granville–Soundararajan, Ramanujan J. 2 (1998)) | [S] |
| Every n, growing budget | (1/4 + 1/80 + ε) log₂ n from Baker–Harman–Pintz 2001; (0.2579761 + o(1)) log₂ n from Järviniemi (arXiv 2212.10965, Thm 3.2; cf. his Thm 1.4, primes with ≥ 74.2% equal digits) | [P],[R] |
| Kalmár/Erdős: p + ⌊a^k⌋ | positive lower density for almost every real a > 1; ≥ x^{1−η} exceptions for every a (Ding, arXiv 2503.22700) | [A] |
| Related Romanoff-type, 2024–26 | Ding–Zhai 2401.15892; Ding–Verwee 2602.14368 (almost all short intervals); Ding–Li 2606.06118 (moments); Han–Yu 2605.15758 (Sun's 2^k + m conjecture, density ≥ 0.0734); Chen–Ding 2201.10727 (Erdős 1950 representation-count conjecture, confirmed) | [A] |
| Formal / data | DeepMind Formal Conjectures #10; OEIS A387053 (least k; D. Corneth), A156695, A006285, A006286 | [S] |

### Two primes plus powers of 2 (Linnik–Goldbach)

| Result | Source | Level |
|---|---|---|
| K exists | Linnik 1951 (GRH), 1953 (unconditional); new proof by Gallagher 1975 (Thm 2) | [P] |
| Liu–Liu–Wang 1998 (large K); Heath-Brown–Puchta 2002 K = 13 (GRH: 7); Elsholtz (unpublished) K = 12; Pintz–Ruzsa 2003 K = 7 (GRH) and 2020 K = 8 | as quoted in Johnston–Trudgian 2026 | [A] |
| K = 6 under GRH; K = 4 under EH | Johnston–Trudgian, arXiv 2605.17825 (uses Lichtman's 6.7814 Goldbach upper bound) | [A] |
| K = 6 unconditional; K = 5 under GRH | Li–Liu, arXiv 2610.15784 (Oct 2026, preprint) | [A] |
| Other 2026 preprints | Luo–Song et al. 2611.38910 (all-range reduction with 18 powers; conditional on a stated second-moment bound); Hao Yu 2612.07562 (almost-equal primes; uses the Lean GRH); Hubbard, Lean proof of Linnik's theorem under GRH (Palomar registry, 23 Nov 2026) | [A],[S] |

With the Lean GRH proof, the unconditional state of the art is K = 5 (Li–Liu, unrefereed). All of these use two primes and say nothing about #10.

### Neighbouring problems
- **Erdős #11 (squarefree + 2^k):** Granville–Soundararajan 1998 tie it to Wieferich primes. Hercher (arXiv 2411.01964) verified it to 2^50 [A].
- **Erdős #9** (odd n not p + 2^k + 2^l: positive upper density?) is open. See the third row of the Crocker–Pan–DSZ chain above.
- **RH/GRH:** formal proof by Alpöge with Claude (2026) and the shortened proof by Sernau et al. (2026) [S]. Cite as: L. Alpöge (with Claude), Lean formal proof of RH and GRH for Dirichlet L-functions, 20 Nov 2026; checks archived at mrubinst.github.io/grh-lean-verification.

## 3. Bibliography keys used above (verify page numbers before submission)
- [Ga75] P. X. Gallagher, Primes and powers of 2, Invent. Math. 29 (1975) 125–142.
- [Cr71] R. Crocker, On the sum of a prime and of two powers of two, Pacific J. Math. 36 (1971) 103–107.
- [Pa11] H. Pan, On the integers not of the form p + 2^a + 2^b, Acta Arith. (2011) 55–61; arXiv 0905.3809.
- [DSZ26] Y. Ding, Y.-C. Sun, L. Zhao, arXiv 2607.05357.
- [Ho22] H. Hong, Stewart's theorem revisited, arXiv 2204.01858.
- [Er80] P. Erdős, A survey of problems in combinatorial number theory, Ann. Discrete Math. 6 (1980) 89–115.
- [GS98] A. Granville, K. Soundararajan, Ramanujan J. 2 (1998) 283–298.
- [LP08] H. Li, H. Pan, The Romanov theorem revised, arXiv 0708.2539.
- [DLL26] Y. Ding, H. Li, J. Li, arXiv 2607.03662 (Ramanujan J.).
- [Jä22] O. Järviniemi, On large differences between consecutive primes, arXiv 2212.10965.
- [JT26] D. R. Johnston, T. Trudgian, arXiv 2605.17825.
- [LL26] H. Li, Z. Liu, arXiv 2610.15784.
- [BGK06] J. Bourgain, A. Glibichuk, S. Konyagin, J. London Math. Soc. 73 (2006).
- [Bo09] J. Bourgain, Multilinear exponential sums in prime fields under optimal entropy condition on the sources, GAFA 18 (2009).
- [BBMST22] P. Balister, B. Bollobás, R. Morris, J. Sahasrabudhe, M. Tiba, On the Erdős covering problem: the density of the uncovered set, Invent. Math. (2022).
- [AC26] L. Alpöge with Claude, Lean proof of RH and GRH for Dirichlet L-functions (2026).

## 4. Reproduce the cross-check
```
curl -s https://oeis.org/A156695/b156695.txt > b156695.txt
python3 crosscheck_A156695.py b156695.txt restart/A07/results/need4_2p47.txt
# A156695 terms: 233 -> E_2 members: 204   A07 E_2 members <= last OEIS term: 204
# identical: True
# A156695 terms >5 not divisible by 255: []
```
