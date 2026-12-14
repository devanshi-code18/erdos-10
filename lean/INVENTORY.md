# Erdős #10 paper v22: inventory of results for the Lean phase (E0)

Source: paper v22 (14 Dec 2026), LaTeX an internal note, PDF [internal] (92 pp.). Every theorem/lemma/proposition/corollary environment with a status line was extracted from the source (126 numbered results + 2 hypotheses; the one definition is omitted); pages are PDF pages of the statement. Internal dependencies are the results the statement, status line or proof cites. External inputs are the cited literature (context-only citations dropped).

Tiers: **T1** finite/elementary, provable now; **T1\*** finite but infeasible in Lean at the stated size (cost note given); **T2** deduction modulo named literature inputs; **T3** deep machinery not in Mathlib (T2 only with many named inputs); **input** = Known result of other authors (becomes a named `Prop`); **hyp** = the paper's own stated hypothesis (a named `Prop`).

Owners follow the brief's E1–E7 split. Results the brief does not name are assigned by fit; sections 4, 6.1–6.4 and 7 (analytic lower bound, exponential decay, almost primes) are T2/T3-heavy and are proposed as a new cluster **E8** (or deferral).

## Summary

- By status: Refereed 84, Lean (4.10 core) 10, Checked 8, Known 7, Refereed+Checked 7, Conditional 3, Hypothesis 2, Refereed+Conditional 2, Lean (4.10 core)+Checked+Known 1, Lean (4.10 core)+Checked 1, Refereed+Known 1.
- By tier: T1 49, T1* 4, T2 53, T3 13, hyp 2, input 5.
- By owner: E0 6, E1 6, E2 35, E3 6, E4 8, E5 5, E6 7, E7 33, E8 20.
- The survival bound (5) (`eq:cong-survival`, p. 59, Step 1 of the proof of Thm 9.13) is not a numbered result but is cited as an input by 7.2, 7.8, 9.13, 10.19, 10.20, 10.21. Its proof reuses the distorted law of the proof of Thm 9.4, so (5) depends on 9.1, 9.2, 9.3, 9.4 (Steps 1–5) plus Brun–Titchmarsh (as in 4.4) and an entropy inequality. E0 formalizes this chain (BGK and the two-prime bound as named inputs).
- Cross-cluster dependencies on E0: Thm 9.4 is used by 8.9, 8.15, 8.17, 8.20, 9.5–9.7, 9.9–9.11, 9.13, 10.3, 10.19–10.21; (5) as above. E1/E3/E6 can state these as hypotheses until E0 delivers, then substitute.
- The 12 existing Lean results (Lean 4.10.0 core, no Mathlib) need a rebuild under the Lean 4.36 + Mathlib pin; Prop 3.6's Dirichlet premise is now a Mathlib theorem and can be discharged.
- Not feasible as stated (T1\*): 5.2, 5.3, 5.7 (exhaustive searches to 2^47–2^63) and 10.13 (irreducibility certificates); keep as Checked or certify sub-ranges.

## Table

| # | Statement | Label | p. | Status | Internal deps | External inputs | Tier | Owner | Notes |
|---|---|---|---|---|---|---|---|---|---|
| 1.1 | Lemma (budget equals binary weight) | `lem:weight` | 3 | Known | – | – | T1 | E2 | folklore; easy to prove outright |
| 3.1 | Lemma (subtraction) | `lem:equiv-sub` | 7 | Lean (4.10 core) | – | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.2 | Lemma (block amplification) | `lem:equiv-block` | 7 | Lean (4.10 core) | 3.1 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.3 | Theorem (fixed budget \Leftrightarrow polylogarithmic exceptional set) | `thm:equiv-polylog` | 7 | Lean (4.10 core) | 3.2 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.4 | Lemma (reduction to one period) | `lem:equiv-period` | 8 | Lean (4.10 core) | – | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.5 | Lemma (parity lift) | `lem:equiv-parity` | 8 | Lean (4.10 core) | 9.8, 9.4 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.6 | Proposition (progressions) | `prop:equiv-ap` | 9 | Lean (4.10 core) | – | – | T1 | E2 | already Lean 4.10 core with Dirichlet as premise; under the pin Dirichlet is a Mathlib theorem (Nat.forall_exists_prime_gt_and_eq_mod in Mathlib.NumberTheory.LSeries.PrimesInAP), so the premise can be discharged |
| 3.7 | Proposition (Mersenne cofactors) | `prop:equiv-mersenne` | 9 | Lean (4.10 core) | 3.4 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 3.8 | Theorem (comparable-prime criterion) | `thm:equiv-comparable` | 9 | Refereed | – | – | T1 | E2 | elementary digit lemma |
| 3.9 | Proposition (separated primes and local patterns) | `prop:equiv-local` | 10 | Refereed | 3.1, 3.8 | – | T1 | E2 | elementary counting |
| 4.1 | Theorem (Ding--Sun--Zhao) | `thm:lower-dsz` | 10 | Known | 4.7 | Crocker 1971; Ding-Sun-Zhao 2026; Pan 2011 | input | E8 | KNOWN: Ding-Sun-Zhao Thm 1.1; named input only |
| 4.2 | Lemma (Fermat numbers) | `lem:lower-fermat` | 10 | Known | – | Ding-Sun-Zhao 2026 | T1 | E8 | KNOWN but elementary: provable outright |
| 4.3 | Lemma (Stewart) | `lem:lower-stewart` | 11 | Known | – | Ding-Sun-Zhao 2026; Murty (exercise); Stewart 2013 | input | E8 | KNOWN: Stewart 2013 Thm 1 (named input) |
| 4.4 | Lemma (Brun--Titchmarsh) | `lem:lower-bt` | 11 | Known | – | Ding-Sun-Zhao 2026; Halberstam-Richert | input | E8 | KNOWN: Brun-Titchmarsh (named input; also used by E0 for (5)) |
| 4.5 | Lemma (Aurifeuillian halves as norms) | `lem:lower-aurif` | 11 | Refereed | 4.7 | – | T1 | E8 | algebra in Z[i]: halves identity, coprimality, primitive divisors |
| 4.6 | Lemma (second large prime) | `lem:lower-hong` | 11 | Refereed | 4.5, 4.7 | Hong 2022 | T2 | E8 | modulo Hong (3.1) + Schinzel lemma |
| 4.7 | Theorem (constant 32/9) | `thm:lower-main` | 11 | Refereed | 3.5, 4.4, 4.2, 4.6, 4.3, 4.1 | Ding-Sun-Zhao 2026 | T2 | E8 | modulo DSZ Section 3 machinery, Stewart, Brun-Titchmarsh, Hong; large |
| 4.8 | Proposition (Fermat factors and quadratic residues) | `prop:lower-elementary` | 14 | Refereed | 3.5, 4.1 | – | T1 | E8 | Crocker Fermat-factor device + quadratic residues; elementary counting |
| 5.1 | Lemma (the reduction used by the programs) | `lem:comp-reduction` | 15 | Refereed | – | – | T1 | E2 |  |
| 5.2 | Theorem (budgets up to 2^{47}) | `thm:comp-47` | 15 | Checked | 5.3 | – | T1* | E2 | *finite but ~2^47 primality tests: not feasible in Lean as stated; keep Checked, or certify sample blocks |
| 5.3 | Theorem (the range [2^{47},F), F\approx2^{50.41}) | `thm:comp-48` | 15 | Checked | 5.2 | – | T1* | E2 | *finite, ~2^50 range: not feasible in Lean as stated |
| 5.4 | Theorem (the first integer that needs four powers) | `thm:comp-first` | 17 | Lean (4.10 core)+Checked+Known | 3.5, 5.2 | – | T1 | E2 | values/representations already Lean 4.10 core; minimality rests on 5.2 (Checked) |
| 5.5 | Theorem (an explicit adjacent pair) | `thm:comp-pair` | 17 | Lean (4.10 core) | 3.5 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 5.6 | Theorem (eleven explicit exceptions above 2^{47}) | `thm:comp-first48` | 18 | Lean (4.10 core)+Checked | 5.3 | – | T1 | E2 | already Lean 4.10 core (chunked prime certificates); roles rest on 5.3 |
| 5.7 | Theorem (two Fermat classes) | `thm:comp-fermat` | 18 | Checked | 4.2 | – | T1* | E2 | *finite but huge (n < 2^63 classes): infeasible as stated |
| 5.8 | Theorem (sparse primes at every length) | `thm:comp-sparse` | 19 | Checked | 5.7 | – | T1 | E2 | BPSW probable-prime property of explicit numbers L <= 6000: native_decide feasible (12k BPSW runs on <= 6000-bit Nat) |
| 6.1 | Theorem (exponential decay) | `thm:growing-main` | 19 | Refereed | – | Halberstam-Richert; Kedlaya; Thorner-Zaman 2024; Vaughan 1997 | T3 | E8 | circle method + zero-density (Thorner-Zaman), Vaughan, Gallagher; T2 only with many named inputs |
| 6.2 | Lemma | `lem:growing-romanoff` | 21 | Refereed | 6.1 | – | T2 | E8 | Selberg-type mean value input |
| 6.3 | Lemma | `lem:growing-high` | 22 | Refereed | 6.1 | – | T2 | E8 | modulo explicit Jutila/Vaughan inputs; entropy bounds T1 |
| 6.4 | Lemma | `lem:growing-lowblock` | 23 | Refereed | 9.1, 6.3, 6.2, 10.28, 6.1 | Gallagher 1975 | T3 | E8 | zero-free region + Gallagher + atom lemma |
| 6.5 | Theorem (J\"arviniemi's interval theorem applied to n-p) | `thm:growing-every` | 25 | Known | – | Jarviniemi 2022 | input | E4 | KNOWN: Jarviniemi 2022 (named input) |
| 6.6 | Theorem (the best known budget for every n) | `thm:growing-rh` | 25 | Refereed | 6.5 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026); Jarviniemi 2022; Johnston-Trudgian 2026; RH Lean (FRO 2026); Saffari-Vaughan 1977; Selberg 1943 | T2 | E4 | modulo Selberg mean value under RH; c_RH optimization T1 |
| 6.7 | Corollary (many ones, and exceptional sets at budget cL) | `cor:growing-ones` | 26 | Refereed | 6.6 | GRH/RH (Alpoge 2026); RH Lean (FRO 2026) | T2 | E4 | from 6.6 + entropy step |
| 6.8 | Theorem (fixed budgets from prime gaps) | `thm:growing-gaps` | 27 | Refereed | 6.1 | GRH/RH (Alpoge 2026); RH Lean (FRO 2026); Selberg 1943 | T2 | E4 | modulo Selberg mean value under RH |
| 6.9 | Theorem (many primes with few ones) | `thm:growing-ldev` | 27 | Refereed | 6.6 | GRH/RH (Alpoge 2026); RH Lean (FRO 2026) | T2 | E4 | from 6.6; entropy optimization |
| 6.10 | Theorem (transfer of prescribed-digit theorems to n-p) | `thm:growing-transfer` | 28 | Refereed | 10.35 | Bourgain 2015; Swaenepoel 2020 | T2 | E7 | modulo Bourgain 2015 / Swaenepoel 2020 prescribed-digit theorems (F2 item) |
| 6.11 | Theorem (prescribed digits up to half the length, under GRH) | `thm:growing-cylinder` | 28 | Refereed | 6.10 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T2 | E7 | modulo GRH explicit-formula input (F2 item) |
| 6.12 | Proposition (forcing low bits by congruences is neutral) | `prop:growing-neutral` | 29 | Refereed | 6.6 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T2 | E7 | F2/G2 item; Cauchy-Schwarz over characters, GRH input |
| 6.13 | Lemma (GRH with an additive twist) | `lem:growing-G` | 29 | Refereed | – | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T2 | E5 | Lemma G: GRH with additive twist (named input or deduce from GRH explicit formula) |
| 6.14 | Theorem (a prime number theorem for tilted digits) | `thm:growing-tilt` | 30 | Refereed+Checked | 6.13 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T2 | E5 | Theorem A-prime: modulo Lemma G + Vaughan minor arcs; transfer-operator certificate T1 (exact rationals) |
| 6.15 | Corollary (large deviations of the digit sum of primes) | `cor:growing-tilt` | 31 | Refereed | 6.14 | Drmota-Mauduit-Rivat 2009 | T2 | E5 | LDP corollary: Chernoff + 6.14 |
| 6.16 | Corollary (a tilted central limit theorem) | `cor:growing-clt` | 31 | Refereed+Checked | 10.38, 6.6, 6.14 | – | T2 | E5 | complex-tilt version of 6.14 |
| 7.1 | Theorem (P_2 at a fixed budget) | `thm:almostprime-p2` | 32 | Refereed | 9.1 | BGK 2006; Bettin-Chandee 2018; Bourgain-Chang 2004; Ding-Li-Li 2026; Greaves 1986; Li-Pan 2008 | T3 | E8 | dispersion, Bettin-Chandee, Greaves, BGK, Bourgain-Chang; T2 only with many named inputs |
| 7.2 | Lemma (local lower tail) | `lem:almostprime-lowertail` | 33 | Refereed | (5), 9.1 | BGK 2006; Bourgain-Chang 2004 | T2 | E8 | uses (5) (E0) + atom lemma + BGK/BC |
| 7.3 | Lemma (below the square root) | `lem:almostprime-typeI` | 34 | Refereed | 7.1, 7.6 | – | T3 | E8 | Type I sums |
| 7.4 | Lemma (above the square root) | `lem:almostprime-dispersion` | 35 | Refereed | 7.3, 7.1 | Bettin-Chandee 2018 | T3 | E8 | dispersion + Bettin-Chandee |
| 7.5 | Lemma (Greaves) | `lem:almostprime-greaves` | 36 | Known | 7.4, 7.2, 7.1 | Greaves 1986 | input | E8 | KNOWN: Greaves 1986 Thm 1 (named input) |
| 7.6 | Theorem (P_3) | `thm:almostprime-p3` | 37 | Refereed | 7.2, 7.3, 7.1 | – | T3 | E8 | Richert weights on top of 7.1 lemmas |
| 7.7 | Hypothesis (one-sided pair correlation on Hamming shifts) | `hyp:almostprime-H` | 38 | Hypothesis | – | – | hyp | E8 | named hypothesis (state as a Prop) |
| 7.8 | Theorem (conditional saving) | `thm:almostprime-cond` | 38 | Conditional | (5), 7.7, 10.27 | Akbary-Hambrook 2015 | T3 | E8 | (ii) conditional on Hyp 7.7; uses (5) |
| 8.1 | Lemma (collisions) | `lem:fixed-collision` | 40 | Refereed | – | – | T1 | E7 | F1 item: exact Fourier counting |
| 8.2 | Hypothesis (one-sided uniform Hardy--Littlewood, averaged) | `hyp:fixed-uhl` | 40 | Hypothesis | – | – | hyp | E7 | named hypothesis (state as a Prop); used by 8.3, 8.12, 8.17, 10.21, 10.25, 10.41 |
| 8.3 | Theorem (the density is decided locally) | `thm:fixed-local` | 40 | Refereed+Conditional | 8.2, 8.1, 9.9, 9.7 | – | T2 | E7 | F1 T1: (a),(c) unconditional; (b),(d) modulo Hyp 8.2 |
| 8.4 | Lemma (level sets of U) | `lem:fixed-level` | 41 | Refereed | – | – | T2 | E7 | Hoeffding-type measure bound for a trigonometric sum |
| 8.5 | Lemma (large sieve for the models) | `lem:fixed-ls` | 42 | Refereed | 8.1 | – | T2 | E7 | F1 T2: modulo the large sieve inequality (not in Mathlib; named input) |
| 8.6 | Theorem (critical scale) | `thm:fixed-scale` | 42 | Refereed | 8.4, 8.5, 10.27, 8.3 | – | T2 | E7 | F1 T3(1) |
| 8.7 | Proposition (GRH falls short pointwise) | `prop:fixed-grh` | 43 | Refereed | 8.6 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T2 | E6 | modulo GRH explicit formula; feeds 8.8 |
| 8.8 | Theorem (explicit fixed-budget densities) | `thm:fixed-explicit` | 43 | Refereed | 8.7 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026); Halberstam-Richert | T2 | E6 | F1 Theorem 4: modulo GRH inputs; constants by certified numerics |
| 8.9 | Corollary (every residue class, explicitly) | `cor:fixed-classes` | 44 | Refereed | 9.4, 8.8 | – | T2 | E6 | F1 Cor 4a (M <= 480); uses 9.4 (E0) |
| 8.10 | Proposition (level-set rates) | `prop:fixed-rates` | 45 | Refereed | 10.33, 8.4, 8.7, 8.3 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T1 | E5 | numeric large-deviation rates (transfer operator): certified interval arithmetic |
| 8.11 | Theorem (exact variance identity) | `thm:fixed-variance` | 45 | Refereed | – | – | T1 | E6 | Theorem V: finite Fourier identity |
| 8.12 | Corollary (the covering measure tends to zero) | `cor:fixed-cantelli` | 46 | Refereed+Conditional | 8.2, 8.3, 8.11 | – | T1 | E6 | Corollary 1: Cantelli + monotone limit; last sentence modulo Hyp 8.2 |
| 8.13 | Corollary (actual integers, unconditionally) | `cor:fixed-actual` | 46 | Refereed | 9.1 | – | T2 | E6 | Corollary 2: modulo fundamental lemma of sieve theory; atom lemma for K >= K_4 |
| 8.14 | Theorem (the Romanoff sum with a head tends to zero) | `thm:fixed-SY` | 47 | Refereed+Checked | – | – | T1 | E1 | Theorem 1: Erdos grouping, Rankin, divisor and Mertens-type bounds (Mertens partly not in Mathlib) |
| 8.15 | Theorem (infinite local obstructions reduce to finite coverings) | `thm:fixed-romanoff` | 47 | Refereed | 9.4, 8.14, 8.3 | – | T2 | E1 | Theorem 2: uses 9.4 (E0) and 8.14 |
| 8.16 | Theorem (actual integers: local obstructions only on a set of density \pi_{\rm cov}) | `thm:fixed-actualcov` | 47 | Refereed | 8.13, 9.1, 8.14 | – | T2 | E1 | Theorem 3 part 1: modulo fundamental lemma of sieve theory |
| 8.17 | Theorem (the density at a fixed budget, conditionally) | `thm:fixed-density` | 48 | Conditional | 8.2, 9.4, 8.3, 8.15 | – | T2 | E1 | modulo Hyp 8.2 via 8.3(b); uses 9.4 |
| 8.18 | Lemma (doubling orbits) | `lem:fixed-orbit` | 48 | Refereed | – | – | T1 | E1 | Lemma 2.1 |
| 8.19 | Theorem (an explicit bound on the obstruction measure) | `thm:fixed-E` | 48 | Refereed | 8.12, 8.18, 8.14, 8.11 | – | T1 | E1 | Theorem E: explicit series bound |
| 8.20 | Proposition (numerical values) | `prop:fixed-delta` | 49 | Checked | 8.2, 9.4, 8.19, 8.14, 8.17 | – | T1 | E2 | numeric lower bounds on Delta_2, Delta_3: exact/interval arithmetic, native_decide |
| 9.1 | Lemma (subgroup atom lemma) | `lem:atom` | 49 | Refereed | – | BGK 2006; Petridis (Plunnecke); Tao-Vu (BSG, Ruzsa) | T2 | E0 | modulo BGK (dense case) + polynomial Balog-Szemeredi-Gowers (named input); Plunnecke-Ruzsa and Ruzsa covering are in Mathlib |
| 9.2 | Lemma (primes of one order) | `lem:cong-oneorder` | 51 | Refereed | – | – | T1 | E0 |  |
| 9.3 | Lemma (two primes) | `lem:cong-twoprime` | 51 | Refereed | – | BGK 2006; Bourgain-Chang 2004 | T2 | E0 | modulo Bourgain-Chang Thm 2.1 (balanced) + BGK (unbalanced) |
| 9.4 | Theorem (uniform congruence avoidance) | `thm:cong-uniform` | 52 | Refereed | 9.1, 9.2, 9.3 | BBMST 2022 (method) | T2 | E0 | modulo the inputs of 9.1, 9.3; Mertens lower bound, Rankin, finite-group mixing provable |
| 9.5 | Corollary (progressions) | `cor:cong-ap` | 54 | Refereed | 3.6, 9.4 | – | T2 | E0 | 9.4 + 3.6 (Lean) + Dirichlet (Mathlib) |
| 9.6 | Corollary (Mersenne cofactors) | `cor:cong-mersenne` | 54 | Refereed | 3.7, 9.4 | – | T2 | E0 | 9.4 + 3.7 (Lean) |
| 9.7 | Theorem (prime-power orders) | `thm:cong-ppower` | 54 | Refereed | 9.4 | – | T1 | E2 | explicit union bounds, K = 3 |
| 9.8 | Theorem (finite certificate) | `thm:cong-37` | 56 | Lean (4.10 core) | – | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 9.9 | Theorem (three powers through 10{,}000) | `thm:cong-10000` | 56 | Refereed+Checked | 9.4 | – | T1 | E2 | finite: argument + exact checker over primes <= 10000; native_decide |
| 9.10 | Theorem (bounded-exponent sieve) | `thm:cong-sieve` | 57 | Refereed | 3.4, 9.4 | Bourgain-Chang 2004 | T2 | E3 | modulo Bourgain-Chang Thm 2.1; uses 9.4 |
| 9.11 | Theorem (nearby primes) | `thm:cong-nearby` | 57 | Refereed | 9.4 | – | T2 | E7 | Selberg upper-bound sieve + PNT in progressions; uses 9.4 |
| 9.12 | Lemma (gcd identity) | `lem:cong-gcd` | 59 | Lean (4.10 core) | 9.13 | – | T1 | E2 | already Lean 4.10 core; rebuild under the pin |
| 9.13 | Theorem (pairwise coprime remainders) | `thm:cong-coprime` | 59 | Refereed | (5), 9.12, 9.4 | – | T2 | E3 | uses (5) (E0) + 9.14 + 9.12 |
| (5) | Survival bound U(G) ≥ (log 3Z)^(−C0) (Step 1 of 9.13's proof) | `eq:cong-survival` | 59 | Refereed (with 9.13) | 9.1, 9.2, 9.3, 9.4 (distorted law) | BGK; Bourgain–Chang Thm 2.1; Brun–Titchmarsh | T2 | E0 | the base of the no-covering line |
| 9.14 | Lemma | `lem:cong-lowerpoly` | 60 | Refereed | 9.12, 9.13, 9.4 | Bazzi 2009; Luby-Velickovic 1996; Razborov 2009 | T2 | E3 | Bazzi-Razborov (named input or prove via Linial-Nisan / Luby-Velickovic inputs) |
| 9.15 | Proposition (composite coprime blocks) | `prop:cong-crt` | 62 | Refereed | – | – | T1 | E2 | explicit CRT construction |
| 10.1 | Lemma (capacity of one prime) | `lem:barriers-capacity` | 63 | Refereed | – | Shkredov-Vyugin 2012; Shparlinski 2013 L3 | T2 | E7 | modulo Shparlinski 2013 Lemma 3 / Shkredov-Vyugin |
| 10.2 | Theorem (capacity criterion) | `thm:barriers-capacity` | 64 | Refereed | 10.1 | – | T2 | E7 | counting from 10.1 |
| 10.3 | Theorem (Fermat moduli cannot cover three powers) | `thm:barriers-fermat` | 64 | Refereed | 10.1, 10.2, 9.4 | – | T2 | E7 | 10.1 + numeric sum over Fermat-number primes |
| 10.4 | Theorem (algebraic coverage) | `thm:barriers-cyclo` | 65 | Refereed | 5.1, 5.2 | – | T1 | E7 | cyclotomic divisibility in Z[x] |
| 10.5 | Theorem (polynomial identities live in codimension one) | `thm:barriers-identity` | 65 | Refereed | – | – | T3 | E7 | irreducibility of Laurent polynomials over C (Newton polytopes): not in Mathlib |
| 10.6 | Theorem (large-order primes cannot finish a cover) | `thm:barriers-tail` | 66 | Refereed | 10.1 | – | T2 | E7 | modulo Shkredov-Vyugin (via 10.1(c)) |
| 10.7 | Corollary (classical heads plus any large-order tail) | `cor:barriers-heads` | 66 | Refereed+Checked | 10.6 | – | T1 | E2 | F3 Lambda in {16,...,96} exact minima: finite, native_decide (branch and bound certificate) |
| 10.8 | Lemma (capacity through R_2) | `lem:barriers-r2` | 67 | Refereed | – | Shparlinski 2013 L3 | T2 | E7 | G3 item; Shparlinski input |
| 10.9 | Proposition (the value of R_2 for primitive factors) | `prop:barriers-r2data` | 68 | Checked | – | – | T1 | E2 | finite over 1049 primitive factors of Phi_d(2), d <= 400; needs primality certificates for large q |
| 10.10 | Lemma (Korobov's bound for any modulus) | `lem:barriers-korobov` | 68 | Refereed | – | – | T1 | E7 | Korobov bound (Gauss-sum argument); also a named input of E3 |
| 10.11 | Proposition (conic families) | `prop:barriers-conic` | 68 | Refereed | – | – | T2 | E7 | explicit factorization (T1) + irreducibility direction (T3-ish) |
| 10.12 | Proposition (parallelogram families) | `prop:barriers-parallelogram` | 68 | Refereed | – | – | T3 | E7 | irreducibility over C |
| 10.13 | Proposition (rank-two identity families, computation) | `prop:barriers-rank2data` | 69 | Checked | – | – | T1* | E2 | *finite but needs irreducibility certificates for many polynomials over Q: costly |
| 10.14 | Proposition (trapezoid families) | `prop:barriers-trapezoid` | 69 | Refereed+Checked | 10.11, 10.12, 10.13 | – | T3 | E7 | trapezoid case (referee proof); irreducibility over C |
| 10.15 | Lemma (pairs of primes, one of small order) | `lem:barriers-pairs` | 70 | Refereed | 10.10, 10.16 | – | T1 | E7 | elementary geometric-sum bounds |
| 10.16 | Theorem (two-prime short geometric sums) | `thm:barriers-q2` | 70 | Refereed+Known | 10.15 | Bourgain-Chang 2004; Bourgain-Chang Cor 4.5 (2006) | T2 | E6 | Theorem Q2: deduction from Bourgain-Chang Cor 4.5 |
| 10.17 | Proposition (adversarial residues at three powers) | `prop:barriers-adversarial` | 71 | Checked | – | – | T1 | E2 | verify each reported residue assignment: finite |
| 10.18 | Proposition (the level a sieve refutation needs) | `prop:barriers-sqlevel` | 71 | Refereed | 10.10, 10.16 | – | T2 | E7 | from 10.10, 10.16 |
| 10.19 | Theorem (coverings whose small orders share a short period) | `thm:barriers-S` | 71 | Refereed | (5), 9.1, 10.10, 9.3, 10.16, 9.13, 9.4 | Bourgain-Chang Cor 4.5 (2006) | T2 | E3 | Theorem S: modulo (5) (E0), atom lemma, BC Cor 4.5, Korobov |
| 10.20 | Theorem (small-order heads and large-order tails) | `thm:barriers-Sprime` | 72 | Refereed | (5), 9.1, 10.19, 9.13 | Bourgain-Chang 2004; Bourgain-Chang Cor 4.5 (2006) | T2 | E3 | Theorem S': modulo (5), atom lemma, BC Cor 4.5 |
| 10.21 | Corollary (covering form) | `cor:barriers-Sprime` | 73 | Refereed | 10.7, (5), 8.2, 9.1, 10.10, 10.19, 10.20, 10.5, 10.16, 10.6, 9.13, 9.4, 8.17 | Friedlander 1989; Iwaniec-Kowalski | T2 | E3 | Theorem S''/covering form: adds Bazzi-Razborov, Friedlander/Iwaniec sieve inputs |
| 10.22 | Theorem (block statistics decide large geometric sums) | `thm:barriers-blocks` | 75 | Refereed | – | Bourgain-Chang Cor 4.5 (2006) | T1 | E2 | block-statistics inequality |
| 10.23 | Proposition (the absolute-value Fourier route fails for concentrated moduli) | `prop:barriers-O1` | 75 | Refereed | – | – | T1 | E2 | Proposition O1 |
| 10.24 | Proposition (no positive correlation, no bounded-order route) | `prop:barriers-correlation` | 76 | Refereed+Checked | 10.25, 8.8, 8.11, 6.1 | – | T1 | E2 | (i) FKG counterexample q=23, q'=89, n=53 by decide; (ii) Hankel certificates k=2,4,6,8 exact rationals; real threshold k <= 14 |
| 10.25 | Proposition (masked actual primes defeat the thin-sequence method) | `prop:barriers-maskedprimes` | 77 | Refereed | 8.2, 8.7, 10.27 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026) | T3 | E7 | thin-sequence remark P4.1/P4.2; GRH + masking model |
| 10.26 | Proposition (sparse deletion) | `prop:barriers-deletion` | 78 | Refereed | – | – | T1 | E7 | elementary counting |
| 10.27 | Theorem (weighted masking model) | `thm:barriers-mask` | 78 | Refereed | – | – | T3 | E7 | masked model P4.3/P4.5: state modulo GRH inputs |
| 10.28 | Theorem (exponential barrier) | `thm:barriers-exp` | 79 | Refereed | 10.27, 6.1 | – | T3 | E7 | Bombieri-Vinogradov-type estimate for the model |
| 10.29 | Proposition (\ell^1 level of a small set) | `prop:barriers-l1level` | 80 | Refereed | – | – | T1 | E2 | elementary harmonic-sum bound |
| 10.30 | Lemma (well-factorable remainders) | `lem:barriers-wf` | 81 | Refereed | – | Ford 2008 | T2 | E7 | Ford 2008 input |
| 10.31 | Lemma (no uniform bound for subgroups of logarithmic size) | `lem:barriers-mersenne` | 81 | Refereed | – | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026); RH Lean (FRO 2026) | T1 | E2 | elementary trigonometric estimate |
| 10.32 | Theorem (zero invariance) | `thm:barriers-zeros` | 82 | Refereed | – | GRH verification (Sutherland 2026); RH Lean (FRO 2026) | T2 | E4 | Prop N (zero invariance): Euler-product identity on Re s > 1 |
| 10.33 | Corollary (zero information cannot give a fixed budget) | `cor:barriers-zeros-yes` | 82 | Refereed | 10.26, 10.32 | – | T2 | E4 |  |
| 10.34 | Corollary (zero information and growing budgets) | `cor:barriers-zeros-c` | 83 | Refereed | 10.32, 6.6 | – | T2 | E4 |  |
| 10.35 | Lemma (borrows and cylinders) | `lem:barriers-borrow` | 83 | Refereed | – | – | T1 | E2 | binary borrows |
| 10.36 | Proposition (digit-count deletion) | `prop:barriers-digits` | 84 | Refereed | – | – | T1 | E7 | binomial counting |
| 10.37 | Proposition (an \ell^1 obstruction on low-weight sets) | `prop:barriers-l1` | 84 | Refereed | – | – | T2 | E7 | carry matrix + energy bound |
| 10.38 | Proposition (limits of digit-tilted counting) | `prop:barriers-tilt` | 85 | Refereed | 6.6 | – | T2 | E7 | F2 item; GRH input |
| 10.39 | Proposition (transference from one cylinder per length) | `prop:barriers-transfer` | 85 | Refereed | – | – | T1 | E2 | trivial |
| 10.40 | Proposition (short progressions) | `prop:barriers-ap` | 85 | Conditional | – | FGKMT 2018; Li-Pratt-Shakan 2017 | T1 | E7 | (ii) unconditional binary decomposition; (i) modulo a stated Chowla-type hypothesis |
| 10.41 | Proposition (deletion against any sublogarithmic budget) | `prop:barriers-sublog` | 86 | Refereed | 8.2, 10.26, 10.27 | GRH verification (Sutherland 2026); GRH/RH (Alpoge 2026); RH Lean (FRO 2026) | T1 | E7 | extension of 10.26 |
