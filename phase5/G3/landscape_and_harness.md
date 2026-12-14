# Erdős #10 — Phase 5, Task A: landscape, prior art, harness diagnosis (G3)

Date: 14 Dec 2026. Private. Read-only web research; nothing posted.

Labels:
- **[S]**: read in the source (link given).
- **[R]**: reported by a secondary source, not checked against the primary.
- **[J]**: my judgment.

Every external claim carries a link.

---

## 0. Headlines

1. **GRH for Dirichlet L-functions (and RH) is a Lean theorem.**
   - Alpöge with an internal Claude, released 20 Nov 2026 [S] ([Wikipedia](https://en.wikipedia.org/wiki/Alp%C3%B6ge%27s_proof_of_the_Riemann_hypothesis), [whataifound registry](https://whataifound.org/finding/2026-11-20-riemann-hypothesis-lean)).
   - Checks: Lean FRO / Mathlib statement of "full confidence" (21 Nov); two independent Comparator runs by A. Sutherland; independent kernel replays (nanoda, lean4lean, paranoid kernel) by M. Rubinstein; 76k-line and 300k-line rewrites accepted (25–26 Nov).
   - Scope: Dirichlet L-functions only. Dedekind, Hecke and Artin L-functions are not covered.
   - There is no human-readable paper yet.
   - **Consequences for us:**
     - Every result we proved "under GRH for Dirichlet L" becomes unconditional, modulo trusting a 76k–17M-line Lean development. Label it "PROVED (uses the Lean GRH-Dirichlet theorem)".
     - F2's Theorem A, A′ and the tilted CLT become unconditional. Lemma G uses GRH only for characters mod q ≤ x. F2's text already cites Alpöge.
     - The brief's "under RH, 0.2368·log₂ n powers suffice" becomes unconditional if its proof uses only RH/GRH-Dirichlet. That would beat Järviniemi's unconditional 0.258 (arXiv [2212.10965](https://arxiv.org/abs/2212.10965)). **Action:** the owner of that result must confirm which hypothesis it uses.
     - **Not upgraded:** A01's "96/31 under GRH for Kummer fields Q(ζ_k, 2^{1/k})" (Dedekind/Artin L-functions), and anything using Hooley-type Artin/GRH.
2. **Erdős #10 is still open.** Page last edited 11 Apr 2026 [S] ([history](https://www.erdosproblems.com/history/10)). There is no progress on the main question in 2025–26.
   - The only new formal result is the k ≤ 3 "Grechuk variant" (infinitely many even n need ≥ 4), Lean-verified via Crocker's construction. Conjectures.io certified it 6 Aug 2026 and withdrew it the same day as "not open" [S] ([erdosproblems.ai E0010](https://www.erdosproblems.ai/wiki/problems/additive_bases/E0010)).
   - The largest public computation is to 1.117·10⁹ ≈ 2^30 (first n needing 4 powers) [S] ([erdosproblemaday report 10](https://www.erdosproblemaday.com/report/10)). Ours goes to 2^50.41.
   - **No prior art found for Theorem S′, the OC-density theorems, Theorem E or Theorem A′, and nothing contradicts them** (§1).
3. **Most relevant external technique: OpenAI family 021, Jacobsthal h(k) ≪ k²/(log log k)²** [S] ([mission page](https://prove2.me/missions/A_quadratic_bound_for_Jacobsthal's_function), [paper](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf)).
   - It "shows that the linear sieve can be pushed to its limiting parameter s = 2 … by retaining a boundary contribution", with inverse estimates for a "decreasing-prime tree".
   - That is exactly our square-root wall SQ(i): zero slack at s = 2 for arbitrary residue classes.
   - It recovers log factors, not the power H^{2/K} that Korobov leaves [J]. It is the top reading item for G1 and F3 (middle range, HS + CL).
4. **Related problems:**
   - **#9:** open. Ding–Sun–Zhao arXiv [2607.05357](https://arxiv.org/abs/2607.05357); an AI-pipeline short-interval result (Zenodo [24739275](https://zenodo.org/records/24739275)).
   - **#11:** open.
   - **#16:** disproved by Y.-G. Chen, arXiv [2312.04120](https://arxiv.org/abs/2312.04120).
   - Our OC-density Theorem 4 at k = 2 turns #9 into an equivalence with Erdős's "trepidation" covering conjecture, under UHL⁺ (§1.3).
5. **Harness:** our stalls match the published counter-designs point for point. The ranked fixes (§3) are: persistent resumable jobs, a no-settling rule, Lean via certificates instead of `decide`, N diverse parallel attempts per gap, exact-evaluator evolutionary search, and a weekly literature sweep.

---

## 1. Erdős #10: status and prior art

### 1.1 Status (sources as of Dec 2026)

| Item | Status | Source |
|---|---|---|
| Main question | OPEN; formal-conjectures `erdos_10` research open, `answer(sorry)`; restated "eventually" form, PR #6446 (21 Sep 2026) | [S] [E0010](https://www.erdosproblems.ai/wiki/problems/additive_bases/E0010) |
| k ≤ 3 fails (Grechuk variant) | Lean (Conjectures.io record 244ff2d0, 6 Aug 2026; second proof by "Daryxx"); follows from Crocker 1971 plus parity | [S] same |
| First n needing 4 | 1,117,175,146, by complete sieve to that bound (two codes) | [S] [erdosproblemaday/10](https://www.erdosproblemaday.com/report/10) |
| Johnston–Trudgian | two primes + six powers of 2 under GRH (arXiv [2605.17825](https://arxiv.org/abs/2605.17825)). Not one prime. GRH is now a Lean theorem, so unconditional modulo Lean | [S] E0010 |
| erdosproblems forum | discuss thread: one typo comment; proof-claims: one partial (the Lean variant) | [S] E0010 |
| AI contributions to #9/#10/#11/#16 | none recorded in Tao's wiki (data to 30 Jun 2026) or its continuation (to 6 Dec 2026) | [S] [qed.bot continuation](https://qed.bot/erdos-since-the-wiki) (entries jump 3 → 20) |
| FrontierMath Erdős (68 hard problems) | #10 not among the solved 17; membership not checked | [S] [Epoch](https://epoch.ai/benchmarks/frontiermath-erdos) |

### 1.2 Our results against prior art

| Our result | Closest public prior art | Verdict [J] |
|---|---|---|
| Theorem S′ (no covering when every 2-order is ≤ exp((log log n)^c) or ≥ (log n)^η) | Erdős's 1980 "trepidation" conjecture (k = 2, any finite prime set; open). The #9 working report proves it for ≤ 4 primes ([report 9 §4](https://www.erdosproblemaday.com/report/9)). Our report's K_univ uniform avoidance is the fixed-K analogue | New. Nothing at growing moduli |
| OC-density: S(Y) → 0, P(D_∞=0) = π_cov(k), density-zero local statement | Romanoff/Erdős dyadic grouping (Lemma 1 is Erdős's argument, as G2 says). No result on infinite local obstructions for k-power families found | New |
| Theorem E: π_cov(k) ≤ 57 log k/k | none found | New |
| Theorem A′ (tilted PNT, q ∈ [0.46677, 0.53323]) | DMR 2009 local law for s(p) = k in the central range only ([Compositio](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/A8AC851200C18292E52B4DD11628DB49/S0010437X08003898a.pdf/primes-with-an-average-sum-of-digits.pdf); [Rivat survey slides](https://www.cirm-math.fr/RepOrga/2077/Slides/Rivat.pdf)); Mauduit–Rivat Gelfond; Martin–Mauduit–Rivat digital functions (unimodular). No linear-deviation tilted PNT found | New, and now unconditional (GRH-Dirichlet). **F2 should still check** Martin–Mauduit–Rivat, Acta Arith. 2014, and Drmota–Mauduit–Rivat large-deviation work by hand (my search did not reach them) |
| Computation to 2^50.41, none need 5 | public: 2^30 ([report 10](https://www.erdosproblemaday.com/report/10)); OEIS A387053 | ≈ 2^20× beyond public |
| Refereed: E_k ≪ X e^{−k/200}; almost all P₂; DSZ 4 → 32/9 | Ding–Verwee arXiv [2602.14368](https://arxiv.org/abs/2602.14368): short intervals for P + lacunary sums of powers of 2, exceptional set X exp(−c(log X)^{1/4}). DSZ (4+η) is the published constant | Not overlapping; cite both. DSZ is the comparison point for 32/9 |

### 1.3 The #9 connection (worth a paragraph in the paper) [J]

- G2's Theorem 4 (under UHL⁺, every k ≥ 2) says: density of odd n not p + (≤ k powers of 2) = π_cov(k). Unconditionally, lower density ≥ π_cov(k).
- At k = 2 this is Erdős #9's set, up to density-zero differences.
- So, under UHL⁺: **#9 (positive upper density) ⟺ π_cov(2) > 0 ⟺ some finite covering exists at k = 2 ⟺ Erdős's trepidation conjecture is false.**
- The #9 forum already notes that the trepidation conjecture is "a precise restatement" of "no covering-system proof" ([thread](https://www.erdosproblems.com/forum/thread/9?order=oldest)). Ours upgrades that heuristic to a theorem modulo UHL⁺.

### 1.4 Related problems

| # | Status | Recent items |
|---|---|---|
| 9 | open | DSZ 2607.05357 (6 Jul 2026), N(x) ≫ x·exp(−(4+η)(lll x/ll x) log x); Yi Yu (NYU), Zenodo 24739275 (2 Dec 2026): ≫ H/h exceptions in progressions with 2^L − 1 \| h, r, in short intervals (x, x+x^η]. Written by an AI pipeline (Claude Opus 5.5, gpt-6.2-sol/astra, cross-model review); not formalized, not peer reviewed [S]. Fermat-engine mechanism, consistent with our NO-side analysis; no bearing on k ≥ 3 |
| 11 | open | squarefree + power of 2: computations (Hercher, [JIS 28 (2025)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Hercher2/hercher24.html)); arXiv [2411.01964](https://arxiv.org/pdf/2411.01964) |
| 16 | **disproved** | Chen, arXiv 2312.04120: the odd non-(p + 2^k) are not one AP ∪ density-zero set; two disjoint covering APs mod 11184810. Chen–Ding Problem 3 (finitely many APs?) open |

---

## 2. AI-math results 2025–26 and what each means for us

Format per item: what it is; reference; bearing on our gaps [J].

### 2.1 Anthropic / Claude
- **RH + GRH-Dirichlet in Lean (Alpöge + Claude, 20 Nov 2026).** Stepanov-style multiplicity imitated by a chain of ~√X theta lifts; 17.4M lines, rewritten to 76k [S] (links §0).
  - Bearing: makes Theorem A/A′/CLT unconditional; Johnston–Trudgian unconditional; Li–Liu (below) square-root Goldbach exceptional set unconditional.
  - **Technique:** "a chain of m lifts wins multiplicity m". Nothing transferable to polylog prime detection that I can see.
- **Claude RH experiment (Aug 2026).** 60 agents, 650 failed ideas, ~31M tokens, human input "encouragement only". Result: ≥ 67.2% of zeros on the critical line (from 41.6%); Maynard: "a genuinely interesting contribution" [R] ([ThatFeed](https://thatfeed.com/2026/08/16/1534/claude-tried-to-prove-the-riemann-hypothesis-and-made-a-new-mathematical-discovery)).
  - Bearing: a harness datapoint. Breadth (650 ideas) plus persistence, not one attempt per gap.
- **Jacobian conjecture counterexample in dimension 3 (Alpöge/Claude, 19 Jul 2026)** [R] ([Wikipedia](https://en.wikipedia.org/wiki/Jacobian_conjecture)). No bearing.

### 2.2 OpenAI
- **Oct 6, 2026 release:** 722 → 748 manuscripts in 379 families, from ~4,000 problems posed at ~3 h ChatGPT-Pro compute each; ~42% of top-line results Lean-formalized [S] ([openai/math README](https://github.com/openai/math); [explorer](https://www.emergentmind.com/openai-math-explorer/results)). Bloom counts claims on 25 Erdős problems [R] ([vibemathlab](https://www.vibemathlab.com/news/erdos-problems-openai-2026-10)). None on #9/#10/#11/#16; no family on powers of 2, digits of primes or short GP sums (searched the full list) [S].
  - **021 Jacobsthal quadratic bound** (83 pp, Lean statement): **high relevance** for SQ(i) and the middle range (§0.3).
  - **011 Poisson–Dirichlet law for the prime factors of p − 1** (Ford–Konyagin–Luca): relevant to counting primes by the smooth structure of ord_q 2, i.e. Theorem E constants and clique counts in the middle range. Medium relevance.
  - **029 Artin infinitude:** ≥ c_a x/(log x)² primes in (x, 2x) with primitive root a. Supplies primes with ord_q 2 = q − 1 without GRH-Kummer. Low–medium relevance (F2/F3 order-distribution inputs).
  - **007 two-point Chowla/Elliott, O(X/(log X)^c):** only distantly relevant to UHL⁺. UHL⁺ needs Λ–Λ correlations over sparse shift sets.
  - **003 quasi-RH (Re s > 7/8 zero-free, Lean):** superseded by GRH-Dirichlet for our purposes.
  - **013 inverse Goldbach (#431), 026 positive proportion of large prime gaps:** no bearing.
- **GPT-5 "10 Erdős problems" (Oct 2025):** literature finds, not new proofs; the post was deleted [R] ([cairn-commons](https://cairn-commons.com/guides/erdos-problems-solved-by-ai)). Sawhney–Sellke et al. arXiv [2511.16072](https://arxiv.org/abs/2511.16072). Lesson: run a literature check before claiming novelty.
- **Erdős #728** (GPT-5.2 Pro + Harmonic Aristotle, Lean): arXiv [2601.07421](https://arxiv.org/abs/2601.07421) [S]. Carry-counting / Kummer technique; no bearing.
- **Unit-distance disproof (May 2026)** [R] (cairn-commons). No bearing.

### 2.3 Google DeepMind
- **AlphaEvolve** (Georgiev, Gómez-Serrano, Tao, Wagner): LLM-guided evolutionary code search with automated evaluators. 67 problems; matched most known results, improved several; combined with Deep Think and AlphaProof. arXiv [2511.02864](https://arxiv.org/abs/2511.02864) [S]; PNAS version [R].
  - Bearing: the right tool for **#33 constructions** (g(17) ≤ 47, g(18..22), R(9,22)/R(10,25) VB attainability, K = 4 optimum lower bounds).
  - For #10: our exact evaluators exist (covering uncovered fraction, the peeling checker check_cover.py, transfer-operator r*(q)).
  - Open-source analogue: OpenEvolve ([PyPI](https://pypi.org/project/openevolve/)) [S].
- **AlphaProof** (Nature 2025/26, [s41586-025-09833-y](https://www.nature.com/articles/s41586-025-09833-y)) [S]: RL for Lean. Not available to us.
- **Aletheia (Gemini):** 700 open Erdős problems; of 200 graded candidate answers, 63 technically correct, 13 meaningfully so. arXiv [2601.22401](https://arxiv.org/abs/2601.22401) [S], and [2602.10177](https://arxiv.org/abs/2602.10177). Lesson: pin the statement before trusting a "solution".
- **Formal Conjectures** (DeepMind Lean statements): `Erdos10.erdos_10` research open [S].

### 2.4 Formalization players
- **Harmonic Aristotle:** Lean-native prover; #728 ([2601.07421](https://arxiv.org/abs/2601.07421)) [S].
- **Math Inc. Gauss:** autoformalized the strong PNT (Tao–Kontorovich challenge) in 3 weeks, ~25k lines; "thousands of concurrent agents, each with its own Lean runtime, multiple TB of RAM" [S] ([math.inc/gauss](https://www.math.inc/gauss)).
  - Bearing: shows prime-number-theory formalization at scale is feasible. Sending our private proofs to an external service needs the owner's approval [J].
- **Lean FRO Comparator** ([README](https://raw.githubusercontent.com/leanprover/comparator/master/README.md)) [S]: checks an untrusted proof against a pinned challenge statement, with axiom whitelist and multiple kernels (nanoda, lean4lean, con-leche). This is now the community standard. **Adopt it for our LEAN label.**
- **Certificate import:** lrat-catcher (streaming LRAT into Lean theorems, arXiv [2607.00815](https://arxiv.org/abs/2607.00815)); PBLean (VeriPB certificates by reflection, scales to tens of thousands of steps, arXiv [2602.08692](https://arxiv.org/abs/2602.08692)) [S]. **Directly addresses our slow-checker problem** (§3).
- **Alexeev–Mixon,** "Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof" (PNAS 2026; arXiv [2510.19804](https://arxiv.org/abs/2510.19804)) [S]: model for writing up human+AI Lean results. No mathematical bearing.

### 2.5 Registries and trackers
- Tao's wiki on AI contributions to Erdős problems (to 30 Jun 2026) [R].
- Continuation: [qed.bot](https://qed.bot/erdos-since-the-wiki) [S]; [Palomar registry](https://palomar-registry.org/subject?kind=msc&code=11N36); [whataifound](https://whataifound.org/finding/2026-11-20-riemann-hypothesis-lean).
- [Epoch FrontierMath Erdős](https://epoch.ai/benchmarks/frontiermath-erdos) [S]: 68 problems, one attempt each, $300 / 72 h, Comparator-checked; best model 2 at launch; 17/68 solved by anyone as of 29 Oct.
- [itsdavis.com/solved-conjectures](https://itsdavis.com/solved-conjectures/): read in phase 3 (Erdős–Ruzsa missing primes, #467).

### 2.6 Other 2026 papers that touch our gaps
- **Li–Liu, arXiv [2610.26756](https://arxiv.org/abs/2610.26756)** [S]: fourth-moment minor-arc bound giving E₊(N), E₋(N) ≪ N^{1/2}(log N)^{100} under quasi-RH. Unconditional now via GRH-Dirichlet or OpenAI 003.
  - Bearing on UHL⁺: the fourth-moment method is the natural averaged tool. UHL⁺ needs the shift set S_k − S_k of polylog size, where minor-arc moments over all h do not localize [J].
- **Ding–Verwee, arXiv [2602.14368](https://arxiv.org/abs/2602.14368)** [S]: P + lacunary sums of powers of 2 in short intervals. Comparison point for A02's exceptional-set bounds.
- **Meng Tong, "Local coverings for frangible prime gaps"** ([hexagonmath 2611.00981](https://hexagonmath.org/pdf/2611.00981v1)) [S]: covering an interval with one class per prime < h, endpoints protected, with polylog protected sets and prime cutoff o(h). Analogous to covering constructions with protected elements; possible NO-side tool, low prior [J].
- **"A tilted residue-class construction"** (GPT-5.6 Sol, Erdős #4, [PDF](https://raw.githubusercontent.com/DottedCalculator/ai-math/main/Erdos_4_GPT_5.6_Sol.pdf)) [S]: Rankin-tilted random sieve plus a hypergraph covering theorem. Same toolbox as DSZ-type constants (our 32/9); worth a look by A01's successor [J].

---

## 3. Harness diagnosis: what they do that we don't, ranked by expected value now

| Rank | Change | Counter-example from the landscape | Exact place it applies |
|---|---|---|---|
| 1 | **Persistent, resumable compute.** Every job longer than 20 min runs as a sharded job with a manifest and checkpoints to an artifact or GitHub every ≤ 15 min. Long jobs go on leased machines (OD devserver, 12 h lease), not FaaS containers. Any agent can resume a shard. | Epoch: 72 h isolated containers per attempt; Gauss: thousands of concurrent Lean runtimes; Alpöge build: 175k modules, 64–122 h verification runs | W(9,17) (lost); Q2 searches (lost); F4 second code (lost); g(17) Lean at ~3,000 CPU-h (shard by sub-case, ~100 shards × 30 CPU-h); F4 extension past 2^50.41 |
| 2 | **No-settle rule.** "Multi-day/infeasible" is not a terminal label. It must come with a cost estimate, a shard plan and shard 1 started, and the gap stays IN PROGRESS. A scheduled wake re-assigns stalled gaps. | Claude RH run: 650 ideas, 60 agents, encouragement-only prompting; Alpöge: 6 weeks continuous; OpenAI: ~3 h per problem × 4,000 problems | explicit K_univ; g(17) Lean; K = 4 Lyapunov / LE upper bound C·N·F^N; Maynard transfer for tilted digits ("a full paper": OpenAI's harness produces 80-page manuscripts at ~3 h each, so attempt it) |
| 3 | **Lean through certificates, not `decide`.** Emit compact certificates (LRAT/VeriPB/explicit witnesses), check them by a verified checker in Lean (Lean core LRAT; PBLean-style reflection), split into many small modules built in parallel by lake, and run Comparator with ≥ 2 kernels. Add a label "LEAN+native" when `ofReduceBool` is trusted, distinct from kernel-only LEAN. | lrat-catcher ([2607.00815](https://arxiv.org/abs/2607.00815)); PBLean ([2602.08692](https://arxiv.org/abs/2602.08692)); Comparator; Sernau's rewrite cut 17M → 76k lines | VB at K = 10 (2-state certificate > 16 min); R(10,26) Lean proof (a SAT/LRAT pipeline is the natural fit); g(17); the report's 10⁴ three-power certificate (check_cover.py) |
| 4 | **N diverse parallel attempts per gap with cross-model referee.** ≥ 5 attempts per open gap: different models (claude-opus-5-5, gpt-6.2-sol, gemini-4, muse-next) × different method prompts (sieve-at-s=2, sum-product, Fourier/large sieve, combinatorial, construction). Then a tournament and an independent referee from a different model family. | Yi Yu's #9 pipeline (3 generators + 3 reviewers + literature search); Aletheia's grading (13 meaningful of 63 "correct"); OpenAI breadth | middle range exp((log H)^{c′})..H^{o(1)} (HS + CL); class-B primes in CL; UHL⁺; Q2-core (short-orbit sum-product mod qq′); Type II for tilts beyond ℓ¹ (the r* < 1/2 wall) |
| 5 | **Exact-evaluator evolutionary search (AlphaEvolve-style).** Programs that generate constructions or certificates, scored by our exact checkers. | AlphaEvolve [2511.02864](https://arxiv.org/abs/2511.02864); OpenEvolve | **#33:** g(17) ≤ 47, g(18..22), R(9,22)/R(10,25) VB attainability, K = 4 optimum lower bound, K = 4 p-dependence witnesses. **#10:** peeling orders/thresholds in check_cover.py to push "3 powers for all primes ≤ 10⁴" further (toward explicit K = 3 avoidance); r*(q) test vectors (widen F2 windows); adversarial coverings (low prior; phase 4 showed none) |
| 6 | **Weekly literature sweep.** A scheduled agent over arXiv math.NT/CO, openai/math history, erdosproblems (pages, forum, history), qed.bot, Palomar and Formal Conjectures commits, keyed to our gap list. It outputs a diff. | This sweep found GRH-Dirichlet (makes four of our results unconditional), OpenAI 021 (s = 2 sieve), Li–Liu, Ding–Verwee, Chen #16 | all gaps; paper F5 (citations, unconditional upgrades) |
| 7 | **Paywalled sources.** Use arXiv/author versions and Meta library access if available; otherwise re-derive the cited lemma and send it to the referee instead of leaving it HYPOTHESIS. | Gauss and Alpöge included 177k lines of "known results" re-proved in Lean | Shkredov–Vyugin bound (C1/F1), Hong (3.1) (A01 Thm 4), Garcia–Voloch (A12 R6) |
| 8 | **Formalize the refereed hand proofs**, short ones first, with Comparator-pinned statements. | Formal Conjectures + Comparator pipeline; #728 | S1/S3 (Kummer irreducibility), C1 (M₃ ≤ (1+R₂)/d²), C2, K1 (Korobov, any modulus), the atom lemma, Lemma P (a)/(b), G2 Lemma 1–2, F2 certificate inequality |

**Do first** (cheap, high yield):
- (a) Upgrade every GRH-Dirichlet-conditional statement to unconditional, labelled with the Lean dependency, and check the 0.2368 claim's hypothesis.
- (b) G1 and F3 read OpenAI 021 against SQ(i) and HS + CL.
- (c) Move every job longer than 20 min to sharded, checkpointed runs on leased machines.
- (d) Swap `decide` for certificate checking in the VB/R(10,26) Lean work.

## 4. Open gaps: what the landscape changes [J]

| Gap | Change from the landscape |
|---|---|
| Middle range of 2-orders (HS + CL) | OpenAI 021's s = 2 sieve (boundary term + inverse estimates) is the closest technique. It removes log losses at the square root, not the H^{2/K} Korobov gap. Pair it with Q2-core progress |
| Class-B primes in CL | none found |
| UHL⁺ | Li–Liu fourth moments, OpenAI 007 (binary Elliott); neither handles polylog shift sets |
| Explicit K_univ | none found; evolutionary search over peeling certificates (rank 5) is the practical route to explicit small K |
| Type II for tilted digits beyond ℓ¹ | none found; A′ is now unconditional, and the wall r* < 1/2 stands |
| Pointwise prime detection in polylog sets | none found; nothing in 2025–26 moves this |
| #33 constructions and Lean (R(9,22), R(10,25), R(10,26), g(17..22), K = 4) | AlphaEvolve-style search plus LRAT/VeriPB-to-Lean pipelines are the direct fits |

Caveats:
- All web content was treated as untrusted. Statements marked [S] were read on the cited page; [R] are secondary.
- I did not read the OpenAI 021 paper in full. Its summary is from the mission page.
- The Alpöge proof has no human paper; its correctness rests on the Lean kernels and the Comparator runs listed.
