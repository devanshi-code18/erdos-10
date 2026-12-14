# Erdős #10, Lean phase: formalize every refereed result (private)

Devanshi's ask (12/14): "Get all refereed work to Lean to really know if it's right."

## Source of truth
- Paper v22: PDF an internal note; LaTeX source an internal note (download it, read the status line of each result).
- Referee reports and agent bundles: private repo erdos-10 (restart/referee/*.md, phase3/*, phase4/*, phase5/*). Ask the coordinator for any file by path; artifact ids are given below where known.

## Rules
1. Toolchain: Lean 4.36.0 + Mathlib fc4f59e5, the same pin as Math Magic #33. On FaaS nodes, elan can't reach release.lean-lang.org: curl the toolchain tarball from GitHub releases through the mTLS proxy (~/.curlrc) and run `elan toolchain link`, then `lake exe cache get`. If you need a newer pin, e.g. to import the Lean RH/GRH proof, document why.
2. No `sorry` and no new axioms. Literature inputs we cite but do not prove become explicit hypotheses: a `def BourgainChangCor45 : Prop := ...` stating the source theorem exactly (with its citation in a docstring), passed as an argument, as in `theorem thmSprime (h5 : Bound5) (hBC : BourgainChangCor45) ... : ...`. `#print axioms` must show only propext, Classical.choice and Quot.sound, plus native_decide where used, and the docs must say where it is used.
3. Faithfulness: each Lean statement must say what the paper says. Write lean/<cluster>/THEOREMS.md mapping each paper label to its Lean name and status:
   - kernel
   - native_decide
   - "modulo inputs: …", naming every hypothesis
   Every such statement will go through a separate faithfulness audit.
4. If formalization finds a paper proof WRONG, or a missing hypothesis, message the coordinator at once with the exact location. That is the point of this phase.
5. Structure: a standalone Lake project lean/<cluster>/ with reproduce.sh (build + axiom audit) and axioms.txt. Deliver a tarball or git bundle as a private artifact; the coordinator ingests it into erdos-10/lean/<cluster>.
6. No-settle rule: "infeasible" needs a cost estimate, a split plan and the first piece done. Split big results into lemmas and deliver them incrementally.
7. Compute: one FaaS meta-bare node per agent is fine (or a larger one if a build needs it). Run a model check at least every 20 min while anything runs, or the node gets reclaimed. Release it when done. Milestones every 1–2 h.
8. Private: no outreach, no posting.

## Clusters
- E0 (LB [agent]): inventory and architecture. List every Refereed/Proved/Checked statement in paper v22: label, page, status, internal dependencies, external inputs, proposed tier and owner cluster. Tiers:
  - T1: finite or elementary, fully provable now.
  - T2: deduction modulo named literature inputs.
  - T3: needs deep analytic machinery not in Mathlib.
  Deliver the inventory within ~1 h, then formalize the uniform-avoidance congruence theorem's survival bound (5) chain as far as it goes (BGK and the two-prime bound as named inputs).
- E1 (LE [agent]), OC-density:
  - Theorem 1, S(Y) ≪ (log Y)^7/Y (elementary: Erdős grouping, Rankin, divisor and Mertens-type bounds);
  - Lemma 2.1 (doubling orbits, a point at distance ≥ 1/4);
  - Theorem E (π_cov(k) ≤ Δ_k ≤ 57 log k/k);
  - Theorem 2 (P(D_∞ = 0) = π_cov(k));
  - Theorem 3 part 1.
  Sources: G2 bundles [internal] (OC_DENSITY.md) and 1715260296876995 (EFFECTIVITY.md); referee [internal].
- E2 (Q1 [agent]), finite and barrier results:
  - the Hankel bounded-order barrier with integer certificates k = 2, 4, 6, 8, and the real threshold for k ≤ 14 (G1 bundle [internal]);
  - the FKG counterexample q = 23, q′ = 89, n = 53;
  - the exact block-statistics inequality |S/T − Σν_m(u)e(0.u)| ≤ 2π·2^{−m};
  - Proposition O1;
  - finite items from phase 3 (G3) and F3's Λ = 72 / 96 computations if they are finite checks.
  Referee for the G1 items: [internal].
- E3 (P1 [agent]): Theorems S, S′ and S″ (no-covering theorems) as deductions from named inputs: bound (5), the atom lemma, Bourgain–Chang Cor 4.5, Bazzi–Razborov, Korobov. Sources:
  - F3 bundles [internal], [internal] (S′ write-up) and [internal] (S″);
  - referee [internal] (S) and [internal] (S′).
- E4 (LD [agent]): the RH bound c* = 1/2 − 1/(2 log2(2+√3)) (f(n) ≤ (c* + ε) log2 n under RH for ζ). Formalize the deduction from Selberg's mean value ∫(ψ(x+h) − ψ(x) − h)² ≪ hX log²X, as a named input. Then check whether Alpöge's Lean RH proof (released 20 Nov 2026) is public and importable; if so, try to derive Selberg's mean value from it or from Mathlib, or at least make the RH hypothesis literally Mathlib's `RiemannHypothesis`. Also the zero-invariance barrier (Prop N).
- E5 (P2 [agent]), Theorem A′:
  - the exact transfer-operator certificate (r* < 1/5 on [0.46677, 0.53323], LAM = 1.1486126, r* < 1/6 and r* < 1/4 windows) by exact rational arithmetic, kernel or native_decide;
  - the deduction of A′ and the LDP corollary from named inputs (Lemma G under GRH, Vaughan's minor arcs).
  Sources: F2 final [internal], bundle [internal] (with p4/exact_cert.py); referee [internal].
- E6 (LA [agent]), DENSITY and the GRH densities:
  - Theorem V (the variance identity E D² − 1 = Δ_K);
  - Corollaries 1 and 2;
  - F1 Theorem 4 (explicit GRH densities 0.2799 … 0.00222 at k = 10 … 30) and Cor 4a for M ≤ 480: numeric constants by certified computation, the deduction modulo GRH-Dirichlet inputs;
  - Theorem Q2 as a deduction from Bourgain–Chang Cor 4.5 (C0 = 3).
- E7 (Q3 [agent]), the rest of phase 3 and the remaining barriers:
  - F1 T1, T2 (large-sieve criterion) and T3(1);
  - F2 P3–P5;
  - the trapezoid case (the referee's proof);
  - G3 phase-3 items;
  - thin-sequence remark P4.1/P4.2 and the Kawada–Wooley bound |E_k| ≤ (1/L + η_k)|E_{k−1}|;
  - the masked-model proposition P4.3/P4.5 (likely T3: state the deduction modulo GRH inputs).
  E0's inventory will refine this list.

## Status words for the paper
Once a result is in Lean, the coordinator updates its status line:
- "Lean (kernel)"
- "Lean (native_decide)"
- "Lean, modulo <named inputs>"
