# F2 — referee index (PROVED items, with exact inputs)

Every item is a hand proof in REPORT.md; the section is given. "Given RH/GRH" means Alpöge's Lean-verified RH and GRH for Dirichlet L-functions (Lean FRO statement 2026-11-21; Sutherland's verification page). Labels follow the brief.

| # | statement | inputs | where | status |
|---|---|---|---|---|
| P1 | f(n) ≤ (0.23683776 + o(1))·log2 n for every n; L-bit primes with ≥ (0.763162 − ε)L ones and with ≤ (0.236838 + ε)L ones at every large L | RH (Selberg mean square), A05 ENTROPY.md | §0.1 | refereed SOUND (phase3-F2-m1 (1)) |
| P2 | E_{cL}(X) ≪ X^{1−2c+ε} for 0 < c < 0.2368 | RH | §0.1 | refereed SOUND (m1 (1)) |
| P3 | GRH class restrictions are neutral: c_G(θ, δ, κ) ≥ c_RH(θ − δ) | GRH, Cauchy–Schwarz over χ | §0.2 | SOUND within the C-S method (m1 (2); referee's concavity proof) |
| P4 | Cylinders with a contiguous free block h ≥ L/2 + 4 log2 L have (1 + O(1/L))·2|C|/(L log 2) primes; generalization h + F_below/2 ≥ L/2 + 3 log2 L + C | GRH | §0.3 | base case SOUND with the 1/L fix (m1 (3)); generalization under review (referee [agent]) |
| P5 | E_k(X) ≪ X (log X)³ 2^{−k}, uniformly in k | RH (Selberg: Σ gap² ≪ x log³ x) | §0.5 | under review ([agent]) |
| P6 | #{p < X : s_2(p) ≤ λ log2 X} ≥ X^{e_RH(λ)−ε} for every λ > 0.2368378 (table) | RH, A05 ENTROPY.md, Hoeffding | §0.6 | under review ([agent]) |
| P7 | Bourgain/Swaenepoel transfer to n − p: one extra prescribed bit per run; f(n) ≤ ((1−c)/2 + o(1))L, 0.49895 with c(2) = 0.0021 | Bourgain II, Swaenepoel PLMS 2020 | §3 | refereed SOUND (m1 (4)) |
| P8 | Break-even formulas: c(θ, γ) < α iff γ < (1−θ)H((α − θ/2)/(1−θ)); single window iff θ < 2α | A05 ENTROPY.md | §2, §0.1 note | arithmetic |
| P9 | Power-saving exceptional sets from μ(θ) (pre-RH, Gafni–Tao / Järviniemi) | Gafni–Tao Thm 1.3, Järviniemi Thm "many" | §5 | superseded by P2 for c < 0.2368 |
| D1 | DEAD END: GRH character moments see no digit bias in short blocks | GRH + C-S | §0.4(a) | refereed SOUND (m1 (5a)) |
| D2 | DEAD END: ℓ¹ minor-arc (sup·‖μ̂‖₁) control never beats RH with product tilts | numerics r(q) | §0.4(b), §4 | refereed SOUND (m1 (5b)); (5c) relabelled as bound-type barrier |
| D3 | DEAD END (method): the standard Mauduit–Rivat Type II chain fails for every tilt q ≠ 1/2 | structure of van der Corput + truncation; numerics `typeII/g2.py` | §0.8 item 6 | new (milestone 4) |
| C1 | z(L) ≤ 2, w(L) ≤ 4 for all 3 ≤ L ≤ 6000; Cramér-model agreement within 2% | two codes, 0 mismatches | §6, `sparse/SUMMARY.md` | CHECKED; under review ([agent]) |
| H1 | Digit-side target: tilted level of distribution x^{0.647} and pointwise bilinear middle-digit decorrelation on [x^{0.353}, x^{0.647}] ⇒ ≈ 78% ones | Harman sieve accounting | §0.8 items 1–4, 7 | HYPOTHESIS (numerics support both inputs; no proof) |
