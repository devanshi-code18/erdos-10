# Referee verdict: A02 claim 9 (referee [agent], 2026-12-12)

SOUND, no gap; constants recomputed; zero-density input checked against the published statement.
Theorem: there are effective C, X0 with E_k(X) <= C·X·e^(-k/200) for all X >= X0 and 3 <= k <= log X. Only standard prime-distribution inputs (Jutila's zero-density N(sigma,Q) <= c(eps)Q^((6+eps)(1-sigma)), sigma >= 4/5, as stated in Thorner–Zaman (1.4); effective zero-free region for zeta). No subgroup / congruence lemma, no Siegel, no Deuring–Heilbronn.
- Small k: proof runs once both binary blocks have >= K0 bits; below that trivial with C >= e^(K0/200).
- k ~ a·log X: X^(1 - a/200) holds for a <= 1.
- Real zeros: conductor >= 3 so only arcs q >= 3, controlled by the low block; no exceptional-zero treatment needed.
- High zeta zeros: L^2 mean square of the high-block factor + stationary phase, Y·H1^(-1/2) total. Low zeta zeros: coefficientwise, every Fourier coefficient moves <= 1/2.
- Constants: H2(2eta) = 0.0508 <= 9/175; theta - H2(2eta) = 0.0092 > 7/1000; tau = H2(8eta) = 0.157 < 1/4; per-k rates 0.005257 / 0.006931 / 0.013863 vs 0.005 needed (thin but valid).
Status: supersedes claims 5 and 7; removes the subgroup lemma from all growing-budget results (still needed for claim 6). Matches the e^(-Ck) barrier of claim 8 up to the constant. No published quantitative one-prime bound found (Gallagher 1975 qualitative). No saving in X at fixed k: Erdős #10 untouched.
