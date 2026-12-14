# Referee verdict: A02 lower-tail lemma + P_2 assembly (referee [agent], 2026-12-12)

Overall: the P_2 theorem is SOUND. For each fixed A, all but O_A(X/log^A X) integers n <= X are a sum of at most k_A powers of 2 and an integer with at most 2 prime factors (k_A depends on A, not X).
- LOWER_TAIL.md SOUND (re-proves the subgroup atom bound by flattening; two-prime step via Bourgain–Chang / BGK; distortion + likelihood; head step; martingale e^(-c v^7); transfer). Valid up to Z = exp((log Y)^(1/2-eps)); P_2 needs only Z = (log Y)^(B1).
- tau_3-weighted dispersion SOUND (diagonal L^(-h)(log Y)^15; smooth-part moduli <= Y^0.53 negligible by Poisson).
- Bettin–Chandee on unequal boxes SOUND (Thm 1, arXiv 1502.00769, read directly; exponent (64/125)(39/20) = 0.9984 < 1).
- Assembly SOUND: pooling valid (bound holds deterministically for every tau_3-bounded coefficient sequence); level Y^0.5119, 1/0.5119 = 1.9535 < 2 - 0.044560.
- Claims 6 and 7 become unconditional (they rested only on the subgroup lemma).
Rests only on: Greaves 1986 Thm 1, Bettin–Chandee, BGK, Bourgain–Chang, BSG, Plünnecke–Ruzsa.
Caveats (not gaps): Greaves' remainder form checked only through secondary statements (original paywalled); BGK / Bourgain–Chang constants asserted effective, not documented; P_2 is not a prime, so Erdős #10 is untouched.
