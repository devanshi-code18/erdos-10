# A02 first-principles plan

**Target.** For a fixed budget k, count n not equal to prime plus at most k powers of 2. Track fixed-k versus growing-k rigorously. Seek a logarithmic saving first, and separately quantify the fixed-k density deficit effectively.

**Why this might work.** On a dyadic block restrict powers to at most X/(4k); all candidate prime arguments are positive and comparable to X. The Fourier transform of the ordered sum of powers is G^k with G(α)=∑ e(2^j α). Compare the prime indicator with a local model (pre-sieved integers) on the same n. Do not infer an asymptotic for the weighted prime-pair correlation from a sieve upper bound.

**First lemma.** For restricted shifts, if the local model predicts weighted representation count at least m>0 for every n in a set I and the mean-square residual is at most V, at most V/m² elements of I can have no prime representation. By Parseval the residual square is bounded by ∫|S−S_model|²|G|^{2k}. Diagnose which inputs save a power of X or of log X; compare this to the absolute-moment approach, quotient congruences, and additive amplification by translating exceptional sets.

**Fallback.** Derive an explicit effective baseline (or sharper growing-k regime); give a complete negative statement for whichever proof estimate cannot pay for fixed-k logarithmic saving. Separate full-circle and major-arc obstructions. Check parity and endpoint issues before calling anything proved.
