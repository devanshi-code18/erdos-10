# Erdős problem #10: exact verification through $10^{16}$

**Result.** The extension from $F=1{,}495{,}335{,}813{,}775{,}360$ through $H=10^{16}$ contains **175,127** integers that require exactly four powers of two in a representation as a prime plus powers of two, and **none** that require five or more. The extension counts $(F,H]$, so adding the previous 57,377 cases gives **232,504** exactly-four integers through $H$.

This is **one exact mixed-engine pass over the extension**, not two independent full-range passes. The candidate certificates, calibration comparisons, and historical overlap test different parts of the computation; none substitutes for an independent exhaustive search over the entire range. The result is finite, not a proof of the conjecture.

## Reduction and exhaustive search

Let $s_2(m)$ be the number of set bits in a nonnegative integer. The minimum number of powers of two summing to $m$ is $s_2(m)$, even if repeated powers are allowed: merge each pair of equal powers until the binary expansion remains. For odd $n$, let $c(n)=\min_{p\le n,\ p\text{ odd prime}} s_2(n-p)$. Then, allowing the prime 2, the exact budgets are

$$b(n)=\min(c(n),s_2(n-2)),\qquad b(n+1)=\min(1+c(n),s_2(n-1)).$$

The second identity follows because $n-p$ is even, so adding 1 adds a low bit without a carry. If $c(n)\le2$, neither target needs four powers. It therefore suffices to exhaustively find the odd $n$ for which every legal even shift $m$ of weight at most two gives a composite $n-m$ ($m\le n-3$). No residue class is assumed to contain all exceptions.

The search first sieves odd primes in each window including its left history. Bitmap shifts mark targets with a prime witness at shifts below $2^K$; the code directly tests every remaining legal shift on the survivors, using residue filters and deterministic seven-base Miller–Rabin over the supported integer range. In the two-pass bitmap closure, the first pass uses zero and bits 1 through $K-2$, and the second zero and bits 1 through $K-1$. Their sumset consists exactly of the allowed shifts below $2^K$: repeated lower bits carry into a singleton, and the highest bit cannot be repeated.

The postprocessor generates a proper factor for every failed shift not discharged by small-prime division, and a weight-three prime witness. A separate Python checker verifies the factors, witness and digit counts. Every returned odd candidate had $c(n)=3$; the exact-four list consists of its even successors only when the prime-2 alternative does not improve the budget. A higher-budget candidate would require separate investigation; it cannot be accepted by the supplied reproduction checker as a four-power case. Certificates prove the classifications of the returned rows. Completeness rests on the exhaustive enumerators.

## Shards and search engines

For shard $i=0,\dots,483$, take $L_i=F+i2^{44}$ and $U_i=\min(F+(i+1)2^{44},H)$. Search odd $n$ in $[L_i,U_i)$, and count targets in $(L_i,U_i]$ using $n$ and $n+1$. Both endpoints are even. The CPU uses exact endpoints, including the last shard. CUDA requires endpoints aligned to $2^{28}$; the reproduction script rounds the search end up if necessary and discards candidates outside the mathematical interval before certification. No production CUDA shard used padded data in the count.

| Engine | Shards | Exactly four | Settings |
|---|---:|---:|---|
| Optimized CPU (`fwd_fast.c`) | 416 | 153,278 | $J=2$, $K=23$, window exponent 23, batch exponent 4; 64 threads per production worker |
| Extended G1 CUDA (`g1_ext.cu`) on NVIDIA A100 | 68 | 21,849 | $K=24$, $2^{28}$-integer segments, integer Montgomery arithmetic below $2^{63}$ |

The CPU source uses a cache-sized segmented sieve with a wheel for small primes and a left guard for the two-pass closure. The CUDA source uses exact shared-memory bit updates and a global bit sieve with persistent offsets for larger primes. Aggregate verifier time on the CUDA partition was 3.22 A100-hours, excluding calibration, upload and idle time; this partition was dispatched on two devices.

## Calibration and historical overlap

On each probe below, the production CUDA source at $K=20$, its legacy comparison modes, and an independent CPU search agreed on the prime count, window survivors, and exact candidate list. Both devices reproduced the positive probe. The CPU prime counts are available from the supplied instrumented baseline (`fwd_prime_count.c`).

| Probe, odd search interval $[L,U)$ | Odd primes | Window survivors | Returned candidates |
|---|---:|---:|---|
| $[1{,}495{,}327{,}223{,}840{,}768,\ 1{,}495{,}331{,}518{,}808{,}064)$ | 122,916,824 | 409,879 | one: 1,495,329,566,565,465 |
| $[9{,}999{,}991{,}145{,}758{,}720,\ 9{,}999{,}999{,}735{,}693{,}312)$ | 233,157,732 | 1,137,769 | none |

On a separate width-$2^{40}$ tuning interval immediately below $H$ (aligned to $2^{28}$), all three window choices gave identical prime counts and identical lists of 13 candidates. The measured times for $K=20,22,24$ were 20.8, 15.2 and 13.3 seconds respectively; the production CUDA pass used $K=24$.

The earlier F4 report (`phase3/F4/m4/F4/REPORT.md`, §1b) records **31,728** exactly-four targets for $(2^{50},2^{51}]$ by original G1. The prior verified list contributes **9,291** through $F$, and the **CPU** section of this extension contributes **22,437** in $(F,2^{51}]$; their sum is exactly **31,728**. This is a count match: the original full-block G1 list is no longer available for a list-by-list comparison. The earlier list through $F$ is included as odd candidates; its exactly-four targets are their successors.

## Data and reproduction

- `data/exactly-four.txt.gz`: sorted decimal integers, one per line, for the extension only.
- `data/shards.csv`: inclusive target bounds at the upper end, engine, exact-four count, five-or-more count, and SHA-256 of the raw certificate text and archived gzip bytes for each shard. The hashes refer to the original verified certificates, not to the target list or entire shard archive. The package contains the table and sources, not the full set of certificate payloads. Certificate hashes may differ if a reproduction chooses another valid factor or uses a different compressor; compare the exact target lists and check all witnesses.
- `data/historical-overlap-odd.txt.gz`: prior odd candidates in $[2^{50},F)$ used in the overlap count.
- See [README.md](README.md) for build, run and data-check commands; see [SECOND_PASS.md](SECOND_PASS.md) for the proposed independent rerun.
