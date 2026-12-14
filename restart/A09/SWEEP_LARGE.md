# Sharp finite near-prime distance through 2^35 (CHECKED)

Let $D_3(n)$ be the minimum numerical difference $n-p$ over odd primes $p\le n$ with $s_2(n-p)\le3$. Across **all 17,179,869,183 odd targets** $3\le n<2^{35}$:

$$\max D_3(n)=4288.$$

The maximum is attained at $n=28,392,660,077$, with prime $p=28,392,655,789$ and $4288=4096+128+64$. Exact trial division verifies the prime and rules out every smaller eligible shift. For each immediate even successor we can add the unit bit, obtaining at most four terms and difference $\le4289$. This is only a finite computation; large prime gaps already preclude a fixed numerical distance bound for all $n$.

## Reproduction and cross-checks

0. `python3 cover_small.py` checks the 33,554,431 odd targets from 3 to $2^{26}-1$ in one odd-index sieve. The exact maximum of the minimum difference on this lower range is 1030 at $n=48,409,697$.
1. `python3 sweep_segmented.py L --segment-bits 23 --workers 4` for $27\le L\le35$ checks every odd target $2^{L-1}\le n<2^L$ with localized halos. It uses exact segmented Eratosthenes and bit-vector dynamic programming, checked on small target subsamples by trial division and explicit shifts. Full results in `data/segmented-L.csv`. In particular the fixed $m=13,j=0,k=3$ coverage succeeds in all nine blocks. At $m=12,j=0,k=3$ there are 1, 1, 1, and 12 misses in the last four blocks ($L=32,33,34,35$).
2. `python3 cover_fixed.py L --block-index-bits 22 --workers 4` for the same blocks independently sieves by first odd physical multiple and ORs the 299 literal allowed differences below $8192$ in numerical order. The last shift needed in any segment is its maximum minimum distance. The independent block choices are half the size used in the first program. The exact maxima by $L$ are `1042, 1168, 1296, 2120, 2176, 4104, 4096, 4104, 4288`.
3. `python3 verify_cap.py` checks the strongest universal cap of 4288 with the first program's independent sieve and a different representation of the 261 permitted shifts: $[0,4096)$ with at most three ones; $4096+[0,128)$ with at most two suffix ones; $4224+[0,64)$ with at most one suffix one; and 4288 itself. Only even differences are used. All nine blocks pass.
4. `python3 check_witnesses.py` runs exact trial division on the hard examples. For $n=17,088,414,497$ the nearest three-power prime has difference 4104; thus the smaller 4096 window fails there. The global witness at 4288 is checked in the same way.

## Extension through $2^{37}$ (CHECKED)

Two independent segmented algorithms also cover both additional dyadic blocks. With $L=36$ the exact cap is 4480 at $n=47,014,836,287$; with $L=37$ it is 5632 at $n=72,156,782,201$. For the latter, $p=72,156,776,569$ and $5632=4096+1024+512$. Therefore across all **68,719,476,735 odd targets** $3\le n<2^{37}$ the maximum of $D_3(n)$ is exactly 5632. All immediate even successors through $2^{37}$ have distance at most 5633 at budget four (and $n=2$ is itself prime). Reproduce with `python3 cover_fixed.py 36 --block-index-bits 23 --workers 4`, the same command with 37, and independently `python3 verify_cap_larger.py 36 4480` and `python3 verify_cap_larger.py 37 5632`. The latter uses 269 and 288 explicitly verified allowed shifts, respectively, represented by binary prefixes. `python3 check_witnesses.py` verifies both sharp witnesses by exact trial division, including absence of smaller eligible differences. These computations do not prove an asymptotic statement.

## Adaptive quotient benchmark

At $L=35$, allowing $m=12,\ldots,17$ and low budget $k=1$ on odd targets leaves 214 misses with $j=2$. At $j=3$ the adaptive union covers all odd targets, while the best fixed $m$ still leaves 43,184 misses. By the parity lift the same comparisons hold for their immediate even successors with low budget $k=2$. Here $j$ caps unrestricted high *positions*; successful hits need not attain the total weight $k+j$. In particular this adaptive comparison is distinct from the all-target cap for total weight three above.
