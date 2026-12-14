# Binary subtraction and digit cylinders

Let `L` be a common bit length, with leading zeros allowed. For `0 <= n,p < 2^L` let `r=(n-p) mod 2^L`, and let `b_i` be the borrow entering bit `i`. Subscripts on `n,p,r` denote binary digits.

## PROVED: exact borrow rule

We have `b_0=0`, `b_i=1` iff `n mod 2^i < p mod 2^i`, and

```
r_i = n_i - p_i - b_i + 2 b_{i+1} = n_i xor p_i xor b_i.
b_{i+1} = b_i if n_i=p_i; p_i otherwise.
```

Proof: subtraction up to bit `i-1` leaves a negative signed value in `(-2^i,0)` exactly when its residue must be increased by `2^i`, borrowing one unit from bit `i`. At bit `i`, choose `b_{i+1}` to make `n_i-p_i-b_i+2b_{i+1}` either 0 or 1; the two cases above follow. Thus a mismatch resets the borrow to the digit of `p`; a matching position propagates it. On a match the output bit is the incoming borrow; on a mismatch it is the complement of the incoming borrow. In particular, for `p<=n`, summing the integer recurrence and using `b_L=b_0=0` gives

```
s_2(n-p) = s_2(n) - s_2(p) + sum_{i=1}^{L-1} b_i.
```

Consequently, even matching all but two digits is not enough. Take any prime `p=3 mod 4`, write its bit length as `m`, and set `n=p+2^m-2`. Clearing bit 1 and setting bit `m` are the only changes, but `s_2(n-p)=m-1`. Both integers are comparable (`n<3p`); there are infinitely many such primes by Dirichlet. Conversely, a tiny difference need not entail few changes: adding 1 to a number ending in `t` ones flips `t+1` digits, for an appropriately padded length. For `n=2^L-1`, there are no borrows in `n-p` and `s_2(n-p)=L-s_2(p)` exactly.

## PROVED: exact projection through a digit cylinder

A digit cylinder `C` consists of all `L`-bit words `p` obtained by fixing the bits outside a set `F` of `d` free positions. For every `n`, the map from `p in C` to the vector `(r_i)_{i in F}` is a bijection. To invert, scan upwards: at a fixed position use its prescribed `p_i`; at a free position recover `p_i` from `r_i xor n_i xor b_i`; then update the borrow. Thus precisely `binom(d,j)` words have weight `j` on the free output positions, and

```
#{p in C : p<=n and s_2(n-p)<=k} <= sum_{0<=j<=k} binom(d,j).
```

A matching odd example shows sharpness: choose `n=2^L-1`, let `F` omit position 0, and fix all bits outside `F` to 1. The borrowed difference is the bitwise complement, is always nonnegative, and has zeros outside `F`. In particular, no digit cylinder with `d>k` certifies the budget `k` on every point. This applies to arbitrary n-dependent masks, including masks mixing prefixes, suffixes, and isolated positions. If a common support `S` rather than just a budget is required, then fixing the output to zero outside `S` leaves exactly `2^{|F∩S|}` possible free-output vectors before imposing the other output conditions.

## PROVED: bound for using just cylinder counts

For any fixed `delta>0`, when `d>=delta L` and `k=o(L)`, the upper bound is `2^{o(L)}` uniformly (for `1<=k<=d/2` use `(ed/k)^k` as a binomial-tail bound; for `k=0` use 1). A prime-counting asymptotic of order `2^d/L` on the cylinder alone does not force overlap with this set. The same argument applies to a budget of `d/2 - C sqrt(L log L)` for a sufficiently large absolute `C`: Hoeffding's inequality bounds the candidate fraction by `exp(-2 C^2 L log L/d) <= L^{-2 C^2}`. A single-count obstruction like this does not yet show that *simultaneous* counts in all cylinders fail to force overlap; the next lemma does.

## PROVED: joint counting obstruction

Fix `0<eta<1` and `0<alpha<eta/2`. Discard from the primes every `p` of bit length `m` with at most `alpha m` zero bits in its ordinary binary expansion. Write `Q` for the primes retained. For every `L` and every `q in Q` with `q<=2^L-1`, writing `m` for its bit length gives

```
s_2((2^L-1)-q) = L-s_2(q) > L-(1-alpha)m >= alpha L.
```

Thus `Q` has no sublogarithmic or constant uniform budget, failing at every sufficiently large Mersenne target. Meanwhile for some `c>0`, uniformly for all `L`-bit digit cylinders `C` with `d>=eta L` free bits, the number of discarded primes in `C` is `O(2^{-cL}|C|)`. To see this, take the `t=floor(eps L)` highest free bits for any fixed `0<eps<eta-2 alpha`. Uniformly at random in `C`, they are all zero with probability `2^{-t}`. Otherwise condition on them: the remaining `d-t` free bits are strictly below some 1 and hence count as genuine binary digits, not padding. Their number of zeros is binomial with parameters `d-t` and `1/2`. A discarded integer has at most `alpha m<=alpha L` such zeros, a fixed linear distance below the mean. Hoeffding gives probability at most `exp(-c' L)` for an `eps,eta,alpha`-dependent `c'>0`. (The bound counts all integers with the deletion property, not just primes.)

Consequently `Q` retains every uniform cylinder asymptotic with main term comparable to `|C|/L` at these dimensions, including any polynomial-logarithmic relative error and Bourgain's or Swaenepoel's stated mask ranges on choosing `eta` below their minimum free fraction. Counts weighted by `log p` change by at most an additional factor `O(L)`; one can leave higher prime powers in a von Mangoldt counting function untouched for this comparison.

Also, for any fixed `theta>=eta`, `Q` retains every uniform short-interval lower bound `>> H/log x` on integer intervals of length `H>=x^theta` contained in `[x,2x]`. Cover the interval by at most two aligned dyadic cells of size `2^h`, where `h=ceil(log_2(H+1))`; these have `h` free bits and fit inside a common ambient length `L=log_2 x+O(1)`. If `h>=eta L-O(1)`, the above argument still gives exponential saving since `alpha<eta/2` strictly. The total lost is `O(2^{-cL}H)`. This compares assertions about a set of primes deemed available, not a statement that such remainders fail for the actual primes. It does not apply to genuinely fine correlation estimates on the discarded subset.

## Sources and exact scope

- [Bourgain, *Prescribing the binary digits of the primes, II*](https://arxiv.org/pdf/1307.0398), theorem, §1: arbitrary positions and values, bit 0 odd, `r<cL` other fixed bits, count `~ 2^{-r} 2^L/log(2^L)`; leading zeros permitted. It does not assert any mask with `o(L)` free digits.
- Swaenepoel, *Prime numbers with a positive proportion of preassigned digits*, Proc. Lond. Math. Soc. (3) 121 (2020), 83–151; [summary slides 6–7](https://iecl.univ-lorraine.fr/wp-content/uploads/2023/07/Monday-12-Swaenepoel-C.pdf): any base, with nonzero leading digit and unit last digit, a power of `L` saving in the relative error; an explicit binary fraction about `0.0021` is admissible (use any smaller constant). This does not approach prescribing nearly all bits.
- [Dartyge, Rivat and Swaenepoel, *Prime numbers with an almost prime reverse*](https://arxiv.org/abs/2506.21642): a Bombieri–Vinogradov-type estimate after reversing digits, used to find primes whose reversals have boundedly many prime factors. Reversal is a fixed digit permutation, not the target-dependent subtraction automaton, and boundedly many prime factors is not a bound on binary weight.
- [Maynard, *Primes with restricted digits*](https://arxiv.org/abs/1604.01041): an omitted digit in base 10. The restriction is on the digits of the prime itself, not on the output of subtraction from arbitrary `n`. Omitting one of the only two binary digits instead gives either no positive integers or all-ones integers (Mersenne numbers), for which infinitude of primes is open. This does not rule out fresh Fourier or sieve analysis of `p=n-r` with correlated restrictions on `r`.

## PROVED: any syndetic family gives full coverage

If `S` contains a member in every sufficiently late block of `D` consecutive integers and every sufficiently large member of `S` has budget at most `K`, then every sufficiently large integer has budget at most `K+floor(log_2 D)`. Pick `m in S` with `n-D+1<=m<=n`; append the binary expansion of `n-m` and carry. The extra cost is at most `floor(log_2 D)` since the smallest integer with `w` ones is `2^w-1`. For a fixed arithmetic progression take `D` equal to its modulus.

## PROVED: transference from one cylinder per bit length

For each `m`, choose any nonempty cylinder `C_m` of integers of exactly `m` bits, with `t_m` assigned bits not counting the leading 1. The assigned positions and values may depend arbitrarily on `m`. Every `n` of `m+1` bits lies at a nonnegative binary difference of weight at most `t_m+1` from a member of `C_m`.

Proof: starting with `n`, process the assigned bits below position `m-1` in increasing order. If bit `i` does not match, subtract `2^i`; this flips bit `i` and does not change any lower bit. The total at this stage is at most `2^(m-1)-1`, even when every such position is assigned, so the resulting integer `v` is still at least `2^(m-1)`, since `n>=2^m`. Also `v<2^(m+1)`. Write `v=A*2^(m-1)+b` with `1<=A<=3` and `0<=b<2^(m-1)`. Subtract `(A-1)*2^(m-1)`, which is zero or one power of two, leaving `u=2^(m-1)+b` in `C_m`. The resulting sum of powers (carried if necessary) has the promised weight.

Consequently if all sufficiently large members of these cylinders have budget `K`, and `t_m<=t` is bounded, then *all* sufficiently large integers have budget `K+t+1`. This does not require the union of the cylinders to be syndetic; it applies, for example, to one arbitrary constant-width binary prefix at every bit length. More generally, a uniform `o(m)` budget on the cylinders with `t_m=o(m)` implies a uniform `o(log n)` budget everywhere. A theorem for all members of any such family would thus essentially achieve the corresponding global target; a positive fraction of each cylinder does not suffice.
