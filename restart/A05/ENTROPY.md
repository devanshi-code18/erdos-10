# The entropy threshold of the disjoint-interval method

Let `f_P(n)=min_{p<=n,p in P} s_2(n-p)` with infinity for an empty set, where `P` is a set of positive integers. Take fixed `0<theta<1` and `0<gamma<1-theta`. Write `H_2` for binary entropy and use its inverse on `[0,1/2]` only. Define

```
beta = (1-theta) H_2^{-1}(gamma/(1-theta))
alpha_star = theta/2 + beta.
```

## Hypothesis on counts (D)

For each `nu>0` there exist `d_0,C>0` such that for all large `X`, any disjoint family of intervals `[a,a+a^theta]`, with integers `a in [X,2X]` and `#(P intersect (a,a+a^theta]) <= d_0 a^theta/log X`, has cardinality at most `C X^(gamma+nu)`.

## PROVED: upper and matching black-box obstruction

1. If `P` has (D) then `limsup_{n->infinity} f_P(n)/log_2 n <= alpha_star`.
2. If `P` has (D), set `Q = P \ E` with `E` the positive integers having at most `alpha_star m` zero digits in their own (not padded) `m`-bit expansion. Then `Q` has (D), with possibly smaller `d_0` and larger `C`, yet `f_Q(2^L-1) > alpha_star L` for every `L`. Thus (D) alone cannot imply a smaller coefficient, let alone a sublinear budget. When `2 alpha_star<eta`, all uniform cylinder asymptotics with `d>=eta L` free binary positions survive on `Q` as well (the joint barrier in `BORROWS.md`). All uniform interval counts at lengths `>=X^eta` survive under the same inequality. The obstruction concerns counts as black-box inputs, not failure of any representation for the actual primes.

### Proof of upper bound

Fix `beta'>beta` small enough that `beta' < (1-theta)/2`. For input `n`, let `X=n/2`, `h=ceil(theta log_2 n)+1`, `B=2^h`, and let `M=floor(log_2(n/(4B)))`. For each `M`-bit integer `u` of weight `floor(beta' log_2 n)` take `a_u=n-B(u+1)`. These are distinct integers between `3n/4` and `n`, and the intervals `[a_u,a_u+a_u^theta]` are disjoint, since `a_u^theta<=n^theta<B`. Their number is

```
binom(M, floor(beta' log_2 n)) = n^((1-theta) H_2(beta'/(1-theta)) + o(1))
```

by Stirling, and its exponent strictly exceeds `gamma`. Choose `nu>0` smaller than that excess. Some interval is not deficient. For every `p` in that interval with `a_u<p<=a_u+a_u^theta`, the difference is exactly `B u + b` with `0<=b<B`. Among all such `b`, Hoeffding bounds the number whose weight exceeds `h/2+2 sqrt(h log log n)` by `O(B/(log n)^8)`. This is smaller, for large `n`, than the number `>d_0 a_u^theta/log X` of available points in the interval (`a_u^theta` is comparable to `B`). Hence `f_P(n) <= (theta/2+beta') log_2 n + O(sqrt(log n log log n))`. All estimates are uniform in `n` for fixed `beta'` and chosen `nu`. Now let `beta'` approach `beta` in the limsup.

### Proof that (D) survives the deletion

It is convenient to use any fixed `alpha<1/2` in the deletion, then set `alpha=alpha_star`. With `L=ceil(log_2(4X))`, take cells of size `B=2^h`, where `h=ceil(log_2((2X)^theta+1))=theta L+O(1)`. Each interval in (D) meets at most two cells, with integer containment understood; using three instead would make no difference. Each cell that meets the relevant range `[X,3X]` consists of integers of a single bit length `m=L+O(1)`: all share a nonzero prefix `v` of length `m-h`, and the `h` suffix bits are free. Write `z(v)` for the number of zeros in the prefix. Choose a small fixed `epsilon>0`. Call the cell exceptional if

```
z(v) <= (alpha - theta/2 + epsilon) L.
```

In a nonexceptional cell a deleted integer must have at most `alpha m-z(v) < h/2-epsilon L+O(1)` suffix zeros. Hoeffding bounds the number of such integers by `O(B exp(-c_epsilon L))`. The number of exceptional cells is zero if the threshold is negative. Otherwise, provided the normalized threshold lies below `1/2`, it is at most

```
X^((1-theta) H_2((alpha-theta/2+epsilon)/(1-theta)) + o(1)).
```

This follows by summing the corresponding binomial tail for the `m-h` prefix bits over the bounded number of values of `m`; the leading bit requirement can be ignored for the upper bound. For a disjoint family, at most `O(1)` intervals intersect each exceptional cell: their left endpoints lie in a region of length at most `B+(2X)^theta=O(X^theta)` and have mutual separation at least `X^theta`.

Now set `alpha=alpha_star`, fix any target `nu>0`, and take `epsilon` small enough that the entropy exponent is `<gamma+nu/2`, by continuity and `beta<(1-theta)/2`. The intervals meeting exceptional cells are `O(X^(gamma+nu))`. An interval meeting only nonexceptional cells loses `O(X^theta exp(-c_epsilon L))=o(a^theta/log X)` points. Hence an interval deficient for `Q` at threshold `d_0/2` was deficient for `P` at `d_0` once `X` is large; apply (D) for `P` with the given `nu`. This proves (D) for `Q`. Finally, for `q<=2^L-1` in `Q` with bit length `m`, the complement identity shows `s_2((2^L-1)-q)=L-s_2(q)>L-(1-alpha)m>=alpha L`. This proves the obstruction. The same deletion preserves finitely many disjoint-interval hypotheses simultaneously whenever `alpha` is no larger than all their thresholds (if `alpha` is smaller, the exceptional cells are no more numerous).

## Application at `theta=0.45` and `theta=0.50`

[Järviniemi, *On large differences between consecutive primes*, Theorem 3.2](https://arxiv.org/pdf/2212.10965v2) states exactly (D) for the primes with `(theta,gamma)=(0.45,0.18)` and `(0.50,0.07)`. This yields, for the first pair, the coefficient `0.225+0.55 H_2^{-1}(0.18/0.55)` (less than `0.258`); the prior report already proves the slightly rounded `0.258`. The stronger new conclusion here is sharpness for the disjoint-interval estimate, even when given together with the second exponent, prescribed-digit asymptotics, and uniform short-interval counts at exponent `0.52` or `0.525`. The thresholds are checked to the displayed precision by `python3 entropy.py` (closed form in the theorem is exact). No optimality claim is made about methods that examine locations of the bad intervals, count primes in genuinely restricted difference sets, exploit finer-scale prime inputs, or otherwise use more than the abstract count bounds.
