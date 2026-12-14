# A05: a weighted Fourier obstruction at radius 0.275

## PROVED

For `N=2^L`, let `mu` be **any probability distribution** supported on differences of binary weight at most `cL`, where `c<=0.275`. Use the Fourier transform `F(t)=sum_x mu(x) exp(2 pi i t x/N)`. Then

```
sum_{t mod N} |F(t)| >= N^[1-(H_2(c)+G(c))/2],
G(c)=log_2(113/100) + 4c log_2(10/7).
```

In particular the exponent is greater than `0.204` at `c<=0.275`, and greater than `0.234` at `c<=0.258`. The same bound holds for measures on candidate primes `p` via `r=n-p`. This strengthens the indicator-only result in `EXTENSION.md`: weighting the allowed candidates cannot meet the `1/5` exponent needed to use the bare absolute Fourier `ell^1` route with a uniform `N^(4/5)` prime-sum error. Since `|F(t)|<=1`, removing any polylogarithmic number of major-arc grid points has no effect on this conclusion. This does not address more localized minor-arc estimates or a weight with genuinely substantial support outside the allowed ball.

### Weighted cyclic energy lemma

Take `z=7/10`. For nonnegative real arrays `g_1,...,g_4` on `L`-bit words and any target `h` modulo `2^L`, let `T_L(g_1,...,g_4;h)` be the sum over `x_1+x_2-x_3-x_4 = h mod 2^L` of

```
prod_{1<=i<=4} z^s_2(x_i) g_i(x_i).
```

Then `T_L <= (113/100)^L prod_i ||g_i||_2`, with ordinary counting norms. This is an induction on `L`, uniform in `h`. At `L=0` it is equality. For each low digit `e_i` write `x_i=2y_i+e_i`. Only quadruples of low digits with `sum e_i` of the same parity as `h` survive. For each of these the remaining congruence has the fixed target `(h-e_1-e_2+e_3+e_4)/2` modulo `2^(L-1)`. The induction hypothesis therefore costs `(113/100)^(L-1)` times the product of the norms of the four indicated slices. Denote the norms of the two slices for `g_i` by `a_i,b_i`; thus `a_i^2+b_i^2=||g_i||_2^2`. The last one-bit sum equals the parity projection

```
( prod_i (a_i+z b_i) + (-1)^h prod_i (a_i-z b_i) ) / 2.
```

By the triangle inequality and Hölder over the two signs, this is at most

```
prod_i [ ((a_i+z b_i)^4+(a_i-z b_i)^4)/2 ]^(1/4).
```

Dividing each bracket by `(a_i^2+b_i^2)^2` gives the quadratic

```
P(t)=(1-t)^2+6z^2t(1-t)+z^4t^2,  t=b_i^2/(a_i^2+b_i^2) in [0,1].
```

Zero-norm slices are harmless (if both slices are zero the entire original sum vanishes). At `z=7/10`, the quadratic is `1 + (47/50)t - (16999/10000)t^2`. Its maximum over all real `t` is strictly below `113/100`, by completing the square, proving the induction.

### Deduction by Plancherel and Hölder

Put `k=floor(cL)` and take each `g_i(x)=z^-s_2(x) mu(x)`. Applying the lemma to `h=0` bounds the weighted collision energy of `mu` by `(113/100)^L z^(-4k) ||mu||_2^4 = N^G(k/L) ||mu||_2^4`. Orthogonality gives

```
||F||_4^4 = N T_L(g_1,...,g_4;0) <= N^(1+G(k/L)) ||mu||_2^4,
||F||_2^2 = N ||mu||_2^2.
```

Hölder yields `||F||_1 >= ||F||_2^3/||F||_4^2 >= N^(1-G(k/L)/2) ||mu||_2`. Since `mu` has total mass 1 and support of size at most `2^(L H_2(c))` by the binomial-tail entropy bound, `||mu||_2 >= N^(-H_2(c)/2)`. Monotonicity of `G` finishes the proof. For the claimed decimals the checks give `H_2(.275)<.849`, `G(.275)<.743`, `H_2(.258)<.824`, and `G(.258)<.708`, by exact rational arithmetic. Run `PYTHONDONTWRITEBYTECODE=1 python3 weighted_fourier.py`; the proof is independent of the finite checks.
