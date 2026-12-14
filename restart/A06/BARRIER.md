# Barrier: named averaged conjectures cannot give YES at any budget (relativized). PROVED

Setting. For A subset of the primes P and B subset of N write theta_A(x;B) = sum_{p in A cap B, p <= x} log p.

## Construction
For i >= 1 let k_i -> infinity be nondecreasing with k_i <= i, L_i = 2^i, n_i = 2^{L_i} - 1, and
D_i = { primes p <= n_i : s_2(n_i - p) <= k_i },  D = union D_i,  A = P \ D.
(i) NO for A: for every K and every i with k_i >= K, no p in A has s_2(n_i - p) <= K.
(ii) Sparsity: every s < 2^{L_i} with s_2(s) <= k_i is at most 2^{L_i-1}+...+2^{L_i-k_i}, so every p in D_i is
     >= 2^{L_i - k_i} - 1 >= 2^{L_i - i} - 1, and |D_i| <= (L_i+1)^{k_i}. Stage i meets [1,x] only if
     2^i - i <= log2(x+1), so 2^{i-1} <= log2(x+1), i <= log2 log2(x+1) + 1 and L_i + 1 <= 2 log2 x + 3. Hence
     |D cap [1,x]| <= (log2 log2 x + 2) (2 log2 x + 3)^{log2 log2 x + 2} = exp(O((log log x)^2)) = x^{o(1)}.
(iii) Transfer: for all x and all B, |theta_A(x;B) - theta_P(x;B)| <= |D cap [1,x]| log x = x^{o(1)}.

## Consequences (each: if P satisfies the estimate then A satisfies it with the same main term and an
## additive x^{o(1)}, which the stated error term absorbs)
(a) GRH-strength progression estimates theta(x;q,a) = x/phi(q) + O(x^{1/2} log^2 x), all q, a.
(b) Montgomery's conjecture psi(x;q,a) = x/phi(q) + O_eps(x^{1/2+eps} q^{-1/2}), all q <= x
    (error >= x^eps); in particular all moduli 2^m and 2^m - 1.
(c) Elliott-Halberstam: sum_{q <= x^{1-eps}} max_{y<=x} max_a |theta(y;q,a) - y/phi(q)| << x (log x)^{-C}:
    the change is <= x^{1-eps} x^{o(1)}.
(d) Pair correlation in its prime form (Goldston-Montgomery): I(X,h) = int_1^X (theta(x+h)-theta(x)-h)^2 dx
    ~ h X log(X/h) for 1 <= h <= X^{1-eps'}. With e(x) = theta_P(x+h)-theta_P(x) - (theta_A(x+h)-theta_A(x)),
    0 <= e(x) <= (log 2X) #(D cap (x,x+h]), so int e^2 <= (log 2X)^2 h |D cap [1,2X]|^2 = h X^{o(1)};
    by Cauchy-Schwarz I_A = I_P + O((I_P h X^{o(1)})^{1/2} + h X^{o(1)}) = I_P (1 + O(X^{-1/2+o(1)})).
(e) Uniform Hardy-Littlewood k-tuples: #{x <= X : x+h_j in A for all j} changes by <= k |D cap [1, X+H]|.
(f) Bateman-Horn / quantitative Schinzel H for f_1..f_k of degree <= g: the count changes by
    <= k g |D cap [1, max f(X)]| = X^{o(1)}.
(g) Cramer's gap conjecture: if every interval of length C (log x)^2 = 2^j below x meets P, then with k_i <= eps log2 log2 n_i
    every interval of length 2^j (2^{k+1}+2) <= 5 C (log x)^{2+eps} below x meets A. Proof: let W be such an interval
    in the range [2^{L_i - i} - 1, n_i] of stage i (stage ranges are disjoint since 2^{i+1}-i-1 > 2^i for i >= 2), k = k_i.
    I = n_i - W is an interval of length 2^j(2^{k+1}+2); write its integers as t 2^j + u, 0 <= u < 2^j. I contains
    >= 2^{k+1} complete blocks with consecutive t, hence one block with the k+1 lowest bits of t equal to 1. Every
    s in that block has s_2(s) >= k+1, the block is an interval of length 2^j, so n_i - block contains p in P, p not in D_i.
(g') Cramer-type gaps in all progressions, CAP(c): for every q <= x/(log x)^{c+2} and a coprime to q, every window of q (log x)^c
    consecutive integers below x contains a prime = a (mod q). Then A satisfies CAP with exponent c + eps when k_i <= eps log2 log2 n_i.
    Proof. Let p = a + jq run over the AP in a window below n_i (stage ranges as in (g)), s_j = n_i - p, q = 2^r q' with q' odd, k = k_i.
    sigma_j = floor(s_j/2^r) = floor(s_0/2^r) - j q' runs mod 2^{k+2} through all residues with period 2^{k+2}. If r >= 1 choose j_0 with
    sigma_{j_0} = -1 (mod 2^{k+1}); if r = 0 choose j_0 with sigma_{j_0} = s_{j_0} = 2^{k+2} - 2 (mod 2^{k+2}) (so s is even, p odd).
    For j = j_0 (mod 2^{k+2}) the k+1 bits of s_j just above the fixed low part are all 1, so s_2(s_j) >= k+1 and p is not in D_i;
    these p form a reduced progression mod q 2^{k+2} (p odd, coprime to q), which by CAP(c) for P contains a prime of P in every
    window of length q 2^{k+2} (log x)^c << q (log x)^{c+eps}. QED
    Consequently Prop E(1)'s budget c log2 log n is optimal from CAP up to the constant: A satisfies CAP(c+eps) and f_A(n_i) > k_i.
Each of (a)-(g') is therefore consistent with NO in the relativized sense: any derivation of YES (at any bounded budget; with k_i = i, any budget
k(n) <= log2 log2 n for (a)-(f)) from these estimates alone also applies to A, where it is false.
H_odd and H_4 of THEOREMS.md are not of this type: Pred depends only on the integers, while s^A(n_i) = 0 once k_i >= 4
(n_i is odd and every p with s_2(n_i - p) <= k_i was deleted), although Pred(n_i) >> (log n_i)^2.
So the weakest sufficient hypotheses must constrain individual sets of size exp(O((log log x)^2)) or smaller.

## Proposition E (what the named statements do give) — PROVED
(1) Cramer-type gaps in progressions mod 2^j, CAP(c): for large n and 2^j <= n/(log n)^{c+1}, every interval
    (y - 2^j (log n)^c, y] inside [n/2, n] contains a prime = y (mod 2^j) (y odd). Then f(n) <= c log2 log n + 2.
    Proof: n odd: j = floor(log2(n/(log n)^{c+1})), y = n gives p = n (mod 2^j), n - p = 2^j t, t < (log n)^c,
    s_2(n-p) = s_2(t) <= c log2 log n + 1. n even: apply to y = n-1 and add 2^0.
(2) Montgomery-type short intervals in progressions (y >= q x^eps) give f(n) <= eps log2 n + 2 the same way.
(3) Unconditionally f(n) <= 0.258 log2 n (Jarviniemi; shared fact).
By (g) and the construction with k_i -> infinity slowly, no statement of type (a)-(g) yields a bounded budget.

## Theorem D' (the sensitivity threshold is exactly polylogarithmic) — PROVED
(1) For every nondecreasing k(x) -> infinity there is A subset P with |(P \ A) cap [1,x]| <= (log x)^{k(x)} for large x and
NO for A. Proof: in the construction take k_i -> infinity slowly. D_i lies in [2^{L_i - k_i} - 1, n_i] and |D_i| <= (L_i+1)^{k_i}.
If D_i meets [1,x] then L_i - k_i <= log2(x+1), so L_i <= 2 log2 x + 2 (k_i <= L_i/2), and the number of such i is <= log2 log2 x + 2.
Hence |D cap [1,x]| <= (log2 log2 x + 2)(2 log2 x + 3)^{k_{i(x)}}, which is <= (log x)^{k(x)} once k_i grows slowly enough. QED
(2) Conversely YES is equivalent to E_h(X) := #{n <= X : f(n) > h} = O((log X)^C) for some fixed h, C (block amplification,
Thm A' proof), and Theorem A' shows that a threshold hypothesis allowed to fail on O((log X)^B) inputs still gives YES.
So a sufficient hypothesis may be insensitive to polylogarithmic perturbations but not to (log x)^{k(x)} deletions with
k(x) -> infinity: every hypothesis that survives such deletions (in particular every statement in (a)-(g)) fails to imply YES.
