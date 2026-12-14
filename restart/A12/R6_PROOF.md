# R6: the Fermat engine cannot reach budget 3 (standalone proof)

Notation. For an odd prime q let d(q) = ord_q(2) and H_q = <2> in F_q^*. A prime q is *Fermat-type* if d(q) is a power of 2;
equivalently q | F_r = 2^{2^r}+1 with d(q) = 2^{r+1} (if 2^{2^{r+1}} = 1 and 2^{2^r} != 1 mod q then 2^{2^r} = -1 mod q).
For L >= 1 let Q_L = {Fermat-type q : d(q) <= L}. For an integer n put
   Bad_L(n) = #{(a,b,c) in [0,L)^3 : q | n - 2^a - 2^b - 2^c for some q in Q_L}.

Theorem. For every L >= 16 and every integer n, Bad_L(n) <= 0.73 L^3. For 16 <= L <= 4096 the constant is 0.7031, and
for L = 2^m (m >= 12) it is 0.6634 + o(1).
(Contrast, R1: for n = 2^{2^v} - 1 and L = 2^v, every 2-shift n - 2^a - 2^b, a < b < L, is divisible by a prime of Q_L.)

Proof.
Step 1 (union bound and periodicity). Bad_L(n) <= sum_{q in Q_L} N_q(L, n mod q), where
N_q(L, rho) = #{(a,b,c) in [0,L)^3 : 2^a+2^b+2^c = rho mod q}. Since 2^a mod q depends only on a mod d (d = d(q)), with
w_x = #{a in [0,L) : a = x mod d} we have N_q(L, rho) = sum_{x,y,z mod d} w_x w_y w_z [2^x+2^y+2^z = rho mod q].
Hence N_q(L, rho) <= max_rho' N_q(L, rho') =: N_q^*(L). Also, as w_x <= ceil(L/d),
   N_q^*(L) <= ceil(L/d)^3 * N_q,  N_q := max_rho #{(x,y,z) in (Z/d)^3 : 2^x+2^y+2^z = rho}.          (1)
Step 2 (bound for N_q). Write r(s) = #{(h1,h2) in H^2 : h1 + h2 = s}. Since d is even, -1 in H, so r(0) = d. Then
N_q = max_rho sum_{h3 in H} r(rho - h3) <= d + (d-1) M_q, M_q := max_{s != 0} r(s).                       (2)
Step 3 (primes with d <= 4096). These are the prime factors of F_0..F_11, whose complete factorizations are known
(F_5..F_11: 641*6700417; 274177*67280421310721; 59649589127497217*5704689200685129054721; 1238926361552897*P62;
2424833*P49*P99; 45592577*6487031809*P40*P252; 319489*974849*P21*P22*P564). code/kappa3.py checks that each listed factor
is a BPSW probable prime and that the product is F_r. For d <= 128, code/boxB.py computes N_q^*(L) exactly from the weights w_x
for every L in [16, 4096]; for d >= 256 it uses (1) with (2), M_q computed exactly from all d^2 pair sums (M_q = 4 except
q = 2424833 (6), 319489 (82), 974849 (39)). Result: sum_{q in Q_L} N_q^*(L) <= 0.70304 L^3 for all 16 <= L <= 4096,
maximum at L = 17. An independent pure-Python count (code/verify_r6.py) reproduces 0.7030 at L = 17 and 0.6586, 0.6632,
0.6693 at L = 24, 40, 70.
Step 4 (primes with d >= 8192, needed only for L > 4096). Fix r >= 12, d = 2^{r+1}; every q | F_r has q = 1 mod 2^{r+2},
q = 2dk + 1. Garcia-Voloch (1988; statement as in Mattarei, arXiv math/0511339): for p prime, a != 0, m | p-1 and
(m - 1/2)^4 >= p - 1, #{(x,y) : x^m + y^m = a} <= 4 m^{4/3}(p-1)^{2/3}. With m = (q-1)/d = 2k this says
r(s) <= 4 d^{2/3} for every s != 0 whenever (2k - 1/2)^4 >= 2dk, which holds if k >= d^{1/3}/2 + 1
(put t = d^{1/3}; (t+1)^4 > t^4 + 2t^3 = 2t^3(t/2+1)). Primes with k < d^{1/3}/2 + 1: at most d^{1/3}/2 + 1 of them, and
M_q <= d trivially. Primes with k >= d^{1/3}/2+1: each exceeds d^{4/3}, their product divides F_r < 2^{2^r+1}, so there are
at most (2^r+1)/((4/3)(r+1)) of them. By (2), sum_{q | F_r} N_q/d^3 <= T(r) := (d^{1/3}/2+1)(1+d)/d^2
+ ((2^r+1)/((4/3)(r+1)))(1+4d^{2/3})/d^2, and sum_{r>=12} T(r) = 0.026.
Step 5 (all L > 4096). By (1), sum_q N_q^*(L)/L^3 <= sum_{d(q) <= L} (ceil(L/d) d/L)^3 N_q/d^3. Each factor
(ceil(L/d)d/L)^3 is largest just above a multiple of d; the total is largest at L = 2^m + 1, where it is
<= sum_{r<=11} (exact terms) + sum_{i>=0} ((2^i+1)/2^i)^3 T(m-1-i) (code/tail.py: <= 0.7281 over all L > 4096,
-> 0.6634 as m -> infinity along L = 2^m). QED.

Remarks for the referee.
- Only the union bound is used: overlaps between primes are ignored, so the true worst case is smaller (an actual engine
  n = 0 mod 65535 loses ~45% of its 3-shifts to F_0..F_4).
- Exponent ranges: for odd n with odd p the shifts are even, i.e. exponents in [1, L); the same bound holds (shift by 1).
- Distinct unordered triples: the killed fraction is <= 0.73 L^3 / (L(L-1)(L-2)).
- Primes of order > L are excluded on purpose: each kills at most L^2 box triples (c is determined mod d > L by (a, b)) but
  without periodic structure; they are not part of the engine. The theorem does not bound their joint effect.
- Extending the class to orders 3*2^j gives union bound 0.9915 up to d = 384 (code/class3.py): no conclusion.
