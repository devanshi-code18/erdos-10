# Model expectation of #{a in [1,L-1] : 2^L - 2^a - 1 prime} for L = 2^s, model M(Q): Q = odd primes <= 1000 plus
# extra_primes.txt; p(t) = 2 C_Q / ln t if t is coprime to Q.
import math, sympy
Q = list(sympy.primerange(3, 1001)) + [int(x) for x in open('extra_primes.txt')]
C = 1.0
for q in Q: C /= (1 - 1/q)
obs = {8:5, 16:3, 32:8, 64:3, 128:5, 256:2, 512:6, 1024:9, 2048:3}
tot_m = tot_o = 0
for s in range(3, 12):
    L = 1 << s
    lam = 0.0
    for a in range(1, L):
        rough = all(((pow(2, L, q) - pow(2, a, q) - 1) % q) != 0 for q in Q)
        if rough:
            t_ln = math.log(2) * L + math.log1p(-2.0**(a - L) - 2.0**(-L))
            lam += min(1.0, 2*C/t_ln)
    tot_m += lam; tot_o += obs[L]
    print(L, f"model {lam:.2f}", "observed", obs[L])
print(f"total model {tot_m:.1f} observed {tot_o}; model P(no prime) per s ~ exp(-{tot_m/9:.2f}) = {math.exp(-tot_m/9):.4f}")
