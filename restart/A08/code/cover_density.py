from sympy import divisors, totient, n_order, factorint
for m in [12,24,36,48,60,72]:
    L=2**m-1
    tot=0
    for e in divisors(L):
        if e==1: continue
        tot+= totient(e)/(n_order(2,e)*e)
    print(m, factorint(L), float(tot), len(divisors(L)))
