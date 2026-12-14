# Required exceptional-set exponent delta(theta) for R1 to give f(n) <= c L:
# delta >= (1-theta)(1-H(c')), c'=(c-theta/2)/(1-theta).  RH gives delta=theta.
from math import log2
H=lambda p: 0 if p<=0 else (1.0 if p>=0.5 else -p*log2(p)-(1-p)*log2(1-p))
for c in [0.258,0.25,0.245,0.24,0.23685]:
    rows=[]
    for i in range(1,1000):
        th=i/1000
        if th/2>=c: break
        cp=(c-th/2)/(1-th); d=(1-th)*(1-H(cp)); rows.append((d/th,th,d,cp))
    r=min(rows); print(f"c={c}: best theta={r[1]:.3f}, need delta={r[2]:.4f} = {r[0]:.3f} x RH-strength (c'={r[3]:.4f})")
