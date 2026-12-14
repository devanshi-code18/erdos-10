# Bound B(L) for L > 4096 using exact rho for F_0..F_11 factors (kappa3.out) and, for r >= 12, the cited
# Garcia-Voloch bound #{x+y=s in H} <= 4 d^{2/3} (q > d^{4/3}+1) and the trivial bound otherwise.
import math
rows=[]
for line in open('kappa3.out'):
    p=line.split()
    if len(p)>=4 and p[0].isdigit(): rows.append((int(p[1]),float(p[3])))
def T(r):
    d=2**(r+1)
    small=(d**(1/3)/2+1)*(1+d)/d**2            # primes q <= d^{4/3}+1, q = 1 mod 2d: at most d^{1/3}/2+1 of them
    big=(2**r/((4/3)*(r+1)))*(1+4*d**(2/3))/d**2 # remaining prime factors of F_r: each >= d^{4/3}, product <= F_r
    return small+big
def B(L):
    s=sum(rho*(math.ceil(L/d)*d/L)**3 for d,rho in rows if d<=L)
    r=12
    while 2**(r+1)<=L:
        d=2**(r+1); s+=T(r)*(math.ceil(L/d)*d/L)**3; r+=1
    return s
cands=set()
for m in range(12,80):
    for e in range(-3,4): cands.add(2**m+e)
for L in range(4097,70000,7): cands.add(L)
cands=[L for L in cands if L>4096]
w=max(cands,key=B); print("max B(L) over sampled L>4096:",w,B(w))
print("tail sum T(r), r>=12:",sum(T(r) for r in range(12,200)))
