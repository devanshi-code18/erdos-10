# Reproduces the numbers in BUDGETS.md (G2). python3 budgets_check.py
import math
def H(u):
    if u<=0 or u>=1: return 0.0
    return -u*math.log2(u)-(1-u)*math.log2(1-u)
def beta_needed(theta,E):
    M=1-theta
    if E<=0: return 0.0
    if M<=E: return None
    lo,hi=0.0,0.5
    for _ in range(200):
        mid=(lo+hi)/2
        if M*H(mid)>E: hi=mid
        else: lo=mid
    return hi*M
def cost(theta,E):
    b=beta_needed(theta,E); return None if b is None else b+theta/2
# RH window method (A04 R2): closed form and grid
cf=min(0.5-(0.5-c)/(2-H(c)) for c in [i/100000 for i in range(1,50000)])
grid=min(cost(t/10000,1-2*t/10000) for t in range(1000,5000))
print("c_RH closed form %.6f grid %.6f"%(cf,grid))
print("Jarviniemi theta=0.45,E=0.18: %.6f ; theta=0.5,E=0.07: %.6f"%(cost(0.45,0.18),cost(0.5,0.07)))
lo,hi=0.0,0.5
for _ in range(200):
    mid=(lo+hi)/2
    if H(mid)<0.5: lo=mid
    else: hi=mid
print("H2^-1(1/2) = %.8f"%lo)
# Prop N grid: GRH class-averaged poor-pair exponent 1-2th+lam*ka
def optN(lam,grid=120):
    best=(9,None)
    for i in range(1,grid):
        th=i/grid*0.6
        for j in range(0,grid):
            ka=j/grid*th*0.95
            for g in [0.0]+[k/20 for k in range(1,11)]:
                need=1-2*th+lam*ka-ka*H(g); M=1-th
                if need<=0: b=0.0
                elif M<=need: continue
                else:
                    lo,hi=0.0,0.5
                    for _ in range(60):
                        mid=(lo+hi)/2
                        if M*H(mid)>need: hi=mid
                        else: lo=mid
                    b=hi*M
                c=b+g*ka+(th-ka)/2
                if c<best[0]: best=(c,(round(th,4),round(ka,4),g))
    return best
for lam in [2,1.5,1,0.5]:
    print("Prop N, lambda=%s:"%lam, optN(lam))
# required E(theta) table
for c in [0.2368,0.23,0.22,0.20]:
    print(c,[(th, round((1-th)*H(min((c-th/2)/(1-th),0.5)),3) if c>th/2 else '-') for th in [0.25,0.3,0.35,0.39,0.42,0.45]])
