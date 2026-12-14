import sys, math, cmath, collections
from decimal import Decimal, getcontext
getcontext().prec=40
def load(fn):
    T=collections.defaultdict(lambda:[0,Decimal(0)])
    for l in open(fn):
        b,k,c,s=l.split(); T[(int(b),int(k))][0]+=int(c); T[(int(b),int(k))][1]+=Decimal(s)
    return T
T=load(sys.argv[1])
def Sk(L):
    S=collections.defaultdict(lambda:Decimal(0))
    for (b,k),(c,s) in T.items():
        if b<=L: S[k]+=s
    return S
qs=[0.30,0.35,0.40,0.42,0.44,0.45,0.46677,0.48,0.50,0.52,0.53323,0.55,0.56,0.58,0.60,0.65,0.70,0.75]
Ls=[26,28,30,32,34,36]
SK={L:Sk(L) for L in Ls}
print("ratio R(L,q) = sum_{p<2^L} log p z^{s2(p)} / ((2z/(1+z))(1+z)^L), z=q/(1-q); entries 1e4*(R-1)")
print("q      "+"".join(f"L={L:<9d}" for L in Ls))
for q in qs:
    z=Decimal(q)/(1-Decimal(q)); row=[]
    for L in Ls:
        num=sum(s*(z**k) for k,s in SK[L].items()); den=2*z/(1+z)*(1+z)**L
        row.append(float(num/den)-1)
    print(f"{q:.5f} "+"".join(f"{1e4*r:+9.2f} " for r in row))
# complex tilts
print("\ncomplex z = rho e^{i phi}, phi = C/sqrt(L): |R-1|*1e4")
for q in [0.40,0.46677,0.5,0.53323,0.60]:
    rho=q/(1-q)
    for C in [1,2,4]:
        row=[]
        for L in Ls:
            z=rho*cmath.exp(1j*C/math.sqrt(L))
            num=sum(float(s)*(z**k) for k,s in SK[L].items()); den=2*z/(1+z)*(1+z)**L
            row.append(abs(num/den-1))
        print(f"q={q:.5f} C={C} "+"".join(f"{1e4*r:9.2f} " for r in row))
