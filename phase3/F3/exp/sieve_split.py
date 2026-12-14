# Can a linear sieve to z = H^{lev/s} plus upper-sieve union bound for primes in (z, H] close?
# condition: integral_{lev/s}^{1} F((lev-u)/(lev/s)) du/u < f(s)  (all primes up to H used, worst case)
import math, numpy as np
eg=math.exp(0.5772156649)
h=1e-4; S=np.arange(0,14,h); sF=np.zeros_like(S); sf=np.zeros_like(S)
sF[S<=3]=2*eg
for i in range(len(S)):
    s=S[i]
    if s>3: j=int(round((s-1)/h)); sF[i]=sF[i-1]+h*sf[j]/S[j]
    if s>2: j=int(round((s-1)/h)); sf[i]=sf[i-1]+h*sF[j]/S[j]
F=lambda x: sF[int(round(x/h))]/x
f=lambda x: sf[int(round(x/h))]/x
print('check F(2),f(3),f(4),F(4):',F(2),f(3),f(4),F(4), 'exp: 2e^g/2=',eg, '2e^g ln2/3=',2*eg*math.log(2)/3)
for lev in [2.5,2.2,2.0,1.9,1.8,1.7,1.6]:
    best=None
    for s in np.arange(2.05,10,0.05):
        a=lev/s
        if a>=1: continue
        us=np.linspace(a,1,4001); vals=np.array([F((lev-u)/a)/u for u in us])
        I=float(np.sum((vals[1:]+vals[:-1])/2*np.diff(us)))
        m=f(s)-I
        if best is None or m>best[0]: best=(round(m,4),round(s,2),round(f(s),4),round(I,4))
    print('level H^%.2f'%lev,'best (margin,s,f(s),tailint):',best)
