# Unconditional exceptional-set exponent mu(theta) via Gafni-Tao Thm 1.2 with the A(sigma) table (their Table 1),
# then R1: f(n) <= ((1-th)c' + th/2)L  if (1-th)H(c') > mu(th) - th.
from math import log2
H=lambda p: 0 if p<=0 else (1.0 if p>=0.5 else -p*log2(p)-(1-p)*log2(1-p))
T=[(0.5,0.7,lambda s:3/(2-s)),(0.7,19/25,lambda s:15/(3+5*s)),(19/25,127/167,lambda s:9/(8*s-2)),
   (127/167,13/17,lambda s:15/(13*s-3)),(13/17,17/22,lambda s:6/(5*s-1)),(17/22,41/53,lambda s:2/(9*s-6)),
   (41/53,7/9,lambda s:9/(7*s-1)),(7/9,1867/2347,lambda s:9/(8*(2*s-1))),(1867/2347,7/8,lambda s:3/(2*s)),
   (7/8,279/314,lambda s:3/(10*s-7)),(279/314,9/10,lambda s:24/(30*s-11)),(9/10,31/34,lambda s:3/(10*s-7)),
   (31/34,14/15,lambda s:11/(48*s-36)),(14/15,2841/3016,lambda s:391/(2493*s-2014)),
   (2841/3016,859/908,lambda s:22232/(163248*s-134765)),(859/908,23/24,lambda s:356/(2742*s-2279)),
   (23/24,2211487/2274732,lambda s:3/(24*s-20)),(2211487/2274732,39/40,lambda s:86152/(1447460*s-1311509)),
   (39/40,41/42,lambda s:2/(15*s-12)),(41/42,59/60,lambda s:3/(40*s-35))]
def A(s):
    if s<0.5: return 1/(1-s)
    for a,b,f in T:
        if a<=s<b or (s==b==0.5): return f(s)
    n=6
    while not (1-1/(2*n*(n-1))<=s<1-1/(2*n*(n+1))): n+=1
    return 3/(n*(1-2*(n-1)*(1-s)))
def mu(th):
    u=1-th; best=-1e9
    N=200000
    for i in range(N):
        s=0.0+i/N
        if s>=1: break
        a=A(s)
        if a>=1/u: best=max(best,u*(1-s)*a+2*s-1)
    return best
for th in [0.2,0.3,0.35,0.4,0.45,0.5,0.52,0.55]:
    m=mu(th); print(f"theta={th}: mu<={m:.4f}  (RH: {1-th:.3f})  delta=1-mu={1-m:.4f}")
best=None
for ti in range(300,567,3):
    th=ti/1000; m=mu(th)
    if m<0: cand=(th/2,th,0.0)
    else:
        need=m-th  # need (1-th)H(c') > need
        lo,hi=0.0,0.5
        for _ in range(50):
            mid=(lo+hi)/2
            if (1-th)*H(mid)>need: hi=mid
            else: lo=mid
        cand=((1-th)*hi+th/2,th,hi)
    if best is None or cand<best: best=cand
print("best unconditional R1 (zero density only):",best)
