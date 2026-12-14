# Gafni-Tao Theorem 1.3 (general bound, mu_2 only) with the ANTEDB A(sigma) table of 2505.24017 Table 1.
# mu(theta) <= sup over sigma with A(sigma) >= 1/(1-theta) of (1-theta)(1-sigma)A(sigma)+2sigma-1, and >= 1-theta part for sigma<=1/2.
from fractions import Fraction as F
T=[(lambda s:3/(2-s),0.5,0.7),(lambda s:15/(3+5*s),0.7,0.76),(lambda s:9/(8*s-2),0.76,127/167),(lambda s:15/(13*s-3),127/167,13/17),
(lambda s:6/(5*s-1),13/17,17/22),(lambda s:2/(9*s-6),17/22,41/53),(lambda s:9/(7*s-1),41/53,7/9),(lambda s:9/(8*(2*s-1)),7/9,1867/2347),
(lambda s:3/(2*s),1867/2347,0.875),(lambda s:3/(10*s-7),0.875,279/314),(lambda s:24/(30*s-11),279/314,0.9),(lambda s:3/(10*s-7),0.9,31/34),
(lambda s:11/(48*s-36),31/34,14/15),(lambda s:391/(2493*s-2014),14/15,2841/3016),(lambda s:22232/(163248*s-134765),2841/3016,859/908),
(lambda s:356/(2742*s-2279),859/908,23/24),(lambda s:3/(24*s-20),23/24,2211487/2274732),(lambda s:86152/(1447460*s-1311509),2211487/2274732,0.975),
(lambda s:2/(15*s-12),0.975,41/42),(lambda s:3/(40*s-35),41/42,59/60)]
def A(s):
    if s<=0.5: return 1/(1-s)
    for f,a,b in T:
        if a<=s<b: return f(s)
    n=6
    while True:
        a=1-1/(2*n*(n-1)); b=1-1/(2*n*(n+1))
        if a<=s<b: return 3/(n*(1-2*(n-1)*(1-s)))
        n+=1
        if n>3000: return 0.0
def mu(th,N=200000):
    thr=1/(1-th); best=-1e9
    for i in range(N):
        s=i/N
        if s>=0.9995: break
        if A(s)>=thr-1e-12:
            best=max(best,(1-th)*(1-s)*A(s)+2*s-1)
    return best
if __name__=='__main__':
    import B
    for th in [0.14,0.16,0.2,0.25,0.3,0.35,0.4,0.45,0.5,0.55,0.566]:
        m=mu(th); print(f"theta={th:.3f}  mu<= {m:.4f}  gamma=mu-theta={m-th:.4f}  coef(D)={B.coef(th,max(0,m-th)) if m-th<1-th else float('nan'):.4f}")
