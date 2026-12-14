# Delta_K = sum_{e>1 odd squarefree} c_e sum_{supp xi = e} |phi_e(xi)|^{2K},  c_e = prod (q-1)^{-2},
# phi_e = Fourier transform of the uniform law on <2> mod e (complete model).
# Var(D_inf^{(K)}) = Delta_K;  P(D_inf = 0) <= Delta_K/(1+Delta_K).
# Lower bound: single primes q <= QMAX (exact), plus pairs q1<q2 from a small set (exact). All terms >= 0.
import numpy as np, math, sys, itertools
QMAX=int(sys.argv[1]); PAIRMAX=int(sys.argv[2]); Ks=[2,3,4,5,6,8]
def primes_upto(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return [int(p) for p in np.nonzero(s)[0] if p>2]
def order(q):
    o=1; x=2%q
    while x!=1: x=x*2%q; o+=1
    return o
def coll(e,K):
    # returns e*Pr(e | s-s') with s,s' K-fold sums of uniform elements of <2> mod e: = e * sum_r mu^{*K}(r)^2 via FFT
    T=1; x=2%e
    pts=[1]
    while x!=1: pts.append(x); x=x*2%e
    mu=np.zeros(e); 
    for p in pts: mu[p]+=1.0/len(pts)
    F=np.fft.fft(mu)
    return {K: float(np.sum(np.abs(F)**(2*K))) for K in Ks}   # = e * sum_r mu^{*K}(r)^2 (Parseval) = sum_xi |phi|^{2K}
P=primes_upto(QMAX)
single={K:0.0 for K in Ks}; S1={}
for q in P:
    c=coll(q,max(Ks)) if False else coll(q,0) if False else None
    S=coll(q,None) if False else None
    F=coll(q,0) if False else None
    res=coll(q,1) if False else None
    r=coll(q,Ks[0]) if False else None
    vals=coll(q,0) if False else None
    v=coll(q,1) if False else None
    d=coll(q,1)
    S1[q]=d
    for K in Ks: single[K]+=(d[K]-1.0)/(q-1)**2
print("single primes q<=%d:"%QMAX, {K:round(v,6) for K,v in single.items()},flush=True)
pair={K:0.0 for K in Ks}
PP=[q for q in P if q<=PAIRMAX]
for q1,q2 in itertools.combinations(PP,2):
    e=q1*q2
    if e>3*10**5: continue
    d=coll(e,1)
    for K in Ks:
        supp=d[K]-S1[q1][K]-S1[q2][K]+1.0
        pair[K]+=supp/((q1-1)**2*(q2-1)**2)
print("pairs (q1q2<=3e5, q<=%d):"%PAIRMAX,{K:round(v,6) for K,v in pair.items()},flush=True)
for K in Ks:
    D=single[K]+pair[K]
    print("K=%d  Delta_K >= %.6f   bound P(D=0)<= Delta/(1+Delta) ~ %.6f (lower estimate of Delta)"%(K,D,D/(1+D)))
