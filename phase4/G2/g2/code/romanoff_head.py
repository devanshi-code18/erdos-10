# S(Y) = sum_{e>1 squarefree, all primes tail} w(e)/lcm_{q|e} t_q,  w(q)=1/(q-2), t_q = ord_q(2^M), M=lcm(1..Y), tail: t_q>1.
# Computed for primes q <= B and lcm t <= T via Mobius: F = G * mu, G(t) = prod_{t_q | t}(1+w(q)).
import math, sys
import numpy as np
B=int(sys.argv[1]); T=int(sys.argv[2])
def primes_upto(n):
    s=np.ones(n+1,dtype=bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
P=[int(p) for p in primes_upto(B) if p>2]
spf=np.zeros(B+1,dtype=np.int64)
for p in primes_upto(int(B**0.5)+1):
    p=int(p); m=spf[p::p]; spf[p::p]=np.where(m==0,p,m)
def factor(n):
    f=set()
    while n>1:
        p=int(spf[n]) if spf[n]>0 else n
        f.add(p)
        while n%p==0: n//=p
    return f
ords={}
for q in P:
    o=q-1
    for p in factor(q-1):
        while o%p==0 and pow(2,o//p,q)==1: o//=p
    ords[q]=o
mu=np.ones(T+1,dtype=np.int64); isp=np.ones(T+1,dtype=bool); isp[:2]=False
for p in range(2,T+1):
    if isp[p]:
        isp[2*p::p]=False
        mu[p::p]*=-1
        mu[p*p::p*p]=0
for Y in [int(a) for a in sys.argv[3:]]:
    M=1
    for k in range(1,Y+1): M=M*k//math.gcd(M,k)
    logG=np.zeros(T+1)
    single=0.0; ntail=0; big=0
    for q in P:
        tq=ords[q]//math.gcd(ords[q],M)
        if tq==1: continue
        ntail+=1
        w=1.0/(q-2)
        single+=w/tq
        if tq<=T: logG[tq::tq]+=math.log1p(w)
        else: big+=w/tq
    G=np.exp(logG)
    F=np.zeros(T+1)
    for d in range(1,T+1):
        if mu[d]!=0: F[d::d]+=mu[d]*G[1:T//d+1]
    S=sum(F[t]/t for t in range(2,T+1))
    print("Y=%d M~e^%.1f tail primes<=B: %d  single-prime sum=%.5f  S_T(all e, lcm<=T)=%.5f  (single part with t>T: %.2e)"%(Y,math.log(M),ntail,single,S,big),flush=True)
