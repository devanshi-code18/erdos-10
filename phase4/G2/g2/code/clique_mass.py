# For T = lcm(1..m): primes q <= Q with ord_q(2) | T (i.e. 2^T = 1 mod q), dense (ord >= q^{1/10}).
# Report sum log q (vs log T) and sum 1/q over those q > some cutoff.
import math, sys
def primes_upto(n):
    s=bytearray([1])*(n+1); s[0]=s[1]=0
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,n+1) if s[i]]
Q=int(sys.argv[1]) if len(sys.argv)>1 else 10**7
P=primes_upto(Q)
def order(q):
    # multiplicative order of 2 mod q
    n=q-1; o=n
    f=n; fac=[]
    d=2
    while d*d<=f:
        if f%d==0:
            fac.append(d)
            while f%d==0: f//=d
        d+=1
    if f>1: fac.append(f)
    for p in fac:
        while o%p==0 and pow(2,o//p,q)==1: o//=p
    return o
for m in [12,16,20,24,30]:
    T=1
    for k in range(1,m+1): T=T*k//math.gcd(T,k)
    S=[q for q in P if pow(2,T,q)==1]
    dense=[q for q in S if order(q)**10>=q]
    logsum=sum(math.log(q) for q in dense)
    mass_all=sum(1/q for q in dense)
    mass_big=sum(1/q for q in dense if q>m)
    print("m=%d logT=%.1f  #q<=Q: %d  dense %d  sum log q=%.1f (=%.1f logT)  mass(all)=%.4f mass(q>m)=%.4f"%(m,math.log(T),len(S),len(dense),logsum,logsum/math.log(T),mass_all,mass_big),flush=True)
