# For L=2^v: k(2^L-1)<=2 iff some 2^L-1-2^c (0<=c<L) is prime (Fermat lemma).
# Search: v-classes for which primes q (ord_q(2)=d | D, d not a power of 2) cover all c mod D.
import sys, math
def divisors(n):
    ds=[1]
    for p,e in factor(n).items():
        ds=[x*p**i for x in ds for i in range(e+1)]
    return sorted(ds)
def factor(n):
    f={};p=2
    while p*p<=n:
        while n%p==0: f[p]=f.get(p,0)+1; n//=p
        p+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
def isprime(n):
    if n<2: return False
    for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%p==0: return n==p
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
        x=pow(a,d,n)
        if x in(1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def ordp(q):  # order of 2 mod prime q
    m=q-1
    for p in factor(m):
        while m%p==0 and pow(2,m//p,q)==1: m//=p
    return m
def primes_of_order(d,B):
    out=[]
    k=1
    while k*d+1<=B:
        q=k*d+1
        if isprime(q) and pow(2,d,q)==1 and ordp(q)==d: out.append(q)
        k+=1
    return out
def run(D,B,vmax=None):
    ds=[d for d in divisors(D) if d>2 and (d & (d-1))!=0]
    Q=[]
    for d in ds:
        for q in primes_of_order(d,B): Q.append((q,d))
    # period in v
    T=1
    for q,d in Q:
        u=d
        while u%2==0: u//=2
        T=T*ordp_comp(u)//math.gcd(T,ordp_comp(u))
    best=(0,None)
    s=max((d & -d).bit_length() for q,d in Q)+2
    res=[]
    for v in range(s, s+T):
        cov=bytearray(D)
        for q,d in Q:
            x=pow(2,v,d)
            nq=(pow(2,x,q)-1)%q
            # discrete log
            t=1
            for e in range(d):
                if t==nq:
                    for c in range(e,D,d): cov[c]=1
                    break
                t=t*2%q
        f=sum(cov)/D
        res.append((f,v))
    res.sort(reverse=True)
    return len(Q),T,res[:3]
def ordp_comp(u):
    if u==1: return 1
    m=1;t=2%u
    while t!=1: t=t*2%u; m+=1
    return m
if __name__=="__main__":
    D=int(sys.argv[1]);B=int(sys.argv[2])
    print(D,B,run(D,B))
