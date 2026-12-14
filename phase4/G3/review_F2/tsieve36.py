# tsieve.py — independent second code (numpy). python3 tsieve.py lo hi out
# Sieve odd numbers in [lo,hi) by trial-marking with primes <= 65536 (numpy slicing), add prime 2 if in range.
# Accumulate per (bitlen, popcount): count and sum of log p (float64 via math.fsum over per-chunk bincount partials).
import sys, numpy as np, math
lo,hi,out=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
def small_primes(n):
    s=np.ones(n+1,bool); s[:2]=False
    for i in range(2,int(n**0.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
SP=small_primes(262144)
SPo=SP[1:]  # odd primes
cnt=np.zeros(40*40,np.int64); parts=[[] for _ in range(40*40)]
CH=1<<23  # odd numbers per chunk
start=lo|1
x0=start
while x0<hi:
    n=min(CH,(hi-x0+1)//2)   # odd numbers x0, x0+2, ..., x0+2(n-1) < hi
    if n<=0: break
    a=np.ones(n,bool)
    xend=x0+2*(n-1)
    for p in SPo:
        p=int(p)
        if p*p>xend: break
        # first odd multiple of p >= max(x0, p*p)
        m=max(p*p,((x0+p-1)//p)*p)
        if m%2==0: m+=p
        if m>xend: continue
        a[(m-x0)//2::p]=False
    if x0==1: a[0]=False  # 1 is not prime
    idx=np.nonzero(a)[0]
    v=(x0+2*idx.astype(np.int64))
    # primes <= 65536 were marked composite at p itself? No: marking starts at p*p, so small primes survive. ok.
    bl=np.frexp(v.astype(np.float64))[1].astype(np.int64)
    k=np.bitwise_count(v.astype(np.uint64)).astype(np.int64)
    key=bl*40+k
    cnt+=np.bincount(key,minlength=1600)
    w=np.bincount(key,weights=np.log(v.astype(np.float64)),minlength=1600)
    for j in np.nonzero(w)[0]: parts[j].append(w[j])
    x0+=2*n
if lo<=2<hi:
    j=2*40+1; cnt[j]+=1; parts[j].append(math.log(2))
with open(out,'w') as f:
    for j in range(1600):
        if cnt[j]: f.write(f"{j//40} {j%40} {cnt[j]} {math.fsum(parts[j]):.17g}\n")
