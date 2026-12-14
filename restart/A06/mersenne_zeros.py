# For each L, the least z such that some L-bit prime has exactly z zero digits (z <= 3 under H_odd at n = 2^L - 1).
# Probable-prime test (Miller-Rabin, 12 fixed bases) -> CHECKED up to the stated bases; exact primality not certified.
import itertools, sys
from math import gcd
def mr(n):
    if n<2: return False
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0: return n==p
    d,s=n-1,0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
Lmax=int(sys.argv[1]); hist={0:[],1:[],2:[],3:[],'>3':[]}
for L in range(3,Lmax+1):
    n=2**L-1; found=None
    for z in range(0,4):
        for pos in itertools.combinations(range(0,L-1),z):   # zeros below the top bit
            m=sum(1<<p for p in pos)
            if (n-m)%2==0: continue
            if mr(n-m): found=z; break
        if found is not None: break
    hist[found if found is not None else '>3'].append(L)
print({k:len(v) for k,v in hist.items()}); print("need 3 zeros:",hist[3]); print("need >3:",hist['>3'])
