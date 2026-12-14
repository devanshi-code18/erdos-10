# Check: for even n, f(n) = min(wt(n-2), 1 + f_odd(n-1)), f_odd(m) = min over odd primes p<=m of wt(m-p).
import sys
N=1<<20
sieve=bytearray([1])*(N+1); sieve[0]=sieve[1]=0
for i in range(2,int(N**.5)+1):
    if sieve[i]: sieve[i*i::i]=bytearray(len(sieve[i*i::i]))
primes=[p for p in range(3,N+1) if sieve[p]]
wt=lambda x: bin(x).count('1')
# f_odd(m) for odd m via BFS over weight: m-2s with wt(s)<=k
import itertools
def f_odd(m):
    best=99
    for p in primes:
        if p>m: break
        w=wt(m-p)
        if w<best: best=w
        if best==0: break
    return best
def f(n):
    best=wt(n-2) if n>=2 else 99
    for p in primes:
        if p>n: break
        best=min(best,wt(n-p))
    return best
bad=0
for n in range(4,20000,2):
    if f(n)!=min(wt(n-2),1+f_odd(n-1)): bad+=1
print('even n<20000 mismatches:',bad)
for n in range(4,60,2):
    a=f(n); b=min(wt(n-2),1+f_odd(n-1))
    if a!=b: print(n,a,b,f_odd(n-1),wt(n-2))
