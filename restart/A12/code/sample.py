import gmpy2, random, math
random.seed(1)
def stats(L,D,trials=3000):
    W=2**D-1; Fj=2**D+1
    tot=0; zero=0; surv=None
    for _ in range(trials):
        while True:
            n=random.randrange(2**(L-1),2**L)//W*W
            if n%2==1 and n%Fj!=0: break
        S=[1<<c for c in range(1,L) if (1<<c)<n]
        S+=[(1<<a)+(1<<(a+t*D)) for t in range(1,L) for a in range(1,L) if a+t*D<=L-1]
        S=[s for s in S if s<n]; surv=len(S)
        k=sum(1 for s in S if gmpy2.is_prime(n-s))
        tot+=k; zero+=(k==0)
    lam=tot/trials
    return surv, lam, zero/trials, math.exp(-lam)
for D in (8,16):
    print(D, stats(33,D))
