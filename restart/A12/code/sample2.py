import gmpy2, random, math, collections
random.seed(2)
def dist(L,D,trials):
    W=2**D-1; Fj=2**D+1; C=collections.Counter()
    for _ in range(trials):
        while True:
            n=random.randrange(2**(L-1),2**L)//W*W
            if n%2==1 and n%Fj!=0: break
        S=[1<<c for c in range(1,L) if (1<<c)<n]
        S+=[(1<<a)+(1<<(a+t*D)) for t in range(1,L) for a in range(1,L) if a+t*D<=L-1]
        C[sum(1 for s in S if s<n and gmpy2.is_prime(n-s))]+=1
    return C
for L,D in ((33,8),(35,8),(33,16),(35,16)):
    C=dist(L,D,6000); T=sum(C.values()); lam=sum(k*v for k,v in C.items())/T
    var=sum((k-lam)**2*v for k,v in C.items())/T
    print(L,D,"mean %.2f var %.2f"%(lam,var), " P(k<=j) emp/poisson:", [("%.4f/%.4f"%(sum(C[i] for i in range(j+1))/T, sum(math.exp(-lam)*lam**i/math.factorial(i) for i in range(j+1)))) for j in range(4)])
