# Monte Carlo check: for g = s' - s with s, s' independent from the block family t^a w (deg w < r, w(0) != 0),
# the average of the truncated singular series S_{<=z}(g) should be close to q/(q-1).
import random, galois, math
def run(q,n,r,z,N=3000,seed=1):
    GF=galois.GF(q); random.seed(seed)
    # irreducibles of degree <= z
    irr=[]
    for d in range(1,z+1):
        for P in galois.irreducible_polys(q,d): irr.append(P)
    C=1.0
    for P in irr: C*=1-1/(q**P.degree-1)**2
    M=n-r; tot=0.0; cnt=0
    def samp():
        a=random.randint(1,M); w=[random.randrange(1,q)]+[random.randrange(q) for _ in range(r-1)]  # w0 != 0
        coeffs=[0]*(a+r)
        for i,c in enumerate(w): coeffs[a+i]=c
        return galois.Poly(coeffs[::-1],field=GF)
    for _ in range(N):
        s,sp=samp(),samp()
        g=sp-s
        if g==0: continue
        val=C
        for P in irr:
            if g % P == 0: val*=(q**P.degree-1)/(q**P.degree-2)
        tot+=val; cnt+=1
    return tot/cnt
for q,n,r,z in [(5,30,1,3),(5,30,2,3),(7,30,2,3),(11,30,2,2),(13,40,3,2)]:
    m=run(q,n,r,z)
    print(q,n,r,z,"avg S_<=z =",round(m,4)," q/(q-1) =",round(q/(q-1),4)," ratio-1 =",round(m/(q/(q-1))-1,4),flush=True)
