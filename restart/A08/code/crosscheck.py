# Independent brute-force cross-check of covering radii (pure Python + galois irreducibility).
import itertools, sys, galois
def radius(q,n):
    GF=galois.GF(q)
    irr=set()
    for coeffs in itertools.product(range(q),repeat=n):
        P=galois.Poly([1]+list(coeffs),field=GF)
        if P.is_irreducible(): irr.add(coeffs)
    best=0; hist={}
    for f in itertools.product(range(q),repeat=n):
        d=0
        while True:
            found=False
            for pos in itertools.combinations(range(n),d):
                for vals in itertools.product(range(1,q),repeat=d):
                    g=list(f)
                    for p_,v in zip(pos,vals): g[p_]=(g[p_]+v)%q
                    if tuple(g) in irr: found=True; break
                if found: break
            if found: break
            d+=1
        hist[d]=hist.get(d,0)+1; best=max(best,d)
    return len(irr),hist,best
for q,n in [(2,8),(2,10),(2,12),(3,6),(3,7),(5,4)]:
    print(q,n,radius(q,n),flush=True)
