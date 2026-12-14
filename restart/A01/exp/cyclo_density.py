# Algebraic (cyclotomic) zero-residue coverage of k-sets {0<u1<...} :
#   covered iff exists d with 1 + sum zeta_d^{u_i} = 0.
# k=3: claim covered iff 3 | (u/g + v/g), g = gcd(u,v)  => density 1/4.
# k=4: claim covered iff some perfect matching of {0,u,v,w} has equal 2-adic valuations of differences.
# Brute-force check of the claims against direct evaluation for small exponents, then densities.
import cmath, math, itertools, random
def vanishes(exps, dmax):
    for d in range(1, dmax+1):
        z = sum(cmath.exp(2j*math.pi*(e % d)/d) for e in exps)
        if abs(z) < 1e-9: return True
    return False
def v2(x): return (x & -x).bit_length()-1
def claim3(u,v):
    g=math.gcd(u,v); return (u//g + v//g) % 3 == 0
def claim4(u,v,w):
    s=[0,u,v,w]
    for (a,b),(c,e) in [((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]:
        if v2(s[b]-s[a])==v2(s[e]-s[c]): return True
    return False
N=24
bad=0
for u,v in itertools.combinations(range(1,N),2):
    # any vanishing d must divide 3*gcd stuff; d up to 3*N suffices for k=3
    if vanishes([0,u,v],3*N)!=claim3(u,v): bad+=1
print('k=3 claim mismatches:',bad)
N=14; bad=0
for u,v,w in itertools.combinations(range(1,N),3):
    if vanishes([0,u,v,w],2*N)!=claim4(u,v,w): bad+=1; print('mismatch',u,v,w)
print('k=4 claim mismatches:',bad)
random.seed(1)
M=10**6; T=200000
c3=sum(claim3(*sorted(random.sample(range(1,M),2))) for _ in range(T))/T
c4=sum(claim4(*sorted(random.sample(range(1,M),3))) for _ in range(T))/T
print('density c3 ~',c3,' c4 ~',c4)
