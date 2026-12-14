# Fermat-engine Poisson model for odd n in [2^{L-1},2^L) in E_2. n = 0 mod 2^D-1 (D=2^j), not 0 mod F_j.
import math
def pred(L,D):
    j=int(math.log2(D)); boost=1.0
    for r in range(j): boost*=(2**(2**r)+1)/(2**(2**r))
    surv=(L-1)+sum(max(0,L-1-t*D) for t in range(1,L))
    lam=surv*2*boost/((L-0.5)*math.log(2))
    dens=1/(2*(2**D-1))*(1-1/(2**D+1))   # odd, divisible by W, not by F_j
    return 2**(L-1)*dens*math.exp(-lam)
obs={31:(1,0),32:(6,0),33:(4,2),34:(4,0),35:(6,0),36:(None,None)}
for L in range(28,41):
    print(L, " D=8: %.2f  D=16: %.2f  D=32: %.3f"%(pred(L,8),pred(L,16),pred(L,32)), "observed(D16,D8only):",obs.get(L))
