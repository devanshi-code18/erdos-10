# Independent code (numpy, vectorized): profinite local density D_z^{(k)} for odd n; optional forced class n≡0 mod `force`.
import numpy as np, sys
k=int(sys.argv[1]); z=int(sys.argv[2]); NN=int(sys.argv[3]); S=int(sys.argv[4]); force=int(sys.argv[5]); seed=int(sys.argv[6])
rng=np.random.default_rng(seed)
ps=[p for p in range(3,z+1) if all(p%d for d in range(2,int(p**.5)+1))]
def order(p):
    x,o=2,1
    while x!=1: x=2*x%p; o+=1
    return o
V=np.prod([1-1/p for p in ps])
res=np.empty(NN)
A=rng.integers(1,2**62,size=(S,k),dtype=np.int64)   # common exponent samples reused across n (fine for marginals)
pre=[]
for p in ps:
    o=order(p); tab=np.array([pow(2,a,p) for a in range(o)])
    pre.append((p,(tab[A%o].sum(axis=1))%p))
for t in range(NN):
    alive=np.ones(S,bool)
    for p,sm in pre:
        r=0 if force%p==0 else rng.integers(p)
        alive&= sm!=r
    res[t]=alive.mean()/V
res.sort()
q=lambda f: res[int(f*NN)]
print(f"k={k} z={z} force={force} N={NN} S={S} mean={res.mean():.4f} min={res[0]:.4f} q001={q(.001):.4f} q01={q(.01):.4f} q05={q(.05):.4f} q10={q(.1):.4f} med={q(.5):.4f}")
