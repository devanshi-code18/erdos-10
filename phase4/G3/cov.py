# cov.py — independent Python/numpy implementation (second code).
# python3 cov.py K H primes.txt mode sweeps seed [resid_in]
# mode 0 random, mode 1 coordinate ascent, mode 2 evaluate given residues. Same element set: K-subsets of [0,H).
import sys, itertools, numpy as np, math
K=int(sys.argv[1]); H=int(sys.argv[2]); P=[int(x) for x in open(sys.argv[3]).read().split()]
mode=int(sys.argv[4]); sweeps=int(sys.argv[5]); seed=int(sys.argv[6])
A=np.fromiter(itertools.chain.from_iterable(itertools.combinations(range(H),K)),dtype=np.int16).reshape(-1,K)
N=A.shape[0]
def resid(q):
    pw=np.array([pow(2,a,q) for a in range(H)],dtype=np.int64)
    s=np.zeros(N,dtype=np.int64)
    for j in range(K): s+=pw[A[:,j]]
    return s%q
rng=np.random.default_rng(seed)
if mode==2: beta=[int(x) for x in open(sys.argv[7]).read().split()]
else: beta=[int(rng.integers(q)) for q in P]
cnt=np.zeros(N,dtype=np.int32)
R={}
store = N*len(P)*8 < 3e9
for i,q in enumerate(P):
    r=resid(q)
    if store: R[q]=r
    cnt+=(r==beta[i])
unc0=int((cnt==0).sum())
if mode==1:
    for s in range(sweeps):
        for i,q in enumerate(P):
            r=R[q] if store else resid(q)
            cnt-=(r==beta[i])
            free=r[cnt==0]
            if q < 2**26:
                h=np.bincount(free,minlength=q); b=int(h.argmax())
            else:
                if len(free)==0: b=0
                else:
                    u,c=np.unique(free,return_counts=True); b=int(u[c.argmax()])
            beta[i]=b; cnt+=(r==b)
        print(f"sweep {s} uncovered {int((cnt==0).sum())}",file=sys.stderr)
    open('resid_py.out','w').write('\n'.join(map(str,beta))+'\n')
unc=int((cnt==0).sum()); bits=sum(math.log2(q) for q in P)
print(f"[py] K={K} H={H} np={len(P)} bits={bits:.1f} ({bits/H:.2f}H) N={N} uncovered_start={unc0} ({unc0/N:.5f}) uncovered_final={unc} ({unc/N:.5f})")
