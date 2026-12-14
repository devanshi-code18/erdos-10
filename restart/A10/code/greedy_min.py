# Adversarial search (upper bound on the minimum) for the finite-L three-power local density:
# sigma_L(n) = (#{1<=a<b<c<=L-1 : n - 2^a-2^b-2^c coprime to Q}/C(L-1,3)) / prod_{q in Q}(1-1/q),
# over residue vectors (n mod q)_q, Q = odd primes <= Y. Coordinate descent from greedy start; several restarts.
import numpy as np, itertools, math, sys, random
L=int(sys.argv[1]); Y=int(sys.argv[2]); R=int(sys.argv[3]) if len(sys.argv)>3 else 3
P=[p for p in range(3,Y+1) if all(p%d for d in range(2,int(p**0.5)+1))]
T=np.array(list(itertools.combinations(range(1,L),3)))
res={q: (pow2:=np.array([pow(2,int(a),q) for a in range(L)]))[T].sum(1)%q for q in P}
norm=math.prod(1/(1-1/q) for q in P)
best=None
for rep in range(R):
    order=P[:]; random.shuffle(order) if rep else None
    choice={}
    alive=np.ones(len(T),bool)
    for q in order:  # greedy: residue killing most alive
        cnt=np.bincount(res[q][alive],minlength=q); r=int(np.argmax(cnt)); choice[q]=r; alive&=(res[q]!=r)
    for it in range(3):  # coordinate descent
        for q in order:
            a=np.ones(len(T),bool)
            for p,r in choice.items():
                if p!=q: a&=(res[p]!=r)
            cnt=np.bincount(res[q][a],minlength=q); choice[q]=int(np.argmax(cnt))
    alive=np.ones(len(T),bool)
    for p,r in choice.items(): alive&=(res[p]!=r)
    sig=alive.mean()*norm
    if best is None or sig<best: best=sig
    print(f"restart {rep}: sigma_L = {sig:.4f}", flush=True)
print(f"L={L} Y={Y} |Q|={len(P)}: adversarial minimum found sigma_L = {best:.4f}")
