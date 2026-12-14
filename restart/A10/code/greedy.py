# greedy.py: worst-case local classes for odd n at budget k (model M(y)).
# For odd n in [2^L, 2^{L+1}) the candidates are even m with s_2(m) <= k (exponents 1..L-1).
# A residue choice r_q (n mod q) kills candidate m when m ≡ r_q (mod q). Local density
#   sigma = (#survivors/#cands) * prod_{q in Q} (1-1/q)^{-1}.
# Model count from the class: 2^{L-1} * prod_{q in Q} q^{-1} * exp(-c_L sigma),
#   c_L = sum_m 2/ln(n-m) ~ #cands * 2/(L ln 2).
# Greedy: primes in increasing order; for each q pick the residue maximizing kills; include q only if
# it raises J = -sum ln q - c_L sigma. Then coordinate-descent passes.
import numpy as np, itertools, math, sys

def primes(y):
    s = bytearray([1])*(y+1); s[0]=s[1]=0
    for i in range(2,int(y**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [p for p in range(3,y+1) if s[p]]

def cands(L,k):
    out=[0]
    for j in range(1,k+1):
        for c in itertools.combinations(range(1,L),j): out.append(sum(1<<a for a in c))
    return np.array(out,dtype=object)

def run(L,k,y,passes=3,verbose=True):
    ms=cands(L,k); M=len(ms)
    cL=M*2/(L*math.log(2))
    P=primes(y)
    res={q:np.array([int(m)%q for m in ms],dtype=np.int64) for q in P}
    alive=np.ones(M,bool); chosen={}
    def J(alive,chosen):
        f=alive.mean()*math.prod(1/(1-1/q) for q in chosen)
        return -sum(math.log(q) for q in chosen)-cL*f, f
    for it in range(passes):
        for q in P:
            # recompute alive without q
            a=np.ones(M,bool)
            for p,r in chosen.items():
                if p!=q: a&=(res[p]!=r)
            base=dict(chosen); base.pop(q,None)
            j0,_=J(a,base)
            cnt=np.bincount(res[q][a],minlength=q)
            r=int(np.argmax(cnt))
            a2=a&(res[q]!=r); b2=dict(base); b2[q]=r
            j1,_=J(a2,b2)
            if j1>j0: chosen=b2; alive=a2
            else: chosen=base; alive=a
    j,f=J(alive,chosen)
    exp_count=2**(L-1)*math.exp(j)
    if verbose:
        print(f"L={L} k={k} y={y} cands={M} c_L={cL:.1f} |Q|={len(chosen)} sigma={f:.4f} "
              f"log2(prod q)={sum(math.log2(q) for q in chosen):.1f} J={j:.2f} model_count_class={exp_count:.3g}")
        print("  Q:", sorted(chosen.items())[:40])
    return chosen,f,j

if __name__=="__main__":
    L=int(sys.argv[1]); k=int(sys.argv[2]); y=int(sys.argv[3])
    run(L,k,y)
