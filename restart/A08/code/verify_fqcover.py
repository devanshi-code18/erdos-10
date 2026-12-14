# Independent check of an F_q[t] covering file: for every pair (c0,c) in F_q^* x F_q^* and every
# a in [0, L), some listed Q satisfies rho_Q + c0 + c*(t^a mod Q) == 0 in F_q[t]/Q.
# Arithmetic: plain coefficient lists mod q (no field library).
import sys, re
q=int(sys.argv[1]); fn=sys.argv[2]; L=int(sys.argv[3])
def parse_poly(s):
    s=s.replace(' ','').replace('-','+-')
    co={}
    for term in s.split('+'):
        if not term: continue
        mm=re.fullmatch(r'(-?\d*)(x(\^(\d+))?)?',term)
        c=mm.group(1); 
        c=1 if c in ('','+') else (-1 if c=='-' else int(c))
        deg=0 if mm.group(2) is None else (1 if mm.group(4) is None else int(mm.group(4)))
        co[deg]=(co.get(deg,0)+c)%q
    d=max(co); return [co.get(i,0) for i in range(d+1)]  # low..high
rows=[]
for ln in open(fn):
    Qs=re.search(r"Q=(.*) e=",ln).group(1); rho=int(re.search(r"rho=(\d+)",ln).group(1))
    Q=parse_poly(Qs); d=len(Q)-1; assert Q[d]==1
    r=[(rho//q**i)%q for i in range(d)]
    rows.append((Q,d,r))
def mul_t(v,Q,d):
    top=v[d-1]; w=[0]+v[:d-1]
    return [(w[i]-top*Q[i])%q for i in range(d)]
pairs=[(c0,c) for c0 in range(1,q) for c in range(1,q)]
covered={p:[False]*L for p in pairs}
for Q,d,r in rows:
    v=[1]+[0]*(d-1)   # t^0 mod Q
    for a in range(L):
        for (c0,c) in pairs:
            w=[(r[i]+c*v[i]+(c0 if i==0 else 0))%q for i in range(d)]
            if not any(w): covered[(c0,c)][a]=True
        v=mul_t(v,Q,d)
    # sanity: t^L == 1 mod Q
    assert v==[1]+[0]*(d-1), "t^L != 1 mod Q"
bad=sum(1 for p in pairs for a in range(L) if not covered[p][a])
print("q",q,"primes",len(rows),"total degree",sum(d for _,d,_ in rows),"uncovered (pair,a) cells:",bad)
