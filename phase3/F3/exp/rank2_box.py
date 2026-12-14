# CHECK: which n admit a reducible rank-2 family n - sum_{i<=3} 2^{w_i} y^{M_i} (y in 2 variables), box: M_i in {0..3}^2, w in {0..3}^3.
import itertools, sympy as sp, multiprocessing as mp, sys
y1,y2=sp.symbols('y1 y2')
rows=[(a,b) for a in range(4) for b in range(4) if (a,b)!=(0,0)]
fams=[R for R in itertools.combinations(rows,3) if sp.Matrix(R).rank()==2]
NS=sorted(set(list(range(3,100,2))+[9,25,49,81,121,169,225,289,361]+[2**e for e in range(1,8)]+[6,10,12,18,20,24,48,96]))
def work(R):
    out=[]
    for w in itertools.product(range(4),repeat=3):
        base=-sum(2**wi*y1**r[0]*y2**r[1] for wi,r in zip(w,R))
        for n in NS:
            f=sp.Poly(n+base,y1,y2)
            fl=f.factor_list()[1]
            if len(fl)>1 or fl[0][1]>1: out.append((n,w,R))
    return out
if __name__=='__main__':
    with mp.Pool(160) as p: res=p.map(work,fams,chunksize=1)
    allr=[x for r in res for x in r]
    from collections import Counter
    c=Counter(x[0] for x in allr)
    print('families',len(fams),'n values',len(NS),'reducible cases',len(allr))
    print(sorted(c.items()))
    odd_nonsq=[x for x in allr if x[0]%2==1 and int(x[0]**.5)**2!=x[0]]
    print('odd non-square n with reducible family:',odd_nonsq[:20])
