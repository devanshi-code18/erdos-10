# min uncovered for head (primes < QMAX with order | L, exact B&B) minus tail capacity (primes >= QMAX with order | L, exact M3)
import sys, subprocess
from collections import Counter
from sympy import n_order
L=int(sys.argv[1]); QMAX=int(sys.argv[2]); ps=[int(x) for x in sys.argv[3:]]
head=[p for p in ps if p<QMAX]; tail=[p for p in ps if p>=QMAX]
def M3(q):
    d=n_order(2,q); G=[pow(2,i,q) for i in range(d)]
    P2=Counter((x+y)%q for x in G for y in G); best=0
    for r in set((a+z)%q for a in P2 for z in G):
        best=max(best,sum(P2.get((r-z)%q,0) for z in G))
    return best/d**3
tcap=sum(M3(q) for q in tail)
out=subprocess.run(['python3','head_bb.py',str(L)]+[str(p) for p in head],capture_output=True,text=True).stdout.strip()
frac=float(out.split('fraction=')[1].split()[0])
print(out); print(f"tail={tail} tail_capacity={tcap:.5f}  => min uncovered >= {frac-tcap:.5f}")
