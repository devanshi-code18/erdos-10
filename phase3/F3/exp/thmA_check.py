# Check Theorem A numerically: n - sum 2^{w_i} y^{m_i} irreducible over Q for rank-3 (k=3) and rank-2 (k=2) exponent matrices,
# and find reducible rank-2 families for k=3 (expect only special n: squares, powers of two).
import random, sympy as sp
y1,y2,y3=sp.symbols('y1 y2 y3')
random.seed(1)
def F(n,w,M,ys):
    e=n
    for wi,row in zip(w,M):
        mono=1
        for c,yv in zip(row,ys): mono*=yv**c
        e-=2**wi*mono
    return sp.expand(e)
bad=0
for t in range(300):
    while True:
        M=[[random.randint(0,3) for _ in range(3)] for _ in range(3)]
        if sp.Matrix(M).rank()==3: break
    w=[random.randint(0,4) for _ in range(3)]
    n=random.choice([random.randint(2,10**6), random.randint(2,1000)**2, 2**random.randint(1,20), 3*2**random.randint(1,10)])
    f=F(n,w,M,(y1,y2,y3))
    fl=sp.factor_list(f)[1]
    if len(fl)>1 or fl[0][1]>1: bad+=1; print('REDUCIBLE rank3',n,w,M,fl)
print('rank-3 trials 300, reducible:',bad)
# rank-2, k=3: enumerate small exponent rows in Z^2 and n in special/random sets
red=[]
rows=[(a,b) for a in range(0,3) for b in range(0,3) if (a,b)!=(0,0)]
import itertools
for R in itertools.combinations(rows,3):
    if sp.Matrix(R).rank()<2: continue
    for w in itertools.product(range(3),repeat=3):
        for n in [7,9,12,16,25,36,48,100,97,1001,2**10,3*2**5]:
            f=F(n,w,R,(y1,y2))
            fl=sp.factor_list(f)[1]
            if len(fl)>1 or fl[0][1]>1: red.append((n,w,R))
print('rank-2 reducible cases (n,w,rows):',len(red))
from collections import Counter
print(Counter(r[0] for r in red))
for r in red[:12]: print(r, sp.factor(F(r[0],r[1],r[2],(y1,y2))))
