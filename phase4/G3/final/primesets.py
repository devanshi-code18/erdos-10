# primesets.py — generate prime sets.
# python3 primesets.py all Y out ; mersenne T out ; fried Y m out ; union f1 f2 out
import sys, math
from sympy import primerange, factorint, n_order
from math import lcm
kind=sys.argv[1]
def save(ps,out):
    ps=sorted(set(int(p) for p in ps if p%2==1 and p>2))
    open(out,'w').write('\n'.join(map(str,ps))+'\n')
    print(out, len(ps), 'primes, bits %.1f'%sum(math.log2(p) for p in ps))
if kind=='all':
    Y=int(sys.argv[2]); save(primerange(3,Y+1),sys.argv[3])
elif kind=='mersenne':
    T=int(sys.argv[2]); save(factorint(2**T-1).keys(),sys.argv[3])
elif kind=='fried':
    Y=int(sys.argv[2]); m=int(sys.argv[3]); L=1
    for i in range(1,m+1): L=lcm(L,i)
    save([q for q in primerange(3,Y+1) if L % n_order(2,q)==0],sys.argv[4])
elif kind=='union':
    a=open(sys.argv[2]).read().split(); b=open(sys.argv[3]).read().split(); save([int(x) for x in a+b],sys.argv[4])
