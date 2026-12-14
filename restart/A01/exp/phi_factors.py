# prime factors of Phi_d(2) for d <= D (sympy), with per-number timeout
import sys, signal, json
from sympy import cyclotomic_poly, factorint, Symbol
D=int(sys.argv[1]); out={}
x=Symbol('x')
class TO(Exception): pass
def h(s,f): raise TO()
signal.signal(signal.SIGALRM,h)
for d in range(1,D+1):
    v=int(cyclotomic_poly(d,x).subs(x,2))
    signal.alarm(60)
    try:
        f=factorint(v); out[d]=[int(p) for p in f]
    except TO:
        out[d]=None
    signal.alarm(0)
    print(d, out[d] if out[d] is None or len(str(out[d]))<200 else '...', flush=True)
json.dump(out,open(f'phi_factors_{D}.json','w'))
