import cypari2, sys, json, time
from math import gcd
pari = cypari2.Pari(); pari.allocatemem(2*10**9)
def primes_of(n): return [int(p) for p in pari.factor(n)[0]]
out = {}
lo, hi, tl = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for d in range(lo, hi+1):
    es = [d//p for p in primes_of(d)]
    N = 2**d - 1; P = 1
    for e in es: P *= 2**e - 1
    m = N // gcd(N, P)
    t0 = time.time()
    try:
        f = pari('alarm(%d, factor(%d))' % (tl, m))
        fs = []
        for p, e in zip(f[0], f[1]): fs += [int(p)] * int(e)
        ok = True
    except BaseException as ex:
        fs = None; ok = False
    out[d] = {'es': es, 'm': str(m), 'fs': [str(x) for x in fs] if fs else None, 'sec': round(time.time()-t0, 1)}
    json.dump(out, open('prim_%d_%d.json' % (lo, hi), 'w'))
    print(d, len(str(m)), 'OK' if ok else 'FAIL', out[d]['sec'], [len(x) for x in out[d]['fs']] if fs else '', flush=True)
json.dump(out, open('prim_%d_%d.json' % (lo, hi), 'w'))
