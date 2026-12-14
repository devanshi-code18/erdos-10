import json, sys, glob, time, subprocess, gmpy2
from math import gcd
data = {}
for f in glob.glob('prim_*.json'): data.update({int(k): v for k, v in json.load(open(f)).items()})
fails = sorted(int(x) for x in sys.argv[1:])
out = {}
try: out = {int(k): v for k, v in json.load(open('fdb.json')).items()}
except Exception: pass
for d in fails:
    if d in out: continue
    r = subprocess.run(['curl', '-s', '-m', '60', 'https://factordb.com/api?query=2%%5E%d-1' % d], capture_output=True, text=True).stdout
    j = json.loads(r)
    facs = [(int(p), int(e)) for p, e in j['factors']]
    v = data[d]; m = int(v['m'])
    fs = []
    for p, e in facs:
        while m % p == 0: m //= p; fs.append(p)
    ok = (m == 1) and all(gmpy2.is_prime(p) for p in fs) and j['status'] == 'FF'
    out[d] = {'es': v['es'], 'm': v['m'], 'fs': [str(x) for x in sorted(fs)], 'status': j['status'], 'ok': ok}
    print(d, j['status'], ok, [len(str(x)) for x in sorted(fs)], flush=True)
    json.dump(out, open('fdb.json', 'w'))
    time.sleep(1)
