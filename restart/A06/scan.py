import random, sys, json
from family_stats import analyse
random.seed(7); K=int(sys.argv[1]); bits=int(sys.argv[2]); cnt=int(sys.argv[3])
rows=[]
for i in range(cnt):
    n=random.randrange(2**(bits-1),2**bits)
    if i%2==0: n|=1
    else: n&=~1
    rows.append(analyse(n,K))
rows.sort(key=lambda d:(d['ratio37'] if d['ratio37'] is not None else 9))
json.dump(rows,open(f"scan_K{K}_b{bits}.json","w"))
import statistics
r=[d['ratio37'] for d in rows if d['ratio37'] is not None]
print("K",K,"bits",bits,"n",len(r),"min",min(r),"median",statistics.median(r),"max",max(r))
print("worst5",[(d['n'],d['R37'],d['r'],d['pred37'],d['ratio37']) for d in rows[:5]])
