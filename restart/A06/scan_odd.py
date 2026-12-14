import random, sys, json, statistics
from family_stats import analyse
random.seed(11); bits=int(sys.argv[1]); cnt=int(sys.argv[2])
rows=[analyse(random.randrange(2**(bits-1),2**bits)|1,3,lo=1) for _ in range(cnt)]
rows.sort(key=lambda d:d['ratio37'])
json.dump(rows,open(f"scan_odd_K3_b{bits}.json","w"))
r=[d['ratio37'] for d in rows]
print("odd K3 lo1 bits",bits,"n",len(r),"min",r[0],"p1",r[len(r)//100],"median",statistics.median(r),"max",r[-1],"min pred",min(d['pred37'] for d in rows))
print("worst3",[(d['n'],d['R37'],d['r'],d['pred37'],d['ratio37']) for d in rows[:3]])
