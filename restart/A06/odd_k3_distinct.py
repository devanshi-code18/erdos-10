import random, statistics
from family_stats import analyse
random.seed(5)
adv=[2**61-1,2**64-1,2**32-1,1117175145,208730613375]
for n in adv:
    d=analyse(n,3,lo=1,distinct=True); print({q:d[q] for q in ['n','L','R37','r','pred37','ratio37','ratioQ']},flush=True)
rows=[analyse(random.randrange(2**59,2**60)|1,3,lo=1,distinct=True) for _ in range(400)]
r=sorted(d['ratio37'] for d in rows)
print("random odd 2^60, distinct, n=400: min",r[0],"p1",r[4],"median",statistics.median(r),"max",r[-1])
