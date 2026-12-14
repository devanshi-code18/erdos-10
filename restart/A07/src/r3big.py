import sys, gmpy2, random
from multiprocessing import Pool
def r3(n):
    L = n.bit_length(); c = 0
    for a in range(3, L):
        A = 1 << a
        for b in range(2, a):
            B = A + (1 << b)
            for cc in range(1, b):
                m = B + (1 << cc)
                if m + 3 <= n and gmpy2.is_prime(n - m): c += 1
    return n, c
rows = [int(l.split()[0]) for l in open('F5_E2_2p47_2p63.txt')]
random.seed(1)
bykb = {}
for n in rows: bykb.setdefault(n.bit_length() - 1, []).append(n)
todo = []
for k, v in sorted(bykb.items()):
    todo += v if len(v) <= 60 else random.sample(v, 60)
with Pool(48) as p:
    res = p.map(r3, todo, chunksize=4)
from collections import defaultdict
d = defaultdict(list)
for n, c in res: d[n.bit_length() - 1].append(c)
print("k sampled min_r3 median_r3")
for k in sorted(d):
    v = sorted(d[k]); print(k, len(v), v[0], v[len(v)//2])
