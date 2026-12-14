# Compile the dyadic table from A and B outputs (runs/A_E2_*.txt, runs/B_E2_*.txt).
# Usage: python3 make_table.py X > TABLE.md   (X = 2^K, upper end of the checked range)
import sys, glob, math, hashlib
from collections import Counter

def load(pattern):
    S = set()
    for f in glob.glob(pattern):
        for line in open(f):
            if line.strip() and not line.startswith('#'):
                S.add(int(line.split()[0]))
    return S

def s2(x): return bin(x).count('1')

X = int(sys.argv[1]); K = X.bit_length() - 1
A = {n for n in load('runs/A_E2_*.txt') if n < X}
B = {n for n in load('runs/B_E2_*.txt') if n < X}
bodd = {}
for f in glob.glob('runs/A_E2_*.txt'):
    for line in open(f):
        t = line.split()
        if len(t) >= 2: bodd[int(t[0])] = int(t[1])
print(f"# E_2 and budget-4 table, n < 2^{K}\n")
import re
ivs = []
for f in glob.glob('runs/B_E2_*.log'):
    for line in open(f):
        mm = re.match(r"# B LO=(\d+) HI=(\d+)", line)
        if mm: ivs.append((int(mm.group(1)), int(mm.group(2))))
ivs.sort(); hiB = 0
for lo, hi in ivs:
    if lo <= max(hiB, 2): hiB = max(hiB, hi)
print(f"A: {len(A)} members below 2^{K}. B completed runs cover [0, {hiB}) = [0, 2^{math.log2(hiB) if hiB else 0:.2f})")
Ac = {n for n in A if n < hiB}; Bc = {n for n in B if n < hiB}
print(f"A and B identical on [3, {hiB}): {Ac == Bc} ({len(Ac)} members)")
h = hashlib.sha256("\n".join(map(str, sorted(A))).encode()).hexdigest()
print(f"sha256(sorted A list, newline-joined) = {h}\n")
print("| k | #E_2 in [2^k,2^(k+1)) | b°=3 | b°>=4 | #N needing exactly 4 in [2^k,2^(k+1)) | #N needing >=5 | first E_2 member |")
print("|---|---|---|---|---|---|---|")
rows = sorted(A)
for k in range(1, K):
    lo, hi = 1 << k, 1 << (k + 1)
    e = [n for n in rows if lo <= n < hi]
    need4 = [n + 1 for n in rows if lo <= n + 1 < hi and n + 1 <= X and min(1 + bodd[n], s2(n - 1)) == 4] + \
            [n for n in rows if lo <= n < hi and min(bodd[n], s2(n - 2)) == 4]
    need5 = [n + 1 for n in rows if lo <= n + 1 < hi and min(1 + bodd[n], s2(n - 1)) >= 5] + \
            [n for n in rows if lo <= n < hi and min(bodd[n], s2(n - 2)) >= 5]
    if e or need4:
        print(f"| {k} | {len(e)} | {sum(bodd[n]==3 for n in e)} | {sum(bodd[n]>=4 for n in e)} | {len(need4)} | {len(need5)} | {e[0] if e else '-'} |")
print(f"\nTotal: E_2 = {len(rows)}; b° distribution {dict(Counter(bodd[n] for n in rows))}")
print(f"All E_2 members = 255 mod 510: {all(n % 510 == 255 for n in rows)}; fraction with 257 | n: {sum(n % 257 == 0 for n in rows)/len(rows):.4f}")
print(f"min s_2(n-1) over E_2: {min(s2(n-1) for n in rows)}  (so every n+1 needs exactly 1 + b°(n))")
