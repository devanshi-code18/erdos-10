#!/usr/bin/env python3
"""Summarize run_A.jsonl (+ model comparison) into SUMMARY.md."""
import json, math, sys, subprocess
R = sorted((json.loads(l) for l in open('run_A.jsonl')), key=lambda r: r['L'])
Ls = [r['L'] for r in R]
missing = sorted(set(range(3, 6001)) - set(Ls))
from collections import Counter
cz = Counter(r['z'] for r in R); cw = Counter(r['w'] for r in R)
zmax = max(r['z'] for r in R); wmax = max(r['w'] for r in R)
z2 = [r['L'] for r in R if r['z'] >= 2]; w4 = [r['L'] for r in R if r['w'] >= 4]
mers = [r['L'] for r in R if r['z'] == 0]
ferm = [r['L'] for r in R if r['w'] == 2]
# residue structure of L with z>=2 / w>=4
def resid(lst, m):
    c = Counter(L % m for L in lst); tot = Counter(L % m for L in Ls)
    return {k: f"{c[k]}/{tot[k]}" for k in sorted(tot)}
# f(2^L-1) = min_m (L-m)+z(m)
z = {r['L']: r['z'] for r in R}
f_mers = {}
for L in Ls:
    f_mers[L] = min((L - m) + z[m] for m in range(max(3, L - 5), L + 1) if m in z)
cf = Counter(f_mers.values())
out = []
out.append("# Sparse-prime computation: primes with few zeros / few ones at every bit length\n")
out.append(f"Range: L = {min(Ls)}..{max(Ls)}, {len(Ls)} lengths, missing: {missing[:20]}{'...' if len(missing)>20 else ''}\n")
out.append("z(L) = min number of zeros of an L-bit prime; w(L) = min number of ones.\n")
out.append(f"- z distribution: {dict(sorted(cz.items()))}; max z = {zmax}")
out.append(f"- w distribution: {dict(sorted(cw.items()))}; max w = {wmax}")
out.append(f"- z(L)=0 (Mersenne primes 2^L-1) at L = {mers}")
out.append(f"- w(L)=2 (Fermat primes 2^(L-1)+1) at L = {ferm}")
out.append(f"- number of L with z(L) >= 2: {len(z2)} ({100*len(z2)/len(Ls):.1f}%); with w(L) >= 4: {len(w4)} ({100*len(w4)/len(Ls):.1f}%)")
out.append(f"- f(2^L - 1) = min_m (L-m)+z(m) distribution: {dict(sorted(cf.items()))}  (so f(2^L) = f(2^L-1)+1 <= {max(cf)+1})")
out.append(f"- L mod 4 among z>=2: {resid(z2,4)}")
out.append(f"- L mod 3 among w>=4: {resid(w4,3)};  L mod 4 among w>=4: {resid(w4,4)}")
out.append(f"- total 1-zero primes found: {sum(r['c1zero'] for r in R)}; total 3-one primes: {sum(r['c3one'] for r in R)}")
open('SUMMARY_core.md', 'w').write("\n".join(out) + "\n")
print("\n".join(out))
