#!/usr/bin/env python3
"""summarize.py: per-chunk and per-block comparison of G1 and G2 production runs.
Reads /tmp/f4/prod/{g1,g2,g2r}_LO_HI.{txt,log}; prints chunk table, block table and writes merged lists."""
import glob, re, os, sys, hashlib

PI = {47: 4461632979717, 48: 8731188863470, 49: 17094432576778, 50: 33483379603407}  # pi(2^k), literature values
D = '/tmp/f4/prod'

def parse(code):
    out = {}
    for f in glob.glob(f'{D}/{code}_*_*.log'):
        t = open(f).read()
        if 'exceptions=' not in t: continue
        g = lambda k: re.search(k + r'=(\d+)', t).group(1)
        lo, hi = int(g('LO')), int(g('HI'))
        lst = [int(l) for l in open(f[:-4] + '.txt') if l.strip()]
        out[(lo, hi)] = dict(ex=int(g('exceptions')), primes=int(g('primes')), list=lst,
                             unres=int(re.search(r'(?:survivors|unresolved)_after_window=(\d+)', t).group(1)),
                             time=float(re.search(r'time=([\d.]+)', t).group(1)))
    return out

g1 = parse('g1'); g2 = parse('g2'); g2.update(parse('g2r'))
both = sorted(set(g1) & set(g2))
bad = [c for c in both if g1[c]['list'] != g2[c]['list'] or g1[c]['primes'] != g2[c]['primes'] or g1[c]['unres'] != g2[c]['unres']]
print(f'chunks: G1 {len(g1)}, G2 {len(g2)}, both {len(both)}, disagreements {len(bad)} {bad[:3]}')
blocks = {}
for (lo, hi), r in g1.items():
    k = lo.bit_length() - 1
    b = blocks.setdefault(k, dict(chunks=0, chk2=0, ex=0, primes=0, list=[], t1=0, t2=0))
    b['chunks'] += 1; b['ex'] += r['ex']; b['primes'] += r['primes']; b['list'] += r['list']; b['t1'] += r['time']
    if (lo, hi) in g2: b['chk2'] += 1; b['t2'] += g2[(lo, hi)]['time']
print('| k | chunks G1 / both codes (of 2^(k-44)) | #E_2 | primes in block | pi check | G1 s | G2 s |')
print('|---|---|---|---|---|---|---|')
for k in sorted(blocks):
    b = blocks[k]; need = 2 ** (k - 44)
    pic = ''
    if b['chunks'] == need and k in PI and k + 1 in PI: pic = 'OK' if b['primes'] == PI[k + 1] - PI[k] else f'MISMATCH ({PI[k+1]-PI[k]})'
    print(f"| {k} | {b['chunks']} / {b['chk2']} of {need} | {b['ex']} | {b['primes']} | {pic} | {b['t1']:.0f} | {b['t2']:.0f} |")
    if b['chunks'] == need and b['chk2'] == need:
        l = sorted(b['list'])
        open(f'{D}/E2_k{k}.txt', 'w').write(''.join(f'{n}\n' for n in l))
        print(f"  block {k} complete in both codes; sha256(newline-joined) = {hashlib.sha256(chr(10).join(map(str, l)).encode()).hexdigest()}")
