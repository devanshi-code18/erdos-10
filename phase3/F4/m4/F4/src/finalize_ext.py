#!/usr/bin/env python3
"""finalize_ext.py: verify the extension chunks past 2^50 + 2^46 (G1 vs G2, or G1 vs A07 fwd), certificates, frontier."""
import glob, re, os, subprocess, hashlib
D = '/tmp/f4/prod'; C = 1 << 44; S = (1 << 50) + (1 << 46)
def log(f):
    if not os.path.exists(f): return None
    t = open(f).read()
    if 'exceptions=' not in t: return None
    g = lambda k: int(re.search(k + r'=(\d+)', t).group(1))
    return dict(ex=g('exceptions'), unres=int(re.search(r'(?:survivors|unresolved)_after_window=(\d+)', t).group(1)),
                primes=(g('primes') if 'primes=' in t else None))
rows = []; members = []; k = 0
while True:
    a = S + k * C; b = a + C
    g1 = log(f'{D}/g1x_{a}_{b}.log'); g2 = log(f'{D}/g2x_{a}_{b}.log'); fw = log(f'/tmp/f4/a07fwd/fwdx_{a}_{b}.log')
    if not g1: break
    l1 = [int(x) for x in open(f'{D}/g1x_{a}_{b}.txt') if x.strip()]
    second = None
    if g2:
        l2 = [int(x) for x in open(f'{D}/g2x_{a}_{b}.txt') if x.strip()]
        ok = l1 == l2 and g1['primes'] == g2['primes'] and g1['unres'] == g2['unres']; second = 'G2'
    elif fw:
        lf = sorted(int(x.split()[0]) for x in open(f'/tmp/f4/a07fwd/fwdx_{a}_{b}.txt') if x.strip())
        ok = sorted(l1) == lf; second = 'A07 fwd (code A)'
    else:
        break
    if not ok: rows.append((k, a, len(l1), second, 'DISAGREE')); break
    rows.append((k, a, len(l1), second, 'agree', g1['primes'])); members += l1; k += 1
front = S + k * C
members.sort()
open(f'{D}/E2_ext.txt', 'w').write(''.join(f'{n}\n' for n in members))
cert = subprocess.run(['/tmp/f4/post/post'], input=''.join(f'{n}\n' for n in members), capture_output=True, text=True).stdout
open(f'{D}/cert_ext.txt', 'w').write(cert)
chk = subprocess.run(['python3', '/tmp/f4/post/check_cert.py'], input=cert, capture_output=True, text=True).stdout.strip()
b3 = sum(1 for l in cert.splitlines() if l.split()[1] == '3')
out = ['# Extension chunks past 2^50 + 2^46 (each 2^44), both codes', '| k | LO | members | second code | result | primes (G1) |', '|---|---|---|---|---|---|']
out += [f'| {r[0]} | {r[1]} | {r[2]} | {r[3]} | {r[4]} | {r[5] if len(r) > 5 else ""} |' for r in rows]
out += ['', f'members in [2^50 + 2^46, frontier): {len(members)}; b° = 3 for {b3}; checker: {chk}',
        f'non-255 members: {sum(1 for n in members if n % 255)}',
        f'CHECKED frontier = {front} = 2^50 + {(front - (1 << 50)) // C} * 2^44',
        f'sha256(newline-joined) = {hashlib.sha256(chr(10).join(map(str, members)).encode()).hexdigest()}']
open(f'{D}/ext_table.md', 'w').write('\n'.join(out) + '\n'); print('\n'.join(out))
