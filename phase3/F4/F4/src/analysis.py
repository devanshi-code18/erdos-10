#!/usr/bin/env python3
"""F4 analysis: block counts of E_2 (= counts of N needing exactly 4), structure shares, fits, model tests.
usage: analysis.py <E2 list file(s) sorted> ...  (prints markdown)"""
import sys, math, glob

A10_MODEL4 = {30: 1.127, 31: 2.12, 32: 3.632, 33: 5.184, 34: 8.136, 35: 11.97, 36: 19.61, 37: 32.83, 38: 51.66, 39: 89.24,
              40: 149.3, 41: 251.4, 42: 427.8, 43: 722.3, 44: 1256, 45: 2197, 46: 3866, 47: 7067, 48: 12300, 49: 19660, 50: 32450}
F4_MODEL4 = {47: 6987, 48: 12750, 49: 19910, 50: 31930, 51: 53140, 52: 88680}   # rerun, S = 400k per level
A07_BLIND = {46: 4042, 47: 6301}
A10_FITS_47 = {'power law (A10)': 6025, 'sqrt(log x) (A10)': 6132}

def load(paths):
    v = []
    for p in paths:
        v += [int(l) for l in open(p) if l.strip() and not l.startswith('#')]
    return sorted(set(v))

def wls_fit(xs, ys, ws):
    sw = sum(ws); mx = sum(w * x for x, w in zip(xs, ws)) / sw; my = sum(w * y for y, w in zip(ys, ws)) / sw
    b = sum(w * (x - mx) * (y - my) for x, y, w in zip(xs, ys, ws)) / sum(w * (x - mx) ** 2 for x, w in zip(xs, ws))
    return my - b * mx, b

def main():
    v = load(sys.argv[1:])
    blocks = {}
    for n in v:
        blocks.setdefault(n.bit_length() - 1, []).append(n)
    ks = sorted(blocks)
    print('| k | #E_2 in [2^k,2^(k+1)) | 255 \\| n | 257 \\| n share | 65537 \\| n | 641 \\| n | 7 \\| n share | first member |')
    print('|---|---|---|---|---|---|---|---|')
    for k in ks:
        b = blocks[k]
        print(f'| {k} | {len(b)} | {sum(n % 255 == 0 for n in b)} | {sum(n % 257 == 0 for n in b)/len(b):.4f} | '
              f'{sum(n % 65537 == 0 for n in b)} | {sum(n % 641 == 0 for n in b)} | {sum(n % 7 == 0 for n in b)/len(b):.4f} | {b[0]} |')
    print(f'\ntotal {len(v)}; all = 255 mod 510: {all(n % 510 == 255 for n in v)}')
    # fits on blocks 34..46 (Poisson weights), predictions for later blocks
    fitk = [k for k in ks if 34 <= k <= 46]
    obs = {k: len(blocks[k]) for k in ks}
    ys = [math.log(obs[k]) for k in fitk]; ws = [obs[k] for k in fitk]
    a1, b1 = wls_fit(fitk, ys, ws)
    xs2 = [math.sqrt((k + 0.5) * math.log(2)) for k in fitk]
    ys2 = [math.log(obs[k] / 2 ** (k - 1)) for k in fitk]
    a2, b2 = wls_fit(xs2, ys2, ws)
    xs3 = [math.log((k + 0.5) * math.log(2)) ** 2 for k in fitk]
    a3, b3 = wls_fit(xs3, ys2, ws)
    print('\nFits on k = 34..46 (Poisson-weighted least squares), then predictions:')
    print(f'- power law: ln count = {a1:.3f} + {b1:.4f} k  (count ~ x^{b1/math.log(2):.3f})')
    print(f'- sqrt form: ln density = {a2:.3f} + {b2:.3f} sqrt(ln x)')
    print(f'- loglog^2 form: ln density = {a3:.3f} + {b3:.3f} (ln ln x)^2')
    print('\n| k | observed | A10 model4 (zero-parameter, committed) | F4 model4 rerun | power-law fit | sqrt fit | loglog^2 fit | z (A10 model4) |')
    print('|---|---|---|---|---|---|---|---|')
    chi = {'m4': 0, 'p': 0, 's': 0, 'l': 0}
    for k in ks:
        o = obs[k]
        p1 = math.exp(a1 + b1 * k)
        p2 = 2 ** (k - 1) * math.exp(a2 + b2 * math.sqrt((k + 0.5) * math.log(2)))
        p3 = 2 ** (k - 1) * math.exp(a3 + b3 * math.log((k + 0.5) * math.log(2)) ** 2)
        m4 = A10_MODEL4.get(k)
        z = (o - m4) / math.sqrt(m4) if m4 else float('nan')
        if k >= 34:
            for key, p in (('m4', m4), ('p', p1), ('s', p2), ('l', p3)):
                if p: chi[key] += (o - p) ** 2 / p
        print(f'| {k} | {o} | {m4 if m4 else "-"} | {F4_MODEL4.get(k, "-")} | {p1:.0f} | {p2:.0f} | {p3:.0f} | {z:+.2f} |')
    print(f'\nPearson chi^2 over k = 34..{ks[-1]} ({len([k for k in ks if k >= 34])} blocks): model4 {chi["m4"]:.1f}, power {chi["p"]:.1f}, sqrt {chi["s"]:.1f}, loglog^2 {chi["l"]:.1f}')
    new = [k for k in ks if k >= 47]
    if new:
        print('Out-of-sample (k >= 47) chi^2: model4 %.1f, power %.1f, sqrt %.1f, loglog^2 %.1f' % tuple(
            sum((obs[k] - p(k)) ** 2 / p(k) for k in new) for p in (
                lambda k: A10_MODEL4[k], lambda k: math.exp(a1 + b1 * k),
                lambda k: 2 ** (k - 1) * math.exp(a2 + b2 * math.sqrt((k + 0.5) * math.log(2))),
                lambda k: 2 ** (k - 1) * math.exp(a3 + b3 * math.log((k + 0.5) * math.log(2)) ** 2))))

main()
