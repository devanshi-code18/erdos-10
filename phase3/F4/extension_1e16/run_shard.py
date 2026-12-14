#!/usr/bin/env python3
"""Reproduce one shard; keep backend logs, candidates, and checked certificates."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
F = 1_495_335_813_775_360
H = 10**16
WIDTH, SEG = 1 << 44, 1 << 28
SHARDS = (H - F + WIDTH - 1) // WIDTH


def bounds(i):
    if not 0 <= i < SHARDS:
        raise ValueError('shard outside the manifest')
    return F + WIDTH*i, min(F + WIDTH*(i+1), H)


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def run(engine, lo, hi, output, threads, device):
    output.mkdir(parents=True, exist_ok=False)
    env = {k: v for k, v in os.environ.items() if not k.startswith(('FWD_', 'G1_'))}
    env.pop('G1PROF', None)
    if engine == 'cpu':
        k, end = 23, hi
        cmd = ['fwd_fast', str(lo), str(end), '2', str(k), str(threads), '23', '4']
    else:
        k, end = 24, (hi + SEG-1)//SEG*SEG
        cmd = ['g1', str(lo), str(end), str(k), str(device)]
    raw, log = output / 'search.raw', output / 'search.log'
    with raw.open('w') as out, log.open('w') as err:
        subprocess.run([str(ROOT / 'bin' / cmd[0]), *cmd[1:]], stdout=out, stderr=err,
                       env=env, check=True)
    prefix = '# LO=' if engine == 'cpu' else '# G1 '
    terminal = [line for line in log.read_text().splitlines() if line.startswith(prefix)]
    require(len(terminal) == 1, 'missing unique terminal search summary')
    stat = {a: int(b) for a, b in re.findall(r'(\w+)=(\d+)', terminal[0])}
    require((stat['LO'], stat['HI'], stat['K'], stat['shifts']) == (lo, end, k, 1 + k*(k-1)//2),
            'wrong search interval or shift parameters')
    fields = [line.split() for line in raw.read_text().splitlines()]
    require(all(len(x) == (3 if engine == 'cpu' else 1) for x in fields), 'malformed search output')
    require(engine != 'cpu' or all(int(x[1]) == 3 for x in fields), 'unexpected higher odd budget')
    full = [int(x[0]) for x in fields]
    require(full == sorted(set(full)) and len(full) == stat['exceptions']
            and all(lo <= n < end and n % 2 for n in full), 'bad search rows or terminal count')
    rows = [n for n in full if n < hi]
    cand, cert = output / 'candidates.txt', output / 'cert.txt'
    cand.write_text(''.join(f'{n}\n' for n in rows), encoding='ascii')
    with cand.open('r') as inp, cert.open('w') as out, (output/'post.log').open('w') as err:
        subprocess.run([str(ROOT/'bin'/'post')], stdin=inp, stdout=out, stderr=err,
                       env=dict(env, OMP_NUM_THREADS='2'), check=True)
    data = cert.read_bytes()
    heads = [tuple(map(int, line.split(b'|', 1)[0].split())) for line in data.splitlines()]
    require([x[0] for x in heads] == rows, 'certificate/candidate mismatch')
    with cert.open('r') as inp, (output/'check.log').open('w') as out:
        # The supplied checker fails closed if any odd budget is not three.
        subprocess.run([sys.executable, str(ROOT/'src'/'check_cert.py')], stdin=inp, stdout=out,
                       stderr=subprocess.STDOUT, check=True)
    targets = [n+1 for n, b, _, _, _, s1, _ in heads if min(1+b, s1) == 4]
    (output/'exactly-four.txt').write_text(''.join(f'{n}\n' for n in targets), encoding='ascii')
    with (output/'cert.txt.gz').open('wb') as f, gzip.GzipFile(filename='', fileobj=f, mode='wb', mtime=0) as gz:
        gz.write(data)
    out = dict(lo_exclusive=lo, hi_inclusive=hi, engine=engine, exactly_four=len(targets), at_least_five=0,
               certificate_sha256=hashlib.sha256(data).hexdigest())
    (output/'result.json').write_text(json.dumps(out, indent=2)+'\n', encoding='ascii')
    return out, rows, targets


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    selected = ap.add_mutually_exclusive_group(required=True)
    selected.add_argument('--shard', type=int)
    selected.add_argument('--probe', action='store_true', help='reproduce one known positive on either backend')
    ap.add_argument('--engine', choices=['cpu', 'cuda'], required=True)
    ap.add_argument('--out', type=Path, required=True, help='new directory, not reused on failure')
    ap.add_argument('--threads', type=int, default=4)
    ap.add_argument('--device', type=int, default=0)
    args = ap.parse_args()
    require(args.threads >= 1 and args.device >= 0, 'invalid thread count or device')
    lo, hi = (1_495_327_223_840_768, 1_495_331_518_808_064) if args.probe else bounds(args.shard)
    result, candidates, targets = run(args.engine, lo, hi, args.out, args.threads, args.device)
    if args.probe:
        require(candidates == [1_495_329_566_565_465] and targets == [1_495_329_566_565_466],
                'known-positive probe mismatch')
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
