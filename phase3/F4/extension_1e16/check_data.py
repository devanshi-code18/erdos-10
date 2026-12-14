#!/usr/bin/env python3
"""Check the released exact-four list, shard coverage, counts, and overlap."""
from bisect import bisect_right
from collections import Counter
import csv
import gzip
from pathlib import Path
import re

from run_shard import F, H, SHARDS, bounds

DATA = Path(__file__).resolve().parent / 'data'


def verify():
    with gzip.open(DATA/'exactly-four.txt.gz', 'rt', encoding='ascii') as f:
        targets = [int(line) for line in f]
    assert targets == sorted(set(targets)) and len(targets) == 175_127
    assert all(F < n <= H and n % 2 == 0 for n in targets)
    with (DATA/'shards.csv').open(newline='', encoding='ascii') as f:
        table = list(csv.DictReader(f))
    assert [int(r['shard']) for r in table] == list(range(SHARDS))
    engines = Counter()
    for i, row in enumerate(table):
        lo, hi = bounds(i)
        assert (int(row['lo_exclusive']), int(row['hi_inclusive'])) == (lo, hi)
        count = bisect_right(targets, hi) - bisect_right(targets, lo)
        assert int(row['exactly_four']) == count and int(row['at_least_five']) == 0
        for k in ('certificate_sha256', 'archived_gzip_sha256'):
            assert re.fullmatch(r'[0-9a-f]{64}', row[k])
        engines[row['engine']] += 1
    assert engines == {'cpu': 416, 'cuda': 68}
    with gzip.open(DATA/'historical-overlap-odd.txt.gz', 'rt', encoding='ascii') as f:
        prior = [int(line) for line in f]
    assert prior == sorted(set(prior)) and len(prior) == 9_291
    assert all(2**50 < n < F and n % 2 == 1 for n in prior)
    overlap = bisect_right(targets, 2**51)
    assert overlap == 22_437 and len(prior) + overlap == 31_728
    print(f'{SHARDS} shards; {len(targets):,} distinct targets; overlap {len(prior)+overlap:,}')


if __name__ == '__main__':
    verify()
