#!/usr/bin/env python3
"""Audit the stronger signed witnesses and their inherited certificates."""
import re
import sys
from pathlib import Path

std = {'propext', 'Classical.choice', 'Quot.sound'}
native = lambda n: f'Erdos10.Delta10.{n}._native.native_decide.ax_1_1'
cert = {native(f'headShard_{i}') for i in range(8)} | {native(f'headShard_K9_{i}') for i in range(8)}
cert |= {native(f'headShard_K7_{i}') for i in range(8)}
cert |= {native('nearQ_K7'), native('nearQ_K9'), native('nearQ_le')}
file = Path(sys.argv[1]).read_text()
rows = {k.split('.')[-1]: {s.strip() for s in v.split(',')}
        for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", file)}
headlines = ('signed_k10_uncond_09032', 'signed_k10_grh_prefix_01656', 'signed_k10_grh_window_01954')
for n in headlines:
    assert rows[n] == std, (n, rows[n])
    assert rows[n + '_cert'] == std | cert, (n, rows[n + '_cert'])
for n in ('deltaPoly_uncond10', 'deltaPoly_grhPrefix10', 'deltaPoly_grhWindow10',
          'repeatLocal_sum_le', 'repeat_minor_uncond', 'repeat_minor_grh'):
    assert rows[n] == std, (n, rows[n])
for k,v in rows.items():
    if not k.endswith('_cert'):
        assert v == std, (k,v)
print('All cap-parametric and repeat-block proofs use only the standard three axioms; each certified headline has exactly the 27 inherited checks.')
