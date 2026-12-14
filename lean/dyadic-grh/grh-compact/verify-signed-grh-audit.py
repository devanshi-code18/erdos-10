#!/usr/bin/env python3
"""Check exactly the standard axioms and inherited numerical checks."""
import re
import sys
from pathlib import Path

s = Path(sys.argv[1]).read_text()
rows = {name.split('.')[-1]: {x.strip() for x in deps.split(',')}
        for name, deps in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]", s)}
std = {'propext', 'Classical.choice', 'Quot.sound'}
native = lambda name: f'Erdos10.Delta10.{name}._native.native_decide.ax_1_1'
nine = {native(f'headShard_K9_{i}') for i in range(8)} | {native('nearQ_K9')}
ten = {native(f'headShard_{i}') for i in range(8)} | {native('nearQ_le')}
expected = {n: std for n in ('signedAdditiveGRH_grhLean', 'primeAdditiveEstimate_of_grh',
             'minorSup_of_primeAdditive', 'singularSeries_partial', 'principal_of_modelError',
             'circleInputs_grhLean', 'signed_k10_window', 'signed_k10_prefix')}
expected.update(signed_delta9=std | nine, signed_delta10=std | ten,
                signed_k10_window_cert=std | nine | ten, signed_k10_prefix_cert=std | nine | ten)
assert rows == expected, (rows, expected)
for layout, sieve in [('window', 'SelbergWindowInput'), ('prefix', 'JohnstonTrudgianProp2')]:
    name = f'Erdos10.Explicit.SignedGRH.signed_k10_{layout}_cert'
    match = re.search(rf'^{re.escape(name)}\s+(.*?)(?:^\S|\Z)', s, re.M | re.S)
    assert match, name
    signature = match.group(1)
    binders, result = signature.split(' :\n', 1)
    assert 'Aone ≤' in binders and 'a1cap' in binders and 'LiLiuProp52' in binders and sieve in binders
    assert set(re.findall(r'\((\w+) : ', binders)) == {'hA', 'hLL', 'ε', 'hS' if layout == 'window' else 'hJT'}
    assert 'X / 2' in result and ('7 / 2500' if layout == 'window' else '459 / 200000') in result
print('8 standard-axiom proofs; both variance caps and both headline wrappers match the exact inherited native sets.')
