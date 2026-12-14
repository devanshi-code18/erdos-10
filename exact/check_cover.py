from fractions import Fraction
from pathlib import Path
import subprocess

from peel import get_core

BOUND = 10_000
SMALL = (3, 5, 7, 11)

core, trace = get_core(BOUND)
assert set(SMALL) <= core.keys()
primes = {p: t for p, t in core.items() if p not in SMALL}
reader = subprocess.run(
    [str(Path(__file__).with_name("counts11").resolve())],
    input="".join(f"{p} {t}\n" for p, t in primes.items()),
    check=True,
    text=True,
    capture_output=True,
)
first, *rows = reader.stdout.splitlines()
representatives = [int(r) for r in first.split()]
assert len(representatives) == 42
scores = {}
for row in rows:
    prime, *counts = map(int, row.split())
    assert len(counts) == 2 * len(representatives)
    scores[prime] = [
        Fraction(numerator, denominator)
        for numerator, denominator in zip(counts[::2], counts[1::2])
    ]
assert scores.keys() == primes.keys()
worst = max((sum(totals, Fraction(0)) for totals in zip(*scores.values())))
assert worst < Fraction(191, 200)
print(f"Cutoff {BOUND}, {len(trace)} removals, {len(core)} primes in the core")
print(f"Worst conditional sum {float(worst):.12f} < 191/200")
