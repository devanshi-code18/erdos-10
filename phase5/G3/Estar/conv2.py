# conv.py — independent second code (numpy, roll-based). usage: python3 conv.py p d [Rmax]
# Prints the same columns as conv.c: p d R max argmax n_argmax count_at_0 support max_nonzero
import sys, numpy as np
p = int(sys.argv[1]); d = int(sys.argv[2]); Rmax = int(sys.argv[3]) if len(sys.argv) > 3 else 8
H = [pow(2, j, p) for j in range(d)]
assert pow(2, d, p) == 1 % p and all(pow(2, d // q, p) != 1 for q in range(2, d + 1) if d % q == 0 and all(q % s for s in range(2, q)))
cur = np.zeros(p, dtype=np.int64); cur[0] = 1
for R in range(1, Rmax + 1):
    nxt = np.zeros(p, dtype=np.int64)
    for h in H:
        nxt += np.roll(cur, h)          # nxt[x] += cur[x - h]
    cur = nxt
    mx = int(cur.max()); am = int(np.argmax(cur)); nam = int((cur == mx).sum())
    sup = int((cur > 0).sum()); mxnz = int(cur[1:].max()) if p > 1 else 0
    assert int(cur.sum()) == d ** R
    T = sum(int(v)*int(v) for v in cur[cur>0].tolist())
    print(p, d, R, mx, am, nam, int(cur[0]), sup, mxnz, T, flush=True)
