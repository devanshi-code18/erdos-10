import math, sys
from spectral_mid import run
dm, dn = int(sys.argv[1]), int(sys.argv[2])
for kind in ("int","ff"):
    for (k1,k2) in ((0,0),(dm-1,0),(0,3),(dm-1,3)):
        for q in (0.3,0.2368):
            sv, rmp, nb = run(dm, dn, q, kind, k1, k2, nsv=3)
            print(f"{kind} d={dm},{dn} k1={k1} k2={k2} nb={nb} q={q}: top sv - random = {(sv[0]-rmp)*nb:+.2f} bits (2nd {(sv[1]-rmp)*nb:+.2f});  random-matrix exp {rmp:+.3f}", flush=True)
