from rstar import cert
import sys
m=int(sys.argv[1])
def find(target, lo, hi, which=0):
    # r* decreasing in q on (0,1/2]; find q in [lo,hi] with r*_upper(q)=target (bisection)
    for _ in range(30):
        mid=(lo+hi)/2
        u,l,k=cert(mid,m)
        val=u if which==0 else l
        if val>target: lo=mid
        else: hi=mid
    return (lo+hi)/2
for t,(lo,hi) in [(1/6,(0.45,0.5)),(0.2,(0.44,0.48)),(0.25,(0.42,0.47)),(0.5,(0.30,0.34))]:
    qu=find(t,lo,hi,0); ql=find(t,lo,hi,1)
    print(f"r*={t:.5f}: certified (upper bound) holds for q >= {qu:.6f}; true crossing (lower bound) <= q in [{ql:.6f},{qu:.6f}]; mirror 1-q: {1-qu:.6f}",flush=True)
