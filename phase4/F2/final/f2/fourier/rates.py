import math
from l1 import l1, tilt, cyl
def rate_tilt(q,L=20,d=4):
    return (math.log2(l1(tilt(q),L))-math.log2(l1(tilt(q),L-d)))/d
for q in (0.55,0.6,0.65,0.68,0.69,0.70,0.7071,0.742,0.8):
    print(f"tilt q={q}: asymptotic log2-rate ~ {rate_tilt(q):.4f}")
# bisection for rate=1/2 and rate=1/5
def solve(target):
    lo,hi=0.5,0.9
    for _ in range(18):
        m=(lo+hi)/2
        if rate_tilt(m,18,4)<target: lo=m
        else: hi=m
    return (lo+hi)/2
print("q* (rate 1/2) ~", solve(0.5)); print("q (rate 1/5) ~", solve(0.2))
# spread cylinder per-prescribed-bit cost (rate per bit): density 1/k
for k in (2,3,4):
    def S(L): 
        T={j for j in range(L) if j%k==k-1}; return l1(cyl(T),L), len(T)
    (a,ra),(b,rb)=S(20),S(20-2*k)
    print(f"spread density 1/{k}: log2-L1 increase per prescribed bit ~ {(math.log2(a)-math.log2(b))/(ra-rb):.4f} (Parseval floor 1, top block 1)")
