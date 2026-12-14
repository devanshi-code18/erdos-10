import numpy as np, math
exec(open('ldrate.py').read().split("ts=np.linspace")[0])
ts=np.linspace(0,40,321)
phis=[k*math.pi/32 for k in range(33)]
Ptab={phi:np.array([P(t,phi,iters=50) for t in ts]) for phi in phis}
def I(l): return min(float(np.max(ts*l-Ptab[phi])) for phi in phis)
for l in [0.6,0.65,0.7,0.72,0.75,0.8]:
    v=I(l); print("%.3f %.4f nats %.4f bits"%(l,v,v/math.log(2)))
lo,hi=0.5,0.95
for _ in range(30):
    m=(lo+hi)/2
    if I(m)/math.log(2)<0.5: lo=m
    else: hi=m
print("lambda_1/2 =",round(hi,4))
