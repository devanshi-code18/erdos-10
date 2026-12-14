import numpy as np, math
exec(open('ldrate.py').read().split("ts=np.linspace")[0])
for t in [1.0,2.0,4.0]:
    for phi in [0.0, math.pi/2]:
        Pto=P(t,phi,iters=60)
        est=[]
        for L in [12,16,20]:
            Nn=L+6
            a=(np.arange(2**Nn,dtype=np.float64)+0.5)/2**Nn
            S=np.zeros(2**Nn)
            for j in range(1,L+1):
                S+=np.cos(2*np.pi*((2**j)*a % 1.0)-phi)
            v=np.log(np.mean(np.exp(t*S)))
            est.append(v/L)
        # two-point extrapolation: (L2*v2 - L1*v1)/(L2-L1)
        ex=(20*est[2]-16*est[1])/4
        print("t=%.1f phi=%.2f transfer P=%.5f  grid P_L(12,16,20)=%s  extrap=%.5f"%(t,phi,Pto,[round(e,5) for e in est],ex),flush=True)
