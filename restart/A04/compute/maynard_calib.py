# calibrate: L1 exponent of missing-digit set in base b vs its size; compare to tilted base-2 weights
import numpy as np
def L1_missing(b,k,a0):
    x=b**k; a=np.arange(x,dtype=np.float64); P=np.ones(x)
    for i in range(k):
        t=a*(b**i)/x
        S=sum(np.exp(2j*np.pi*d*t) for d in range(b) if d!=a0)
        P*=np.abs(S)
    return P.sum()
for b,a0,ks in [(10,7,[4,5,6]),(3,2,[10,11,12]),(4,3,[8,9,10])]:
    v=[np.log(L1_missing(b,k,a0)) for k in ks]
    slope=(v[-1]-v[-2])/np.log(b)  # log_b growth per digit
    dens=np.log(b-1)/np.log(b)
    print(f"base {b} missing {a0}: L1 exponent (per log x) {slope:.4f}, size exponent {dens:.4f}, diff {slope-dens:.4f}")
