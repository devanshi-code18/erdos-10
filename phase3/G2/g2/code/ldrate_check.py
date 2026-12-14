# Independent check of the level-set rate: direct grid measure of {alpha: |U_L(alpha)| >= lambda L}
import numpy as np, math
lams=[0.6,0.7,0.72,0.75,0.8]
prev=None
for L in [10,12,14,16,18,20]:
    N=L+5
    a=(np.arange(2**N,dtype=np.float64)+0.5)/2**N
    U=np.zeros(2**N,dtype=np.complex128)
    for j in range(1,L+1):
        U+=np.exp(2j*np.pi*((2**j)*a % 1.0))
    A=np.abs(U)/L
    row=[]
    for l in lams:
        m=(A>=l).mean()
        row.append(-math.log2(m)/L if m>0 else float('inf'))
    print(L,[round(r,4) for r in row],flush=True)
    if prev is not None:
        # two-point slope estimate removes constant prefactor: rate ~ -(log2 m_L - log2 m_{L-2})/2
        pass
    prev=row
