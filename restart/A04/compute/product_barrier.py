# Test: for product weights g(m)=prod_i w_i^{m_i}, is  log2(L1/mass) >= L - 2*sum_i w_i/(1+w_i)  ?  (L1 over a/2^L samples)
import numpy as np
rng=np.random.default_rng(1)
L=18; x=2**L; a=np.arange(x,dtype=np.float64)
E=[np.exp(2j*np.pi*a*(2**i)/x) for i in range(L)]
worst=1e9
for trial in range(300):
    mode=trial%3
    if mode==0: w=rng.random(L)
    elif mode==1: w=rng.choice([0.0,1.0,rng.random()],L)
    else: w=np.clip(rng.normal(0.3,0.3,L),0,1)
    P=np.ones(x)
    for i in range(L): P*=np.abs(1+w[i]*E[i])
    lhs=np.log2(P.sum()/np.prod(1+w)); rhs=L-2*np.sum(w/(1+w))
    worst=min(worst,(lhs-rhs)/L)
print("min over trials of (lhs-rhs)/L:",worst)
