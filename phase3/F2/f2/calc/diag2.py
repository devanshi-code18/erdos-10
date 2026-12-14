# HYPOTHESIS DV (diagonal variance for digit-weighted prime counts in short windows):
#   int_X^{2X} |sum_{x<m<=x+y} Lambda(m) w(m mod y) - E|^2 dx << X^{1+eps} y E_unif[w^2]   (y = 2^h aligned, E_unif w = 1)
# With product tilt w_q: E[w^2] = (2(q^2+(1-q)^2))^h  -> deficient measure X^{1-theta+theta*log2(2(q^2+(1-q)^2))}.
import B, math
best=(9,None)
for i in range(0,51):
    q=i/100
    s=math.log2(2*(q*q+(1-q)**2))
    for t in range(1,999):
        th=t/1000
        g=1-2*th+th*s
        if g>=1-th: continue
        c=q*th+(1-th)*B.Hinv(max(g,0)/(1-th))
        if c<best[0]: best=(c,(th,q))
print("DV + product tilt optimum:",best, " ones fraction", 1-best[0])
# Hamming-ball indicator weight instead: E[w^2]=1/P(ball)=2^{h(1-H(lam))}
best2=(9,None)
for i in range(1,51):
    lam=i/100; s=1-B.H(lam)
    for t in range(1,999):
        th=t/1000
        g=1-2*th+th*s
        if g>=1-th: continue
        c=lam*th+(1-th)*B.Hinv(max(g,0)/(1-th))
        if c<best2[0]: best2=(c,(th,lam))
print("DV + ball indicator optimum:",best2)
