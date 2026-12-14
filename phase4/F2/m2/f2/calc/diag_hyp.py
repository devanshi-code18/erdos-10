# Hypothetical "diagonal" second moment for twisted short sums at dyadic frequencies (HYPOTHESIS DG):
#   int_X^{2X} |sum_{x<m<=x+y} Lambda(m) e(a m/2^k) - main|^2 dx << X y L^C   uniformly in k.
# With tilt weight w_q on the low h=theta L bits: deficient measure <= X^{1-theta+2 r(q) theta}; weight q*theta + prefix.
import json, B
R={float(k):v for k,v in json.load(open('/tmp/f2/fourier/tilt_rates.json')).items()}
best=(9,None)
for qq,r in R.items():
    q=1-qq   # few ones side: q<1/2 uses r(1-q)=r(q) by symmetry
    for t in range(1,999):
        th=t/1000
        mu=1-th+2*r*th
        g=mu-th
        if g>=1-th: continue
        c=q*th+(1-th)*B.Hinv(max(g,0)/(1-th))
        if c<best[0]: best=(c,(th,q,r))
print("best under DG with product tilts:",best)
print("RH (q=1/2):",min((B.coef(t/1000,1-2*t/1000),t/1000) for t in range(1,999)))
