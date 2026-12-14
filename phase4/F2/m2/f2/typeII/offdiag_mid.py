# Off-diagonal correlation of the HIGH part of tilted digit weights: drop the lowest k bits (k = lM + c),
# whose joint law for (mn, mn') is a fixed 2-adic dilation (handled by characters mod 2^k / major arcs).
#   C_k(n,n') = M * sum_m wh(mn) wh(mn') / (sum_m wh(mn) * sum_m wh(mn')),   wh(y) = z^{s2((y >> k) mod 2^(L-k-j))}  (drop top j bits too)
# Random model: |C_k - 1| ~ 2^{s (L-k)} / sqrt(M).
import math, random
from multiprocessing import Pool
def s_of(q): return math.log2(2*(q*q+(1-q)**2))
def job(args):
    lM,lN,q,c,seed=args; j=4
    random.seed(seed); z=q/(1-q); k=lM+c
    M=1<<lM; N=1<<lN
    n=random.randrange(N,2*N)|1; n2=n
    while n2==n: n2=random.randrange(N,2*N)|1
    S12=S1=S2=0.0
    for m in range(M,2*M):
        mask=(1<<(lM+lN+1-k-j))-1; a=z**((((m*n)>>k)&mask).bit_count()); b=z**((((m*n2)>>k)&mask).bit_count())
        S12+=a*b; S1+=a; S2+=b
    return math.log2(abs(S12*M/(S1*S2)-1)+1e-300)
if __name__=='__main__':
    jobs=[]
    for (lM,lN) in ((14,14),(18,14),(14,18),(18,18)):
        for q in (0.4,0.3,0.24):
            for c in (0,2):
                for t in range(24): jobs.append((lM,lN,q,c,7919*t+lM*31+lN*7+c+int(q*1000)))
    with Pool(160) as P: res=P.map(job,jobs)
    agg={}
    for (lM,lN,q,c,sd),r in zip(jobs,res): agg.setdefault((lM,lN,q,c),[]).append(r)
    for (lM,lN,q,c),v in sorted(agg.items()):
        v.sort(); L=lM+lN+1; k=lM+c
        print(f"M=2^{lM} N=2^{lN} q={q} drop k={k}: median log2|C-1|={v[len(v)//2]:+.2f}  random model s(L-k)-lM/2={s_of(q)*(L-k-4)-lM/2:+.2f}")
