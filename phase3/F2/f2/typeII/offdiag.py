# Off-diagonal correlation of tilted digit weights along two dilations:
#   C(n,n') = (1/M) sum_{m in [M,2M)} w(mn) w(mn') / (mean w over the ranges of mn) (mean w over range of mn')
# for random odd n != n' in [N,2N). Random model: rms(C-1) ~ sqrt(E[w^2]^2/M) = 2^{s*L}/sqrt(M), L = log2(MN).
import math, random
from multiprocessing import Pool
def s_of(q): return math.log2(2*(q*q+(1-q)**2))
def job(args):
    lM,lN,q,seed=args
    random.seed(seed); z=q/(1-q)
    M=1<<lM; N=1<<lN
    n=random.randrange(N,2*N)|1; n2=n
    while n2==n: n2=random.randrange(N,2*N)|1
    # normalization: exact mean of z^{s2(y)} over y in [M n, 2M n) estimated by the same sum's single factors
    S12=0.0; S1=0.0; S2=0.0
    for m in range(M,2*M):
        a=z**((m*n).bit_count()); b=z**((m*n2).bit_count())
        S12+=a*b; S1+=a; S2+=b
    C=S12*M/(S1*S2)
    return math.log2(abs(C-1)+1e-300)
if __name__=='__main__':
    jobs=[]
    for (lM,lN) in ((16,8),(18,8),(20,8),(16,12),(20,12)):
        for q in (0.4,0.3,0.24):
            for k in range(24): jobs.append((lM,lN,q,1000*lM+10*lN+k+int(q*1e4)))
    with Pool(160) as P: res=P.map(job,jobs)
    agg={}
    for (lM,lN,q,sd),r in zip(jobs,res): agg.setdefault((lM,lN,q),[]).append(r)
    for (lM,lN,q),v in sorted(agg.items()):
        v.sort(); med=v[len(v)//2]; L=lM+lN+1
        print(f"M=2^{lM} N=2^{lN} q={q}: median log2|C-1|={med:+.2f}  random model s*L - lM/2 = {s_of(q)*L-lM/2:+.2f}")
