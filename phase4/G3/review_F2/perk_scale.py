import collections, math, sys
T=collections.defaultdict(float)
for l in open(sys.argv[1]):
    b,k,c,s=l.split(); T[(int(b),int(k))]+=float(s)
maxL=max(b for b,k in T)
print(" L  weighted RMS_k (S_k/M_k - 1)   [M_k = 2 C(L-1,k-1)]   RMS / 2^{(log4 3 - 1)L}   Poisson RMS")
for L in range(20,maxL+1,2):
    S=collections.defaultdict(float)
    for (b,k),s in T.items():
        if b<=L: S[k]+=s
    num=0; den=0; pn=0
    for k in range(2,L):
        M=2*math.comb(L-1,k-1); r=S[k]/M-1; num+=M*r*r; den+=M; pn+=M*(L*math.log(2)/M)
    rms=math.sqrt(num/den); prms=math.sqrt(pn/den)
    print(f"{L:2d}  {rms:.5f}   {rms/2**((math.log(3,4)-1)*L):.3f}   {prms:.5f}")
