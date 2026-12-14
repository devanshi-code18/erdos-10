import collections, math, cmath
T=collections.defaultdict(float)
for l in open('ctable.txt'):
    b,k,c,s=l.split(); 
    if int(b)<=32: T[int(k)]+=float(s)
L=32
print(" k   S_k/M_k-1   (M_k=2*C(L-1,k-1))   sd_est")
for k in range(1,L+1):
    M=2*math.comb(L-1,k-1)
    if M==0: continue
    r=T[k]/M-1; sd=math.sqrt(L*math.log(2)/M) if M>0 else 0
    if 6<=k<=26: print(f"{k:2d}  {r:+.5f}   sd~{sd:.5f}  z={r/sd:+.1f}")
