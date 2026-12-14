# Sanity check of Theorem A's main term: ratio R_L(q) = sum_{p<2^L} log p * z^{s2(p)} / ((2z/(1+z))(1+z)^L), z=q/(1-q)
import math, sys
L=int(sys.argv[1]); N=1<<L
s=bytearray([1])*(N//2)   # s[i] <-> 2i+1
s[0]=0
for i in range(1,(math.isqrt(N)+1)//2+1):
    if s[i]:
        p=2*i+1
        s[p*p//2::p]=bytearray(len(range(p*p//2,N//2,p)))
qs=[0.45,0.477,0.5,0.52,0.6,0.742]
acc={q:0.0 for q in qs}
# accumulate by popcount and log
from collections import defaultdict
byk=defaultdict(float)
for i in range(1,N//2):
    if s[i]:
        p=2*i+1
        byk[p.bit_count()]+=math.log(p)
byk[1]+=math.log(2)
for q in qs:
    z=q/(1-q)
    S=sum(v*z**k for k,v in byk.items())
    print(f"L={L} q={q}: ratio={S/((2*z/(1+z))*(1+z)**L):.4f}")
