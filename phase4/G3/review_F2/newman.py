import collections, math, sys
T=collections.defaultdict(float)
for l in open(sys.argv[1]):
    b,k,c,s=l.split(); T[(int(b),int(k))]+=float(s)
maxL=max(b for b,k in T)
print(" L   sum_{p<2^L} log p (-1)^{s2(p)} / 2^L     ratio to 2^{(log4(3)-1)L}")
prev=None
for L in range(16,maxL+1):
    v=sum(s*(-1)**k for (b,k),s in T.items() if b<=L)/2**L
    print(f"{L:2d}  {v:+.6f}   {v/2**((math.log(3,4)-1)*L):+.4f}" + (f"   step ratio {v/prev:.3f}" if prev else ""))
    prev=v
