# CHECKED experiment: relative deviation bound Dev(d) = sum_{u != 0 mod d} |mu(u/d)|^k
# for mu(t) = A^{-1} sum_{a=1}^{A} e(2^a t). Dev(d) < 1 implies every residue mod d is hit by k-sums;
# small Dev(d) means near-uniform. Reports worst moduli and their multiplicative order of 2.
import math, sys
from multiprocessing import Pool
A=int(sys.argv[1]); k=int(sys.argv[2]); DMAX=int(sys.argv[3])
def ordmod(d):
    x=2%d; t=1
    while x!=1:
        x=(2*x)%d; t+=1
    return t
def dev(d):
    orb=[pow(2,a,d) for a in range(1,A+1)]
    tot=0.0
    tw=2*math.pi/d
    for u in range(1,d):
        re=im=0.0
        for r in orb:
            ang=tw*((u*r)%d)
            re+=math.cos(ang); im+=math.sin(ang)
        v=math.hypot(re,im)/A
        tot+=v**k
    return (tot,d,ordmod(d))
if __name__=='__main__':
    ds=list(range(3,DMAX+1,2))
    with Pool(64) as p: res=p.map(dev,ds,chunksize=4)
    res.sort(reverse=True)
    print("A=%d k=%d d<=%d"%(A,k,DMAX))
    print("worst 15 (Dev, d, ord_d(2)):")
    for r in res[:15]: print("  %.3e %6d %5d"%r)
    small=[r for r in res if r[2]<=A]
    big=[r for r in res if r[2]>A]
    print("max Dev over d with ord<=A: %.3e ; over d with ord>A: %.3e"%(max(r[0] for r in small),max(r[0] for r in big)))
    print("count Dev>=1:",sum(1 for r in res if r[0]>=1))
