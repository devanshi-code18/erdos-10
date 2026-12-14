import math, collections, sys
rows=[l.split() for l in open(sys.argv[1])]
D=collections.defaultdict(dict)
for r in rows:
    p,d,R,mx,am,nam,c0,sup,mxnz=map(int,r[:9]); D[(p,d)][R]=(mx,am,c0)
def Pr(p,d,R): return D[(p,d)][R][0]/d**R
keys=sorted(D,key=lambda k:(k[1],k[0]))
out=[]
for regime,cond in [("all d>=10",lambda p,d: d>=10),("d>=10, p>=d^2",lambda p,d: d>=10 and p>=d**2),("d>=10, p>=d^3",lambda p,d: d>=10 and p>=d**3)]:
    out.append(f"\n## Regime: {regime}  (#primes = {sum(1 for k in keys if cond(*k))})")
    out.append("| R' | η | C needed = max Pr/(1/p + d^(−2−η)) | worst (p, d) | C needed, even d | C needed, odd d | C by d-bin [10,30) / [30,45) / [45,60] |")
    out.append("|---|---|---|---|---|---|---|")
    for R in (4,6,8):
        for eta in (0.5,1.0,1.5,2.0,3.0):
            best=(0,None); be=0; bo=0; bins=[0,0,0]
            for (p,d) in keys:
                if not cond(p,d): continue
                c=Pr(p,d,R)/(1/p+d**(-2-eta))
                if c>best[0]: best=(c,(p,d))
                if d%2==0: be=max(be,c)
                else: bo=max(bo,c)
                b=0 if d<30 else (1 if d<45 else 2); bins[b]=max(bins[b],c)
            out.append(f"| {R} | {eta} | {best[0]:.1f} | {best[1]} | {be:.1f} | {bo:.1f} | {bins[0]:.1f} / {bins[1]:.1f} / {bins[2]:.1f} |")
print('\n'.join(out))
