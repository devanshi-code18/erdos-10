# For d = 4m, m odd: split primitive primes of Phi_d(2) between the Aurifeuillian factors L = 2^m - 2^{(m+1)/2} + 1, M = 2^m + 2^{(m+1)/2} + 1.
# Report, per d, the largest primitive prime on each side, and partial sums of 1/q for the side NOT containing P^+(Phi_d(2)).
import json, sys
from sympy import n_order
js=json.load(open(sys.argv[1]))
S=0.0; rows=[]
for dstr,fl in sorted(js.items(),key=lambda x:int(x[0])):
    d=int(dstr)
    if d%8!=4 or d<=20 or fl is None: continue
    m=d//4; k2=(m+1)//2
    L=2**m-2**k2+1; M=2**m+2**k2+1
    prim=[q for q in fl if q%d==1 or n_order(2,q)==d]
    prim=[q for q in prim if n_order(2,q)==d]
    a=[q for q in prim if L%q==0]; b=[q for q in prim if M%q==0]
    assert a and b, (d,a,b)
    big=max(prim); other = b if big in a else a
    po=max(other); S+=1/po
    rows.append((d,len(a),len(b),po, po/d))
worst=min(rows,key=lambda r:r[4])
print('d<=%d with d=4 mod 8, d>20: %d values; both sides have primitive primes: yes'%(max(r[0] for r in rows),len(rows)))
print('min P+(other side)/d = %.2f at d=%d (P+=%d)'%(worst[4],worst[0],worst[3]))
print('sum 1/P+(other side) =',S)
print('smallest 8 ratios:',sorted((round(r[4],1),r[0]) for r in rows)[:8])
