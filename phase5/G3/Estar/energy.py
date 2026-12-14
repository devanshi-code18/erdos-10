import math, collections
D=collections.defaultdict(dict)
for l in open('c2_all.txt'):
    a=l.split(); p,d,R,mx,am,nam,c0,sup,mxnz=map(int,a[:9]); T=int(a[9])
    D[(p,d)][R]=(mx,am,c0,T)
keys=sorted(D,key=lambda k:(k[1],k[0]))
lines=[]
lines.append("| p | d | parity, 3\\|d | log p/log d | max r_4 | max r_6 | max r_8 | T_2 | e_2 = log T_2/log d − 2 | T_3 | e_3 = log T_3/log d − 4 | T_3/(6d^3 + d^6/p) | T_4 | e_4 = log T_4/log d − 6 |")
lines.append("|---|---|---|---|---|---|---|---|---|---|---|---|---|---|")
summ=[]
for (p,d) in keys:
    if d<10: continue
    T2=D[(p,d)][2][3]; T3=D[(p,d)][3][3]; T4=D[(p,d)][4][3]
    e2=math.log(T2)/math.log(d)-2; e3=math.log(T3)/math.log(d)-4; e4=math.log(T4)/math.log(d)-6
    rnd3=T3/(6*d**3+d**6/p)
    tag=('E' if d%2==0 else 'O')+(',3' if d%3==0 else '')
    lines.append(f"| {p} | {d} | {tag} | {math.log(p)/math.log(d):.2f} | {D[(p,d)][4][0]} | {D[(p,d)][6][0]} | {D[(p,d)][8][0]} | {T2} | {e2:+.3f} | {T3} | {e3:+.3f} | {rnd3:.2f} | {T4} | {e4:+.3f} |")
    summ.append((p,d,e2,e3,e4,rnd3,math.log(p)/math.log(d)))
open('energy_table.md','w').write('\n'.join(lines)+'\n')
# summaries
import statistics as st
for lab,cond in [("all d>=10",lambda s:True),("p>=d^3",lambda s:s[6]>=3),("p>=d^3, d>=30",lambda s:s[6]>=3 and s[1]>=30)]:
    S=[s for s in summ if cond(s)]
    print(f"{lab}: n={len(S)}  max e2={max(s[2] for s in S):+.3f}  max e3={max(s[3] for s in S):+.3f} (at d={max(S,key=lambda s:s[3])[1]}, p={max(S,key=lambda s:s[3])[0]})  max e4={max(s[4] for s in S):+.3f}  T3/(6d^3+d^6/p) range {min(s[5] for s in S):.2f}..{max(s[5] for s in S):.2f}")
print()
print("large-p rows (p>=d^3):")
for s in summ:
    if s[6]>=3: print(f"  p={s[0]} d={s[1]} logp/logd={s[6]:.2f} e2={s[2]:+.3f} e3={s[3]:+.3f} e4={s[4]:+.3f} T3/(6d^3+d^6/p)={s[5]:.2f}")
