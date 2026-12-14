import itertools, random
from collections import Counter
def isp(q): return q>1 and all(q%p for p in range(2,int(q**.5)+1))
S=sorted(set(q for q in range(3,102) if isp(q))|{127,151,257,8191,43,73,89})
S0=S[:5]; S1=S[5:]; c=(2,3,6,7,10)
print(len(S1),S1)
E=120
tup=list(itertools.combinations(range(1,E+1),3))
res={t:tuple(sum(pow(2,a,q) for a in t)%q for q in S) for t in tup}
cand=[t for t in tup if all(res[t][i]!=c[i] for i in range(5))]
for capbound in (32,50,64):
    cap=[2 if q<=capbound else 1 for q in S1]; target=1+sum(cap)
    best=0
    for _ in range(20):
        random.shuffle(cand); B=[]; cnt=[Counter() for _ in S1]
        for t in cand:
            if all(cnt[j][res[t][5+j]]<cap[j] for j in range(len(S1))):
                B.append(t)
                for j in range(len(S1)): cnt[j][res[t][5+j]]+=1
                if len(B)==target: break
        best=max(best,len(B))
    print("capbound",capbound,"target",target,"best",best)
