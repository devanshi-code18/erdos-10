import sys, json
M=1441440; R=3; PMAX=3000000
lines=open('rcov3b.out').read().split('\n')
assert lines[0].startswith('M 1441440 R 3 best deficit 0')
pairs=[tuple(map(int,l.split())) for l in lines[1:] if l.strip()]
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
divs=[d for d in range(1,M+1) if M%d==0]
known={}
for p in primes_upto(PMAX):
    if pow(2,M,p)!=1: continue
    for d in divs:
        if pow(2,d,p)==1: known.setdefault(d,[]).append(p); break
use={}; cls=[]; abstract=[]
for d,c in pairs:
    i=use.get(d,0); use[d]=i+1
    if d in known:
        p=known[d][i]          # IndexError would mean more copies than known primes
    else:
        assert i==0 and d not in (1,6); p=None; abstract.append(d)
    cls.append((p,d,c))
cov=[0]*M
for p,d,c in cls:
    for a in range(c,M,d): cov[a]+=1
assert min(cov)>=R
ps=[p for p,d,c in cls if p]
assert len(set(ps))==len(ps)
def isprime(n): return n>1 and all(n%q for q in range(2,int(n**0.5)+1))
for p,d,c in cls:
    if p:
        assert isprime(p) and pow(2,d,p)==1
        for q in set(f for f in range(2,d+1) if d%f==0 and isprime(f)): assert pow(2,d//q,p)!=1
print(f"VERIFIED 3-fold covering of Z/{M}: {len(cls)} classes, {len(ps)} explicit primes (max {max(ps)}), {len(abstract)} abstract Zsigmondy primes for orders {sorted(abstract)[:12]}...")
print("min coverage", min(cov), "density", sum(1/d for p,d,c in cls))
json.dump({"M":M,"R":R,"classes":[[p,d,c] for p,d,c in cls]},open('cover_M1441440_R3.json','w'))
