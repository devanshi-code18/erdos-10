import sys, json
M=int(sys.argv[1]); PMAX=int(sys.argv[2]); used=json.load(open(sys.argv[3]))['classes']
usedp=set(p for p,t,r in used); usedd=set(t for p,t,r in used)
def primes_upto(N):
    s=bytearray([1])*(N+1); s[0]=s[1]=0
    for i in range(2,int(N**0.5)+1):
        if s[i]: s[i*i::i]=bytearray(len(s[i*i::i]))
    return [i for i in range(3,N+1) if s[i]]
divs=[d for d in range(1,M+1) if M%d==0]
cnt={}; known={}
for p in primes_upto(PMAX):
    if pow(2,M,p)!=1: continue
    for d in divs:
        if pow(2,d,p)==1:
            known.setdefault(d,[]).append(p)
            if p not in usedp: cnt[d]=cnt.get(d,0)+1
            break
out=[]
for d in divs:
    if d in (1,6): continue
    c=cnt.get(d,0)
    if c==0 and d not in known and 1440%d!=0: c=1   # abstract Zsigmondy prime, cannot be a used prime (orders of used primes divide 1440)
    if c: out.append((d,c))
print(len(out))
for d,c in out: print(d,c)
sys.stderr.write("density %.4f\n"%sum(c/d for d,c in out))
