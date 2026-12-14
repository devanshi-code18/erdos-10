from math import lcm
from family_stats import analyse
cands={}
x=1
for j in range(1,40):
    y=lcm(x,2**j+1)
    if y>2**62: break
    x=y
cands['lcm(2^j+1)']=x
x=1
for d in range(1,40):
    y=lcm(x,2**d-1)
    if y>2**62: break
    x=y
cands['lcm(2^d-1)']=x
x=1
for j in [1,2,3,4,5,6,8,10,12]:
    y=lcm(x,2**j+1)
    if y<2**62: x=y
cands['lcm(2^j+1,j|24ish)']=x
out=[]
for name,v in cands.items():
    for n in [v,v+1,v-1,2*v,2*v+1] :
        if n<2**63:
            d=analyse(n,4); d['name']=name; print(name, {k:d[k] for k in ['n','L','R37','RQ','r','pred37','predQ','ratio37','ratioQ','fracQ_of_37']},flush=True)
