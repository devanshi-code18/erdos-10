# odd n, three exponents >= 1 (the family of Theorem A*), ordered-tuple weights
import random, json, statistics
from math import lcm
from family_stats import analyse
adv={'2^61-1':2**61-1,'2^64-1':2**64-1,'2^32-1':2**32-1,'2^48-1':2**48-1,'1117175145':1117175145,'208730613375':208730613375}
x=1
for j in range(1,40):
    y=lcm(x,2**j+1)
    if y>2**62: break
    x=y
adv['lcm(2^j+1)']=x
x=1
for d in range(1,40):
    y=lcm(x,2**d-1)
    if y>2**62: break
    x=y
adv['lcm(2^d-1)']=x
# odd n = 31 mod 32, divisible by 2^16-1 (DSZ-like shape), near 2^44
W=(2**16-1)*32
base=(2**44//W)*W
for i in range(5):
    n=base+i*W- (2**16-1)  # n = -(2^16-1) mod W ... adjust to 31 mod 32 & 0 mod 2^16-1
    while not (n%32==31 and n%(2**16-1)==0): n+=2**16-1
    adv[f'dszshape{i}']=n
for k,n in adv.items():
    d=analyse(n,3,lo=1); print(k,{q:d[q] for q in ['n','L','R37','RQ','r','pred37','ratio37','ratioQ','fracQ_of_37']},flush=True)
