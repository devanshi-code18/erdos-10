# Upper bound for c_R := 2*C2 * sum_{q odd squarefree} g(q)/ord_q(2), g(q)=prod_{p|q} 1/(p-2).
# Exact over all q with ord_q(2) <= D (from factorizations of 2^d-1), plus tail bound int_D^inf B(x)/x^2,
# B(x) <= 1.37*(2 log x - 0.9) (smallest-primes Mertens bound, see report).
from sympy import factorint
from math import log, gcd
from fractions import Fraction
D=60
primes={}  # p -> ord
for d in range(1,D+1):
    for p in factorint(2**d-1):
        if p>2 and p not in primes: primes[p]=d
# enumerate squarefree q composed of these primes with lcm(ords) <= D via DFS
P=sorted(primes); tot=0.0
def lcm(a,b): return a*b//gcd(a,b)
def dfs(i,g,o):
    global tot
    tot+=g/o
    for j in range(i,len(P)):
        p=P[j]; o2=lcm(o,primes[p])
        if o2<=D: dfs(j+1,g/(p-2),o2)
dfs(0,1.0,1)
C2=0.6601618158468696
tail=1.37*(2*(log(D)+1)-0.9)/D
print("partial sum (ord<=%d)"%D, tot, "tail<=",tail, "c_R <=", 2*C2*(tot+tail), " (c_R partial", 2*C2*tot,")")
