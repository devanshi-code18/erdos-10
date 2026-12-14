# Lower-bound sieve losses with Type II window W = [s,1-2s] U [2s,1-s] (classical Cauchy-Schwarz Type II at random-model strength:
# diagonal needs N >= x^s, pointwise off-diagonal needs M >= x^{2s}) and Type I level 1-s.
# A factorization x = prod p_i (exponents a_i, sum 1) is "good" if some sub-product exponent lies in W, or if it has a factor
# with exponent >= 1-s... (that piece is then a Type I object). Loss = Buchstab mass of bad factorizations into k = 2,3,4 primes,
# smallest prime >= x^eps.  (Leading-order Harman accounting; HYPOTHESIS-level.)
import math, itertools
def s_of(q): return math.log2(2*(q*q+(1-q)**2))
def inW(t,s): return (s<=t<=1-2*s) or (2*s<=t<=1-s)
def good(parts,s):
    k=len(parts)
    if max(parts)>=1-s: return True
    for r in range(1,k):
        for c in itertools.combinations(range(k),r):
            if inW(sum(parts[i] for i in c),s): return True
    return False
def loss(s,eps=0.005,n2=4000,n3=500,n4=160):
    L2=0.0; h=(0.5-eps)/n2
    for i in range(n2):
        a=eps+(i+0.5)*h
        if not good((a,1-a),s): L2+=h/(a*(1-a))
    L3=0.0; h=(1/3-eps)/n3
    for i in range(n3):
        a1=eps+(i+0.5)*h
        for j in range(n3*2):
            a2=a1+(j+0.5)*h
            a3=1-a1-a2
            if a3<a2: break
            if not good((a1,a2,a3),s): L3+=h*h/(a1*a2*a3)
    L4=0.0; h=(0.25-eps)/n4
    for i in range(n4):
        a1=eps+(i+0.5)*h
        for j in range(n4*3):
            a2=a1+(j+0.5)*h
            if a2>(1-a1)/3: break
            for k in range(n4*4):
                a3=a2+(k+0.5)*h; a4=1-a1-a2-a3
                if a4<a3: break
                if not good((a1,a2,a3,a4),s): L4+=h**3/(a1*a2*a3*a4)
    return L2,L3,L4
if __name__=="__main__":
     for q in (0.2825,0.27,0.26,0.255,0.25,0.2451,0.24,0.2368):
        s=s_of(q); l=loss(s)
        print(f"q={q} s={s:.4f} window=[{s:.3f},{1-2*s:.3f}]u[{2*s:.3f},{1-s:.3f}]  loss2={l[0]:.3f} loss3={l[1]:.3f} loss4={l[2]:.3f} total={sum(l):.3f}")
