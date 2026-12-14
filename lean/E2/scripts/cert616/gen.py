from fractions import Fraction as F
import math
DEN=10**15
def rdown(x): return F(math.floor(x*DEN),DEN)
def rup(x): return F(math.ceil(x*DEN),DEN)
def S(u,n): return sum(u**(i+1)/(i+1) for i in range(n))
def loglow_one_sub(u,n):  # lower bound for log(1-u)
    return -S(u,n)-u**(n+1)/(1-u)
def logup_one_sub(u,n):
    return -S(u,n)+u**(n+1)/(1-u)
L2LO=F(6931471803,10**10); L2HI=F(6931471808,10**10)
c0=F('0.111295')
boxes=[('0','.109',None),('.109','.1108','.07509'),('.1108','.11125','.07618'),('.11125','.111286','.07645'),('.111286','.111294','.076478'),('.111294','.111295','.0764834')]
def choose_n(u,tol=F(1,10**14)):
    n=1
    while u**(n+1)/(1-u)>tol: n+=1
    return n
out=[]
for (a,b,d) in boxes:
    a=F(a); b=F(b)
    # log(8b) lower, log(1-b) lower
    u1=1-8*b; assert 0<=u1<1; n1=choose_n(u1)
    l8b=rdown(loglow_one_sub(u1,n1))
    u2=b; n2=choose_n(u2)
    l1b=rdown(loglow_one_sub(u2,n2))
    lb=l8b-3*L2HI
    Hup=(-b*lb-(1-b)*l1b)/L2LO
    base=1-Hup-(F(1,2)-b)/(1-2*c0)
    rec=dict(a=a,b=b,d=d,u1=u1,n1=n1,l8b=l8b,u2=u2,n2=n2,l1b=l1b,base=base)
    if d:
        d=F(d)
        u3=1-d/a; n3=choose_n(u3); lda=rdown(loglow_one_sub(u3,n3))
        u4=(a-d)/(1-d); n4=choose_n(u4); lea=rdown(-logup_one_sub(u4,n4))
        Dlow=(d*lda+(1-d)*lea)/L2HI
        # z with (1-z)^2 (1+2d) >= 1
        zf=1-1/math.sqrt(1+2*float(d)); z=rdown(zf)-F(1,DEN)
        assert (1-z)**2*(1+2*d)>=1
        B=z*a*(1-a)/L2HI
        eps=(1-2*b)/2*min(Dlow,B)
        rec.update(d=d,u3=u3,n3=n3,lda=lda,u4=u4,n4=n4,lea=lea,Dlow=Dlow,z=z,B=B,eps=eps)
        m=base+eps
    else:
        m=base
    rec['margin']=m
    print(float(a),float(b),rec['n1'],rec['n2'],rec.get('n3'),rec.get('n4'),float(m))
    out.append(rec)
import pickle; pickle.dump(out,open('boxes.pkl','wb'))
