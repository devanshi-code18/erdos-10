# Coefficient from RH/GRH counting routes.
# RH (Selberg mean square): deficient-measure exponent mu(theta)=1-theta -> gamma=1-2theta.
# GRH with a union C of low classes mod 2^m (m=delta L), |C|=2^{delta L H(kappa)}, Cauchy-Schwarz over characters:
#   gamma = 1 + 2 delta - 2 theta - delta H(kappa); weight = (theta-delta)/2 + kappa delta + prefix (1-theta) h(gamma/(1-theta)).
import B
def coef(th,de,ka):
    g=1+2*de-2*th-de*B.H(ka)
    pref=0.0 if g<=0 else ((1-th)*B.Hinv(g/(1-th)) if g/(1-th)<1 else 9)
    return (th-de)/2+ka*de+pref
best=(9,None)
for i in range(1,100):
    th=i/100
    for j in range(0,i):
        de=j/100
        for k in range(0,51):
            ka=k/100
            c=coef(th,de,ka)
            if c<best[0]: best=(c,(th,de,ka))
print("grid optimum",best)
print("RH only (delta=0):",min((coef(t/1000,0,0),t/1000) for t in range(1,999)))
