"""Check the ring scattering, population accounting and two distinct inheritance laws."""
from math import sqrt
from cmath import exp, pi
from fractions import Fraction as F
from itertools import product

def ring(n, sign, phase):
    return [exp(1j*(sign*2*pi*i/n+phase)) for i in range(n)]

def packet_energy(w):
    return sum(abs(v)**2 for v in w)/len(w)

def collect(w, probe, r):
    z = sum(x*y.conjugate() for x,y in zip(w,probe))/len(w)
    out = [x+(sqrt(r)-1)*z*y for x,y in zip(w,probe)]
    intake = (1-r)*abs(z)**2
    assert abs(packet_energy(out)+intake-packet_energy(w)) < 1e-11
    return out,intake

count = 0
for n,a,b,r,phase,s,t in product((3,4,7,16),(1,8),(0,1,4,7),(0,1/3,.91),(.1,1.9),(-1,1),(-1,1)):
    w = [sqrt(a)*x+sqrt(b)*y for x,y in zip(ring(n,1,phase),ring(n,-1,-.3))]
    assert abs(packet_energy(w)-a-b)<1e-11
    w,f = collect(w,ring(n,s,.71),r)
    w,g = collect(w,ring(n,t,-.91),r)
    expected = (1-r)*((a if s==1 else b)*(1+r) if s==t else a+b)
    assert abs(f+g-expected)<1e-11
    count += 1

def generation(a,b,r,x):
    # Enumerate both ordered slots, then pool output by individual orientation.
    income = {1:a,-1:b}
    freq = {1:x,-1:1-x}
    total = {1:0,-1:0}
    mixed = 0
    between = 0
    for s,t in product((1,-1),repeat=2):
        p = freq[s]*freq[t]
        first,second = income[s],income[t]*(r if t==s else 1)
        total[s] += p*first
        total[t] += p*second
        if s!=t:
            mixed += p*(first+second)
        between += p*(first+second)*((s==1)+(t==1))/2
    w = sum(total.values())
    return total[1]/w,mixed/w,between/w-x

assert generation(8,7,F(1,3),F(2,3))==(F(2,3),F(15,28),-F(1,56))
cases = 0
for a,b,r,x in product(range(1,10),range(1,10),map(lambda i:F(i,5),range(5)),
                        (F(j,20) for j in range(1,20))):
    y,share,between = generation(a,b,r,x)
    assert (y>x)==(a*(1-x+x*(1+r)/2)>b*(x+(1-x)*(1+r)/2))
    assert (y-x>between)==(a>b)
    cases += 1

for i in range(1,100):
    for b,target in ((7,2/3),(4,1)):
        x = i/100
        for _ in range(500):
            x = generation(8,b,1/3,x)[0]
        assert abs(x-target)<1e-12

for mu,answer in ((F(1,10),F(19,27)), (F(3,10),0), (F(1),0)):
    a,b,r = 2,1,F(1,4)
    p = F(a,a+b)
    gain = (a+b)*(1-mu+2*mu*p*(1-p))
    if gain>a*(1+r):
        answer2 = 1/(1+(a+b)*mu*p*p/(gain-a*(1+r))+(a+b)*mu*(1-p)**2/(gain-b*(1+r)))
        assert answer2==answer
    else:
        assert answer==0
print(count,"ring cases,",cases,"rational selection checks, 198 trajectories and 3 pair controls")
