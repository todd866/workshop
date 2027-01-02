"""Exact phase guards, comparison controls and access certificates."""
from fractions import Fraction as Q
from itertools import product
from math import floor
from random import Random

h=Q(1,100)
near=(-2,-1,1,2)

def dist(x):
    return abs(x-round(x))

def stride(r):
    q=r.denominator
    assert q>=5
    k=pow(r.numerator,-1,q)*(q//5)%q
    assert k>0 and all(dist(j*k*r)>2*h for j in range(1,5))
    return k

def pulse(b,phase):
    n=len(b)
    w=[b[(i+2)%n]-b[i] for i in range(n)]
    z=[phase[(i+2)%n]-phase[i] for i in range(n)]
    return w,z

def times(w,z,i,count):
    sign=1 if w[i]>0 else -1
    a=sign*z[i]
    for k in range(1,count+1):
        yield (floor(a)+k-a)/abs(w[i])

def admit(w,z,i,t):
    return all(dist(z[j]+t*w[j])>h for j in ((i+d)%len(w) for d in near))

def stats(w,z):
    return sum(admit(w,z,i,t) for i in range(len(w)) for t in times(w,z,i,200))

def stagger(n):
    # Solve psi[i+2]-psi[i] = -sign(w[i])*i/3 modulo one.
    out=[Q(0)]*n
    for i in range(n):
        x=(out[i]-(1 if i%4<2 else -1)*Q(i,3))%1
        if i+2<n:
            out[i+2]=x
        else:
            assert out[i+2-n]==x
    return out

def grid(w,z):
    for i,wi in enumerate(w):
        js=[(i+d)%len(w) for d in near]
        ks=[stride(Q(w[j],abs(wi))) for j in js]
        t=next(times(w,z,i,1))
        slots=[sum(a*b for a,b in zip(x,ks)) for x in product(range(5),repeat=4)]
        assert sum(admit(w,z,i,t+Q(k,abs(wi))) for k in slots)>=125
        assert max(slots)==4*sum(ks)

def main():
    n=12
    common=[0,0,1000,1000]*3
    varied=[70,153,1729,1510,412,555,1809,805,228,1071,1211,1633]
    for b in (common,varied):
        for label,phase in [('aligned',[Q(0)]*n),('staggered',stagger(n))]:
            w,z=pulse(b,phase)
            assert 0<min(map(abs,w))<=max(map(abs,w))<=2000
            hits=stats(w,z)
            print('common' if b==common else 'varied',label,hits,'of',n*200)
            if b==common:
                assert hits==(0 if label=='aligned' else n*200)
            else:
                grid(w,z)
    rng=Random(805)
    for _ in range(5):
        grid(*pulse(varied,[Q(rng.randrange(10000),10000) for _ in range(n)]))
    print('84 exact grid certificates passed')

if __name__=='__main__':
    main()
