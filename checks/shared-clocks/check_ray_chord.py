"""Reproduce RayChord with Python 3, standard library, assertions enabled."""
from math import sin, cos, pi, asin
from random import Random

def rows(n):
    return [tuple((-1)**(bin(i & j).count("1")) for j in range(n))
            for i in range(1,n)]

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def drift(w,v):
    return tuple(a-b*dot(w,v)/len(v) for a,b in zip(w,v))

def classify(scores):
    hits=[(i,int(c<0)) for i,c in enumerate(scores) if abs(c)>.5]
    return hits[0] if len(hits)==1 else None

def evolve(x,d,k,t,steps):
    h=t/steps
    def f(y):
        return d-k*sin(y)
    total=0
    for _ in range(steps):
        a=f(x)
        b=f(x+h*a/2)
        c=f(x+h*b/2)
        z=f(x+h*c)
        total+=cos(x)
        x+=h*(a+2*b+2*c+z)/6
    return x,total/steps

def run():
    rng=Random(726)
    trials=0
    for n in (4,8,16,32,64):
        bank=rows(n)
        w=[2**j for j in range(n)]
        for v in bank:
            assert sum(v)==0 and dot(v,w)!=0
            for u in bank:
                assert dot(v,u)==n*(v==u)
                # Integer numerator of the projected rate
                assert n*dot(w,u)-dot(v,u)*dot(w,v)==n*dot(w,u)*(v!=u)
        assert classify([1]*(n-1)) is None
        assert classify([0]*(n-1)) is None
    # Free founder with one slow combination. Rates (1,2,4,5+1/32).
    w0=(1,2,4,5+1/32)
    T=4
    rates=[dot(w0,u) for u in rows(4)]
    assert rates==[-2-1/32,-6-1/32,1/32]
    for bit in (0,1):
        y=bit*pi
        scores=[(sin(y+d*T)-sin(y))/(d*T) for d in rates]
        assert classify(scores)==(2,bit)
        for j in range(2):
            assert abs(scores[j])<=1/4
    for n in (4,8):
        bank=rows(n)
        for i,v in enumerate(bank):
            for bit in (0,1):
                label=(i,bit)
                for gen in range(12):
                    w=[(1+gen/128)*2**j for j in range(n)]
                    ds=[dot(w,u) for u in bank]
                    k=4*max(map(abs,ds))
                    T=8/min(map(abs,ds))
                    assert dot(drift(w,v),v)==0
                    theta=[rng.uniform(-pi,pi) for _ in w]
                    x=dot(theta,bank[label[0]])-label[1]*pi
                    x,_=evolve(x,ds[i],k,24/k,768)
                    # Displace the trained phase, then remove the perturbation.
                    x,_=evolve(x+.8,ds[i],k,24/k,768)
                    assert cos(x-asin(ds[i]/k))>1-1e-10
                    end,mean=evolve(x,ds[i],k,T,1+int(10*k*T))
                    assert abs(end-x)<1e-7
                    scores=[]
                    for j,d in enumerate(ds):
                        y=dot(theta,bank[j])+d*48/k
                        scores.append((-1)**bit*mean if j==i else
                                      (sin(y+d*T)-sin(y))/(d*T))
                    for sign in (-1,1):
                        assert classify([a+sign/8 for a in scores])==(i,bit)
                    label=classify(scores)
                    trials+=1
    print(trials,"transfers including recovery. Orthogonality checked to 64.")
if __name__=="__main__":
    run()
