"""Numerical tests of the same scalar port at every encounter. Python 3."""
from math import cos, sin, sqrt, pi
from random import Random

rng = Random(301)

def energy(x):
    return sum(abs(a)**2 for a in x)

def port(x):
    return sum(a.real for a in x)/sqrt(len(x))

def step(x, z):
    return [a*w for a,w in zip(x,z)]

def swap(x, s):
    old = port(x)
    y = [a+(s-old)/sqrt(len(x)) for a in x]
    assert abs(energy(y)+old**2-energy(x)-s**2) < 1e-9
    assert max(abs(a+(old-port(y))/sqrt(len(y))-b) for a,b in zip(y,x)) < 1e-11
    return y,old

def error(x,y):
    return sqrt(energy([a-b for a,b in zip(x,y)]))

def turn(a):
    return complex(cos(a),sin(a))

def trial(d, offset):
    z = [turn(pi*(2*j+1)/(2*d)) for j in range(d)]
    mid = d//2
    roles = (-1,-1,1,1)
    T = rng.uniform(.3,2)
    p = [turn(rng.random()*2*pi)*sqrt(d)*T*.7/(d-1) for _ in z]
    p[mid] = sqrt(d)*T*complex(roles[offset],-roles[(offset+1)%4])
    x = [complex(rng.random(),rng.random()) for _ in z]
    bad = x[:]
    displaced = []
    incoming = []
    for k in range(2*d):
        s = port(p)
        assert .3*T-1e-12 <= roles[(offset+k)%4]*s <= 1.7*T+1e-12
        incoming.append(s)
        x,out = swap(x,s)
        displaced.append(out)
        bad,_ = swap(bad,s+(k==0)*.01)
        p,x,bad = [step(a,z) for a in (p,x,bad)]
    assert error(p,x)<1e-10
    assert abs(error(p,bad)-.01)<1e-10
    # Offspring drives another unprepared site while the first parent is detached.
    child = [turn(rng.random()*2*pi) for _ in z]
    for k in range(6*d):
        if k < 2*d:
            assert abs(port(x)+incoming[k])<1e-10
            child,_ = swap(child,port(x))
        else:
            assert error(child,p)<1e-9
        p,x,child = [step(a,z) for a in (p,x,child)]

for d in range(3,34,2):
    for offset in range(4):
        trial(d,offset)

for rates in ((.43,1.21,2.19),(.43,.45,2.19)):
    z = [turn(a) for a in rates]
    x = [1,-1,0]
    for _ in range(16):
        start = energy(x)
        for k in range(6):
            x = step(swap(x,0)[0],z)
        assert energy(x)<start
    print("Residual after 96 contacts",rates,energy(x))

z = [turn(.43)]*2
x = [1,-1]
for _ in range(96):
    x = step(swap(x,0)[0],z)
assert abs(energy(x)-2)<1e-11
print("64 two-generation cases, single-error tests and repeated-rate control passed")
