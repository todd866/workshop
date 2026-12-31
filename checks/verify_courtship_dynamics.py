"""Check the paper derivation numerically, without fitting animal data."""
from math import log

def field(x,y):
    return x*(1-x)*(y-.5), y*(1-y)*(x*(1-x)-3/16)

def energy(x,y):
    return -.5*log(y*(1-y))-x+3/16*log(x/(1-x))

def step(x,y,h):
    a,b = field(x,y)
    c,d = field(x+h*a/2,y+h*b/2)
    e,f = field(x+h*c/2,y+h*d/2)
    g,k = field(x+h*e,y+h*f)
    return x+h*(a+2*c+2*e+g)/6,y+h*(b+2*d+2*f+k)/6

for h in (.02,.01):
    x,y=.8,.5
    start=energy(x,y)
    residual=0
    crossings=[]
    for j in range(round(240/h)):
        old=y
        x,y=step(x,y,h)
        residual=max(residual,abs(energy(x,y)-start))
        if old>=.5>y and x>.75:
            crossings.append((j+(old-.5)/(old-y))*h)
    assert residual<1e-10 and len(crossings)>=5
    print(h,'return interval',crossings[1]-crossings[0],'max drift',residual)
    x,y=.2,.4
    for _ in range(round(120/h)):
        a,b=step(x,y,h)
        assert 0<a<x and 0<b<y
        x,y=a,b
    print('decline',x,y)
    assert max(x,y)<1e-7
