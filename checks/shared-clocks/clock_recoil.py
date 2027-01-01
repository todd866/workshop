"""Exact force primitives and kinetic integrals on both collective clocks."""
from clock_balance import Q, norm, ma, p, piece
from functools import lru_cache
from math import pi,sqrt

def multiply(a,b):
    result=[Q(0)]*(len(a)+len(b)-1)
    for i,x0 in enumerate(a):
        for j,y0 in enumerate(b):
            result[i+j]+=x0*y0
    return result

def area(poly):
    return sum(c/(48*(i+1)) for i,c in enumerate(poly))

@lru_cache(None)
def profile(side,signal):
    # Unit impulse at the selected clock for corrections.
    if side=='A':
        f,g=(1,0),(5,11 if signal else 6)
        scale=-1/norm if signal else 1/p
    else:
        f,g=(3,5 if signal else 0),(3,6)
        scale=1/norm if signal else 1/p
    I=J=E=Q(0)
    for n in range(-29,29):
        F=multiply(piece(*f,n),piece(*g,n))
        primitive=[I]+[scale*v/(48*(k+1)) for k,v in enumerate(F)]
        J+=area(primitive)
        E+=area(multiply(primitive,primitive))
        I=sum(primitive)
    assert I==int(not signal)
    if not signal:
        assert J==Q(29,48)
    return I,J,E

alpha,beta=-ma/norm,Q(-1,2)
z=-(alpha+beta)/2
y=(alpha-74*z)/40
x=-z-y
total=0
for side,offset,moment,sign in [('A',3,alpha,-1),('B',2,beta,1)]:
    I,D,E=profile(side,True)
    assert D==-moment
    _,J,K=profile(side,False)
    end=offset+J
    for t,s,h in [(40,1,x),(80,1,y),(120,-1,z)]:
        gap=t+s*offset-J-end
        assert gap>0
        kick=h*sign
        D+=I*(gap+2*J)+kick*J
        E+=I**2*(gap+2*J)+2*I*kick*J+kick**2*K
        I+=kick
        end=t+s*offset+J
    assert I==D==0
    lower=(40-2*J)*x*x+(40-2*offset-2*J)*z*z
    assert E>lower>0
    total+=E/2
    print(side,'I,D',I,D,'integral I²',float(E),'gap lower bound',float(lower))
s=2*pi/(1+sqrt(1+4*float(total)*pi))
assert abs(s+float(total)*s*s-pi)<1e-14
print('unit inertia recoil coefficient',float(total),'retuned signal magnitude',s)
