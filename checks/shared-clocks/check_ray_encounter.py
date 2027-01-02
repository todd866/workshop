"""Exact rational harmonic recovery and reversible collision checks."""
from fractions import Fraction as F


def mul(x,y):
    return x[0]*y[0]-x[1]*y[1], x[0]*y[1]+x[1]*y[0]


def sub(x,y):
    return x[0]-y[0],x[1]-y[1]


def conj(x):
    return x[0],-x[1]


def unit(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)


def wrap(x):
    return (x+F(1,2))%1-F(1,2)


def check(m,offset):
    z = [unit(F(j,m+2)) for j in range(1,m+1)]
    phase = [unit(F(2*j+1,11)) for j in range(m)]
    T = F(7,5)
    eps = F(2,3)
    initial = phase[:]
    data = []
    x,y = [F(i,105) for i in (-44,-16,16,44)*2][offset:offset+2]
    x += F(1,105)
    for k in range(4*m+2):
        sign = (-1,-1,1,1)[(k+offset+1)%4]
        assert sign*y>0
        dt = T*(1+sign*eps*sum(u for u,v in phase)/m)
        assert T*(1-eps)<=dt<=T*(1+eps)
        step = ((y-x)-y/4)%1
        assert step/dt*dt-(step-1)/dt*dt==1
        new = wrap(y+step)
        assert wrap(7*y/4-new)==x
        x,y = y,new
        data.append((dt*sign,F(0)))
        phase = [mul(p,w) for p,w in zip(phase,z)]
    roots = z+list(map(conj,z))+[(0,1),(0,-1)]
    assert len(set(roots))==2*m+2
    for j,w in enumerate(roots):
        seq = data[:]
        scale = (F(1),F(0))
        for other in roots:
            if w==other:
                continue
            scale = mul(scale,sub(w,other))
            seq = [sub(b,mul(a,other)) for a,b in zip(seq,seq[1:])]
        if j<m:
            coeff = mul(initial[j],(T*eps/(2*m),0))
        elif j<2*m:
            coeff = mul(conj(initial[j-m]),(T*eps/(2*m),0))
        else:
            roles = (-1,-1,1,1)*2
            coeff = (T*roles[offset+1]/2,-w[1]*T*roles[offset+2]/2)
        for observed in seq:
            assert observed==mul(scale,coeff)
            coeff = mul(coeff,w)


if __name__=="__main__":
    for m in range(1,13):
        for offset in range(4):
            check(m,offset)
    # Two distinct rotating phases cancel for every step at a repeated rate.
    for t in (F(1,3), F(2,5)):
        p = unit(t)
        q = (-p[0],-p[1])
        for _ in range(50):
            assert p[0]+q[0]==0
            p,q = mul(p,unit(F(1,2))),mul(q,unit(F(1,2)))
    print("48 exact recovery cases and 2 repeated-rate controls passed")
