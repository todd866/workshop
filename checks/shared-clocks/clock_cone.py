"""Enclose both Clock Rods trajectories on [0, 1/2] with outward integer arithmetic.

Run with Python 3, without -O. No numerical libraries or solver tolerances.
"""
from fractions import Fraction as F

S = 2**62


class Box:
    __slots__ = ('lo', 'hi')

    def __init__(self, lo, hi):
        assert lo <= hi
        self.lo, self.hi = lo, hi

    def __add__(self, b):
        if type(b) is int:
            return Box(self.lo + S*b, self.hi + S*b)
        return Box(self.lo+b.lo, self.hi+b.hi)

    __radd__ = __add__

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __sub__(self,b):
        return self + (-b)

    def __rsub__(self,b):
        return (-self) + b

    def __mul__(self,b):
        if type(b) is int:
            x, y = self.lo*b, self.hi*b
            return Box(min(x,y),max(x,y))
        ends = self.lo*b.lo,self.lo*b.hi,self.hi*b.lo,self.hi*b.hi
        return Box(min(ends)//S, -((-max(ends))//S))

    __rmul__ = __mul__

    def __truediv__(self,b):
        assert b.lo > 0
        return self * Box(S*S//b.hi, -((-S*S)//b.lo))

    def __repr__(self):
        # For display only.
        return f'[{self.lo/S:.9f}, {self.hi/S:.9f}]'


def exact(num,den=1):
    assert (num*S)%den == 0
    return Box(num*S//den, num*S//den)


def plus(a,b):
    return a[0]+b[0],a[1]+b[1]


def scale(x,a):
    return x*a[0],x*a[1]


def turn(a):
    return -a[1],a[0]


def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]


stiffness = (exact(1,4),exact(9,16))
slope = (exact(1,8),exact(-1,8))


def flow(s):
    T,u = s[:2]
    q = s[2:4],s[4:6]
    b = s[6:8],s[8:10]
    u2 = u*u
    u3 = u*u2
    slot = []
    D, R, V = 12*u2,exact(0),exact(0)
    for i in range(2):
        d = slope[i]
        v = d*T
        z, w = q[i], b[i]
        G = plus(scale(2,z),scale(-1,q[1-i]))
        K = scale(stiffness[i],z)
        V += dot(z,G)
        e = plus(scale(u,w),scale(-v,turn(z)))
        h = plus(e,scale(u,w))
        r = plus(scale(v,turn(e)),scale(-u2,plus(K,scale(u2,G))))
        r = plus(r,turn(plus(scale(u2*d,z),scale(u*v,w))))
        D += 6*(dot(w,w)-dot(z,plus(K,scale(6*u2,G)))-dot(h,h)/u2)
        R += 6*(v*d*dot(z,z)+dot(plus(scale(2*u,K),scale(4*u3,G)),w)-dot(h,r)/u2)
        slot.append((h,r))
    a = R/D
    out = [u,a,*b[0],*b[1]]
    for h,r in slot:
        out.extend(scale(exact(1)/u2,plus(r,scale(-a,h))))
    return out, D, 1-3*V


def enclose(sign,n):
    z = exact(0)
    s = [z,exact(1),exact(1,8),z,z,exact(sign,8),z,z,z,z]
    h = exact(1,2*n)
    step = Box(0,h.hi)
    margin = Box(-2*h.hi,2*h.hi)
    lower, upper = {}, {}

    def bound(name,x,L,H):
        lower[name] = min(lower.get(name,x.lo),x.lo)
        upper[name] = max(upper.get(name,x.hi),x.hi)
        assert L*S <= x.lo and x.hi <= H*S,(sign,j,name,x)

    for j in range(n):
        # The coarse box contains every starting point in its interior.
        # A strict Picard inclusion excludes first exit for the entire step.
        coarse = [x+margin for x in s]
        vel,_,_ = flow(coarse)
        tube = [x+step*y for x,y in zip(s,vel)]
        assert all(o.lo<i.lo and i.hi<o.hi for o,i in zip(coarse,tube))
        deriv, D, F0 = flow(tube)
        bound('T',tube[0],0,F(13,25))
        bound('tau',tube[1],F(9,10),F(51,50))
        bound('F',F0,F(39,50),2)
        bound('Hessian',D,1,20)
        for i in (2,4,6,8):
            v = tube[i:i+2]
            bound('q2' if i<6 else 'b2',dot(v,v),F(1,200) if i<6 else -1,F(13 if i<6 else 18,100)**2)
        s = [x+h*y for x,y in zip(s,deriv)]
    print(sign,n,{k:Box(lower[k],upper[k]) for k in lower},'T_end',s[0])
    return s[0]

def check_constants():
    # Uniform over the certified tube and 1/16 <= gamma <= 1/2.
    a,A,q,b,F0,v = (F(9,10),F(51,50),F(13,100),F(18,100),F(39,50),F(13,200))
    assert 4*F0*a*a-F(1,2)>2
    null, spatial = F(0),F(0)
    for c in [F(1,2),F(3,4)]:
        s = c*c
        gap = (a-v)**2-s*a*a
        neg = s*a*a-v*v
        assert gap>0 and neg>0 and (1-s)*a>v
        null += 2*s*(3*b*b+q*q)/gap
        spatial += (2*q*q*(F(1,2)+v*v)+3*s*q*q
                    +6*(((1-s)*A*b+2*v*q)**2/2+v*v*(A*b+2*v*q)**2)/neg)
    null *= 1/(2*F0)+16*v*v
    print('null and spatial bounds',float(null),float(spatial))
    assert null < F(1,2) and spatial < F(3,5)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Use ordinary Python with assertions enabled.')
    check_constants()
    plus_end, minus_end = [enclose(s, 2048) for s in (1,-1)]
    diff = plus_end-minus_end
    assert F(-553,10**6)*S < diff.lo and diff.hi < F(-412,10**6)*S
    print('enclosed final clock difference',diff)
