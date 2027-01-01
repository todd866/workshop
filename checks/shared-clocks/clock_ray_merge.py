"""Reproduce the two-chain contact calculation with Python 3.10+."""
from fractions import Fraction as F
from math import sqrt, sin, cos, exp, pi, isqrt
import cmath

U, fee = F(929, 1050), F(1, 50)
A, B, S = F(11, 10), F(6, 5), F(9, 5)
ba, bb, bs = (1-1/z**2 for z in (A, B, S))
wa, wb, ws = (3+z+1/z for z in (A, B, S))
assert ba*(1-U) == fee < bb*(1-U)
assert (wa, wb, ws) == (F(551,110), F(151,30), F(241,45))
assert wa/wb == F(1653,1661) and 1653 % 9 == 6 and 1661 % 3
assert bs/8*(F(5,3)*F(52,100)+F(3,2)*F(70,100))**2-U*bb-fee > F(27,1000)
assert bs/8*(F(32,100)**2+6*F(1,5)**2*F(26,100)**2) < F(11,1000)


def root(q, upper):
    d = 10**16
    n = isqrt(q.numerator*d*d//q.denominator)
    assert F(n,d)**2 <= q < F(n+1,d)**2
    return F(n+upper,d)


def enclose(upper):
    a, b = (root(bs,upper)/(1-1/(z*S)) for z in (A,B))
    p, q = (root(2*z,upper) for z in (ba,bb))
    h = root(U,upper)*(p+q)
    r = bs/8*(a*p+b*q)**2
    assert F(5,3) < a < F(17,10) and F(3,2) < b < F(8,5)
    assert F(1289,1000) < h < F(129,100) and r > bb
    return (h,r,U*(r-ba)-fee,U*(r-bb)-fee)


lo, hi = enclose(0), enclose(1)
for name, l, h in zip(('speed', 'yield', 'gain A', 'gain B'), lo, hi):
    assert 0 < h-l < F(1,10**14)
    print(name, '%.12f' % float(l))
U, fee, A, B, S, ba, bb, bs, wa, wb, ws = map(
    float, (U,fee,A,B,S,ba,bb,bs,wa,wb,ws))
a, b = (sqrt(bs)/(1-1/(z*S)) for z in (A,B))


def midpoint(f, left, right):
    for _ in range(45):
        mid = (left+right)/2
        if f(mid) < 0:
            left = mid
        else:
            right = mid
    return right


def oscillator(e, phase, w, weight):
    d = sqrt(w-e*e/4)
    x0, v0 = sqrt(2*weight/w)*cos(phase), -sqrt(2*weight)*sin(phase)
    def state(t):
        c, s, k = cos(d*t), sin(d*t)/d, exp(-e*t/2)
        return k*(x0*c+(v0+e*x0/2)*s), k*(v0*c-(w*x0+e*v0/2)*s)
    def paid(t):
        x, v = state(t)
        return weight-fee-(v*v+w*x*x)/2
    return state, midpoint(paid,0,1/e)


def contact(e, i, j, sign, h):
    left, t1 = oscillator(e, i, wa, ba)
    right, t2 = oscillator(e, j, wb, bb)
    t = start = max(t1,t2)
    def delta(t):
        return left(t)[0]-right(t)[0]
    y = delta(t)
    # Sign scan is a numerical diagnostic, not a certified first-hit solver.
    while t-start < 3000:
        nxt = t+.1
        z = delta(nxt)
        if y*z <= 0:
            r = midpoint(lambda u: delta(u) if y <= 0 else -delta(u), t, nxt)
            x, v = left(r)
            xx, w = right(r)
            assert abs(x-xx) < 1e-9
            if abs(v+sign*w) >= h:
                return x,v,w,r-start
        y, t = z, nxt
    return None


def work(e, n):
    # Integrate the squared Laplace velocity in each physical port. Six
    # coefficients per port give its quadratic form in (x,v,w).
    def density(f, tail=False):
        if tail and f == 0:
            return (0,0,0,.25,0,0, 0,0,0,0,0,.25)
        s = 1j*(4/f if tail else f)
        z = 3+s*(s+e)
        d = cmath.sqrt(z*z-4)
        m = 2/(z+d if abs(z+d)>abs(z-d) else z-d)
        assert abs(m) < 1
        u, v = 1/(1+m/A), 1/(1+m/B)
        p, q = s/(z+.5-m)/2, s/(z+S-m)/2
        result = []
        for sign in (1,-1):
            l, r = (p+sign*q)*u, (p-sign*q)*v
            terms = ((s+e)*(l+r)-1,l,r)
            result.extend((x*y.conjugate()).real*(4/f**2 if tail else 1)
                          for k,x in enumerate(terms) for y in terms[k:])
        return result
    anchors = (1.,sqrt(5),sqrt(ws))
    points = {0.,4.,*anchors}
    gap = e/4
    while gap < 4:
        for c in anchors:
            points.update(x for x in (c-gap,c+gap) if 0<x<4)
        gap *= 2
    points = sorted(points)
    sums = [0.]*12
    for left,right,tail in [(l,r,False) for l,r in zip(points,points[1:])]+[(0.,1.,True)]:
        step = (right-left)/n
        for k in range(n+1):
            coeff = step/3*(1 if k in (0,n) else 4 if k%2 else 2)
            for ix, value in enumerate(density(left+k*step,tail)):
                sums[ix] += coeff*value
    return [v*e/pi for v in sums]


def sweep(e):
    rough, fine = work(e,32), work(e,64)
    error = max(abs(x-y) for x,y in zip(rough,fine))
    assert error < 1e-6
    print('damping',e,'mesh delta %.2g' % error)
    for sign, h in ((-1,1.26),(-1,1.28),(1,1.26)):
        rows = []
        for i in range(8):
            for j in range(8):
                hit = contact(e,i*pi/4,j*pi/4,sign,h)
                if hit is None:
                    continue
                x,v,w,delay = hit
                terms = (x*x,2*x*v,2*x*w,v*v,2*v*w,w*w)
                pay = [sum(c*t for c,t in zip(fine[offset:offset+6],terms))
                       for offset in (0,6)]
                old = [(v*v+wa*x*x)/2,(w*w+wb*x*x)/2]
                available = old[0]/ba+old[1]/bb-.65*x*x
                assert min(pay) >= 0 and sum(pay) <= available+1e-7
                gain = [c-d-fee for c,d in zip(pay,old)]
                pred = bs/8*((a*v-b*w)**2+ws*(a-b)**2*x*x)
                assert min(gain) > .027 if sign == -1 else max(gain) < 0
                rows.append((*gain, max(abs(c-pred) for c in pay),delay))
        if e <= 1e-5:
            assert len(rows)==64
        print('mean net gains including noncontacts',
              [round(sum(row[k] for row in rows)/64,7) for k in (0,1)])
        print('difference' if sign==-1 else 'sum',h,'hits',len(rows),'of 64',
              'A/B gain ranges, largest modal discrepancy, max delay',
              [(round(min(col),7),round(max(col),7)) if k<2 else round(max(col),7)
               for k,col in enumerate(zip(*rows))])


if __name__ == '__main__':
    for eps in (1e-4,1e-5,1e-6):
        sweep(eps)
