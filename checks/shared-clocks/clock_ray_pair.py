"""Rational bounds, asynchronous renewal check and finite chain contacts."""
from fractions import Fraction as F
from math import exp, isqrt, log, pi, sqrt
from contextlib import redirect_stdout
from io import StringIO

with redirect_stdout(StringIO()):
    import clock_ray_merge as chain

A, B, fee = F(21,121), F(11,36), F(1,50)
I, U, V = A+B, 1-fee/A, 1-fee/B
tau = -log(float(U))
K = I*(1-U)-2*fee
assert K == B*(V-U) > 0
# Projection constants with the common square root absorbed.
b = F(56,81)
x, y = F(99,49), F(54,29)
center = b*b*U/4*(x*x*A+y*y*B)
scale = b*b*U/2*x*y
den = 10**30
p = isqrt(A.numerator*B.numerator*den**2//(A.denominator*B.denominator))
assert F(p,den)**2 <= A*B < F(p+1,den)**2
left, right = scale*F(p,den), scale*F(p+1,den)
high = (center+left, center+right)
low = (center-right, center-left)
assert 0 < low[0] < low[1] < high[0] < high[1] < U*F(4184,10000)
assert I < 2*high[0]/U
assert B*(V**6-U**6)+2*high[1]*U**5 < F(459,1000) < I


def bounds(z):
    def transform(w):
        return U**z*((1+z)*K+2*w)
    h0,h1 = map(transform,high)
    l0,l1 = map(transform,low)
    m0,m1 = (h0+l0)/2,(h1+l1)/2
    assert 0 < l0 < l1 < I and m1 < I
    if z == 5:
        assert h1 < I
        return None
    assert I < h0
    lower, upper = I*m0-h1*l1, I*m1-h0*l0
    assert 0 < lower < upper
    r0,r1 = I*(I-m1)/upper,I*(I-m0)/lower
    assert 0 < r0 < r1 < 1 and r1-r0 < F(1,10**25)
    target = (254952,391797,548205,723006,915296)[z]
    assert 2*target-1 < 2000000*r0 < 2000000*r1 < 2*target+1
    for k in range(101):
        r = F(k,100)
        for h in (h0,h1):
            for l in (l0,l1):
                det = (I-(1+r)*h/2)*(I-(1+r)*l/2)-(1-r)**2*h*l/4
                assert (det < 0) == (r > r1) == (r > r0)
    return float(r0)


def cdf(t, k):
    # For k independent exponential delays use the upper Poisson tail.
    if k == 0:
        return 1.
    if t <= 0:
        return 0.
    term = exp(-t)
    for n in range(1,k+1):
        term *= t/n
    total = term
    while term > 1e-16*total:
        k += 1
        term *= t/k
        total += term
    return total


def descendants(z, deadline, r=.5):
    # Coefficients indexed by number of exponential delays, in addition
    # to one mandatory hold tau per contact. No time stepping.
    price = float(I)/(1+z)
    burst = float(K)/price
    wh, wl = 2*float(high[0])/price, 2*float(low[0])/price
    same, flip = (1+r)/2,(1-r)/2
    rows = [(.5,.5)]
    total = 1.
    for n in range(1,int(deadline/tau)+1):
        new = [[0.,0.] for _ in range(n+1)]
        for k,(good,bad) in enumerate(rows):
            for j,u,v in ((k,burst,burst),(k+1,wh,wl)):
                new[j][0] += same*good*u+flip*bad*v
                new[j][1] += flip*good*u+same*bad*v
        rows = new
        total += sum((a+b)*cdf(deadline-n*tau,k)
                     for k,(a,b) in enumerate(rows))
    baseline = 1+(1+z)*(exp(z*deadline)-1)/z
    return total/baseline


def finite():
    eps = 1e-6
    form = chain.work(eps,64)
    states = [[chain.oscillator(eps,i*pi/2,w,wt) for i in range(4)]
              for w,wt in ((chain.wa,chain.ba),(chain.wb,chain.bb))]
    gains = {1:[], -1:[]}
    for f,tf in states[0]:
        for g,tg in states[1]:
            t = max(tf,tg)
            missing = {(i,j) for i in (-1,1) for j in (-1,1)}
            def delta(u):
                return f(u)[0]-g(u)[0]
            for _ in range(30000):
                if not missing:
                    break
                t0,t = t,t+.1
                d = delta(t0)
                if d*delta(t) > 0:
                    continue
                hit = chain.midpoint(lambda u: delta(u) if d<=0 else -delta(u), t0,t)
                pos,v = f(hit)
                other,w = g(hit)
                assert abs(pos-other) < 1e-8
                signs = (1 if v>0 else -1,1 if w>0 else -1)
                if abs(pos) > .01 or signs not in missing:
                    continue
                missing.remove(signs)
                terms = (pos*pos,2*pos*v,2*pos*w,v*v,2*v*w,w*w)
                work = sum(c*x for c,x in zip(form,terms*2))
                old = (v*v+chain.wa*pos**2+w*w+chain.wb*pos**2)/2
                gains[signs[0]*signs[1]].append(work-old-2*float(fee))
            assert not missing
    assert min(gains[-1]) > .26 and max(gains[1]) < -.44
    for sign,values in gains.items():
        print('sign product',sign,'contacts',len(values),'net gain',min(values),max(values))


if __name__ == '__main__':
    for z in range(6):
        print('rate',z,'critical retention',bounds(z))
    for z in (1,2):
        ratios = [descendants(z,t) for t in (5,10,20)]
        print('rate',z,'cumulative ratio at 5,10,20',ratios)
        assert (ratios[-1] > 1) == (z == 1)
    finite()
