"""Exact stationary checks. Run from the root with python3 -B checks/verify_reader_memory.py."""
from fractions import Fraction as F
from verify_three_observations import counts, law


def rates(x, reset):
    c = counts(x, reset)
    return (c[0,0,1,1], c[0,0,0,1]+c[0,0,1,0]+c[0,1,0,0])


def weights(x, keep, fresh):
    s, t = (2*keep*i + fresh*j for i,j in zip(rates(x,False),rates(x,True)))
    w = (t*t,s*t,s*s)
    assert w[0]*s == w[1]*t and w[1]*s == w[2]*t
    return w[-1], sum(w)


def advantage(keep, fresh):
    a, b = weights(0,keep,fresh)
    c, d = weights(468,keep,fresh)
    delta = [sum(n*((sum(w)%2)-(sum(w)>=2)) for w,n in law(x).items())
             for x in (0,468)]
    return delta[0]*a*d+delta[1]*c*b, 4394*b*d


assert rates(0,True) == rates(468,True) == (7098,21463)
assert rates(0,False) == (3744,10062) and rates(468,False) == (3276,11466)
for reset in [False, True]:
    a, b = counts(0,reset), counts(468,reset)
    assert all(7*a[w] <= 8*b[w] and 7*b[w] <= 8*a[w] for w in a)

# The cross-multiplied gain is homogeneous of degree four in (keep, fresh).
# Interpolate its numerator at fresh=1 in the odds keep/fresh.
ys = [advantage(i,1)[0] for i in range(5)]
coeff = [F(0)]*5
for i, y in enumerate(ys):
    row = [F(y)]
    for j in range(5):
        if i != j:
            row = [(a-j*b)/(i-j) for a,b in zip([0]+row,row+[0])]
    coeff = [a+b for a,b in zip(coeff,row)]
print('ascending coefficients', coeff)
assert sum(a*b < 0 for a,b in zip(coeff,coeff[1:])) == 1 and all(coeff)
assert advantage(0,1)[0] < 0 < advantage(1,0)[0]
lo, hi = 0, 10**8
while hi-lo > 1:
    mid = (hi+lo)//2
    if advantage(mid,10**8-mid)[0] > 0:
        hi = mid
    else:
        lo = mid
print('retention bracket',lo,hi,'/ 100000000')
print('accuracy gain',float(F(*advantage(1,0))))
