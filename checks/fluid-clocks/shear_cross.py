"""Finite interval checks for SHEAR_CROSS.md. Run next to shear_relay.py."""
from itertools import product
from fractions import Fraction
from shear_relay import I, S, B, n, work, contacts, delta, beta

forms = list(product(range(9), repeat=2))
matrices = [(4, 0, 0, 2), (2, 0, 0, 4), (4, 1, 1, 4)]  # divide by four


def coeff(f, j):
    return f.count(j)-f.count(j+4)


quiet = [f for f in forms if coeff(f, 1) == coeff(f, 4) == 0
         and coeff(f, 2) == -coeff(f, 3)]
silent = [f for f in quiet if coeff(f, 3) == 0]
target = [f for f in quiet if coeff(f, 3) == 1]
loud = [f for f in forms if f not in quiet]


def commands(m, matrix, reverse):
    # contacts returns the inviscid profile times exp(1)/16 at sites 0 and 3.
    v = contacts(m)
    u, w = (v[4], v[1]) if reverse else (v[1], v[4])
    a, b, c, d = matrix
    x, y = I(a+b)/4, I(c+d)/4
    X, Y = (a*u+b*w)/4, (c*u+d*w)/4
    r = [x*X, x*Y, y*X, y*Y]
    terms = [I(0)] + r + [-t for t in r]
    return {f: terms[f[0]] + terms[f[1]] for f in forms}


def scenario(reverse):
    costs = dict.fromkeys(forms, I(0))
    values = {(f, g): I(0) for f in forms for g in forms}
    for m, matrix in product((-1, 1), matrices):
        cmd = commands(m, matrix, reverse)
        for f in forms:
            costs[f] += beta*cmd[f]**2
            for g in forms:
                D = (n+I(m)/4)*(1+(cmd[f]+cmd[g])/2)
                values[f, g] += work(D.lo, D.hi)
    return ({k: v/6+I(-44*S, 44*S)*delta for k, v in values.items()},
            {k: v/6+I(-S, S)*delta for k, v in costs.items()})


def check():
    assert (len(forms), len(quiet), len(silent), len(target)) == (81, 13, 9, 2)
    assert target == [(3, 6), (6, 3)]
    pos, neg = scenario(False), scenario(True)
    for k in (2, 3, 4):
        y, cost = [{i: (k*a[i]+(4-k)*b[i])/4 for i in a} for a, b in zip(pos, neg)]
        gap = (min(y[f,g].lo-cost[f].hi for f in quiet for g in forms)
               - max(y[f,g].hi-cost[f].lo for f in loud for g in forms))
        spread = max(x.hi for x in y.values())-min(x.lo for x in y.values())
        assert gap*10**7 >= S and spread <= 10*B.lo
        if k == 2:
            loss = min(y[t,g].lo-cost[t].hi-y[f,g].hi+cost[f].lo
                       for t in silent for f in quiet if f not in silent for g in quiet)
            assert 10000*loss > B.hi
            print('fair swap, silent advantage / B at least %.8g' % (loss/B.hi))
        else:
            gain = min(y[w,g].lo-y[f,g].hi for w in target for g in quiet
                       for f in quiet if f not in target)
            fee = max(cost[w].hi for w in target)
            assert gain*1000 > 7*B.hi and fee*10000 <= 12*B.lo
            print('orientation %d/4, shared gain/B >= %.8g, expense/B <= %.8g, gap >= %.8g'
                  % (k, gain/B.hi, fee/B.lo, gap/S))
    M = 10**19
    # Score difference for one responder among M-1 silent founders.
    # A mutual encounter provides identical shared work to both founders.
    def rare(run):
        y, fee = run
        w, t = (3, 6), (0, 0)
        return (y[w,t]-y[t,t])*(M-2)/(M-1)-fee[w]+fee[t]

    f, r = rare(pos), rare(neg)
    assert f.lo > 0 > r.hi
    threshold = -r/(f-r)
    assert threshold.lo*1000 > 505*S and threshold.hi*1000 < 520*S
    print('Rare break-even probability enclosed by', threshold.lo/S, threshold.hi/S)
    b, alpha = Fraction(1, 10**7), Fraction(1, 10**5)
    s = Fraction(B.lo, S*1000)
    eta = s/64
    assert M % 400000 == 0 and 0 < eta <= min(s/32, b*alpha/32, Fraction(1, 8))
    H = 1 + (8*M)//(eta**2/(21632*M))
    assert 4*H < 2**300 and b/8*(alpha*M/4-1) >= 300
    assert 2*(104*M/(eta*alpha)+H) < 10**76
    assert 200*10**200 < 2**700
    assert min(b/8*(alpha*M/2-1), s/8*(M//4-1)) >= 700
    assert b*(M-1) > 9*10**11
    print('Checked', len(forms)**2*12, 'encounters. Printed ratios rounded for display.')


if __name__ == '__main__':
    check()
