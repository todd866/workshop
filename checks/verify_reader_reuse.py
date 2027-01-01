"""Moran fixation with expected resource weights and a shared demand cue."""
from itertools import product
from verify_reader_repertoire import A,B,U,V,Q,partner,listen,fee
from verify_shared_reader import power

precision = 10**55


def relative(q,n):
    # Fold over 1/n. The finite sum is decreasing in q.
    assert 0 < q < 1
    a,b = power(q.numerator,n,q.denominator,precision)
    assert 0 <= a <= b < precision
    return tuple(n*(1-q)*precision/(precision-v) for v in (a,b))


def check(stay):
    sizes = (1,10,10**6,None)
    wins,baselines,gains = [],[],[]
    d = partner
    for a,b,u,v in product(A,B,U,V):
        idleA,idleB = stay*u+(1-stay)*v,stay*v+(1-stay)*u
        H = idleA*a+idleB*b
        chosen = H if stay < Q(1,2) else a+b-H
        gain = -chosen*d*Q(3,40)
        assert gain > fee
        wins.append(((idleA if stay < Q(1,2) else 1-idleA)/2,
                     (idleB if stay < Q(1,2) else 1-idleB)/2))
        receiver = Q(1,2)+(2*d-(a+b)/2)*d/4
        other = Q(1,2)+d*d/4
        base = Q(3,5)*receiver+Q(4,25)*(other-Q(1,10))-listen
        baselines.append(base)
        gains.append(gain)
    # Independent blocks each pay the full fee. The two nonzero gross
    # gains occur on lower-demand and higher-demand switches to XOR.
    loss,win = zip(*wins)
    u = max(A)*d*Q(3,20)
    v = -min(B)*d*Q(3,20)
    assert u > 0 and -max(B)*d*Q(3,20) > fee
    assert 0 < min(win) <= max(win) < Q(1,2)
    variance = max(loss)*u*u+max(win)*v*v
    margin = min(gains)-fee
    assert variance/(10**5*margin**2) < Q(1,100)
    print('independent failure bound',float(variance/(10**5*margin**2)))
    for g in sizes:
        cost = fee/g if g else 0
        lo = min(baselines)/(min(baselines)+max(gains)-cost)
        hi = max(baselines)/(max(baselines)+min(gains)-cost)
        assert 1 < relative(hi,10**6)[0] <= relative(lo,10**6)[1] < 1+Q(22,10**9)
        # Bracket first N with twice the neutral chance, in trillions.
        left,right = 1,200
        while right-left > 1:
            mid = (left+right)//2
            if relative(lo,mid*10**12)[1] < 2:
                left = mid
            else:
                right = mid
        assert relative(lo,left*10**12)[1] < 2 < relative(hi,right*10**12)[0]
        print(stay,g,float(relative(lo,10**6)[1]-1),left,right)
    print('loss/win range',[(float(min(w)),float(max(w))) for w in zip(*wins)])


if __name__ == '__main__':
    check(Q(9,10))
    check(Q(1,10))
