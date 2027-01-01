"""Worst local readings over reachable stocks and arbitrary positions."""
from fractions import Fraction as F
from verify_transfer_replay import A,B,probe,events,lines,earn


def support(group):
    stock = {()}
    for i,j in group:
        amounts = {(a,b) for w,a,b,k,l in events[probe[i],probe[j]] if w}
        stock = {tuple(sorted(s+(a,b))) for s in stock for a,b in amounts}
    return stock


stocks = support(A)|support(B)
low = [s for s in stocks if sum(s)<=80]
high = [s for s in stocks if sum(s)>=82]
assert len(low)+len(high)==len(stocks)
print("support",len(low),len(high))


def bounds(w):
    u = sorted(w)
    def dot(x,y):
        return sum(a*b for a,b in zip(x,y))
    return max(dot(u,s) for s in low),min(dot(u,reversed(s)) for s in high)


def run(links):
    steps = {0}|{j%22 for k in links for j in (k,-k)}
    v = [1]+[0]*21
    sep = None
    for n in range(500):
        den = len(steps)**n
        assert sum(v)==den
        a,b = bounds(v)
        if a<b and sep is None:
            sep = (n,F(a,den),F(b,den))
        if 22*a < 81*den <= 22*b:
            return sep,n,F(81*den-22*a,22*den),F(22*b-81*den,22*den)
        v = [sum(v[(i-k)%22] for k in steps) for i in range(22)]
    raise AssertionError(links)


for k in (1,5,6):
    (n,a,b),t,l,h=run({1,k})
    assert n == t == (145 if k==1 else 12)
    print(k,n,float(a),float(b),t,float(l),float(h))


assert len(low)==1442 and len(high)==414
assert (2,)*12+(4,)*2+(6,)*8 in low
assert (2,)*10+(3,)*2+(4,)*2+(6,)*8 in high
for n in range(6):
    w = [(3**n+i)//22 for i in range(22)]
    a,b = bounds(w)
    assert (a,b) == [(6,2),(18,6),(52,18),(110,92),(306,286),(886,904)][n]
    print("rounds, maximal low, minimal high",n,a,b)

v = [1]+[0]*21
for k in (1,3,9,5,7):
    v = [v[i]+v[i-k]+v[(i+k)%22] for i in range(22)]
assert v == [11]*11+[12]+[11]*10
assert bounds(v) == (886,904)
assert min(sum(s) for s in high)==82 and max(sum(s) for s in low)==80
# A disconnected component with one identical receipt list is insufficient.
def histories(group):
    return [{(a,b) for w,a,b,_,_ in events[probe[i],probe[j]] if w} for i,j in group]
options = histories(A)
assert all((4,4) in row for row in options)
assert sum(min(a+b for a,b in row) for row in options[1:])+8 <= 80

edge = lines[probe][0]+14*lines[probe][1]-15*lines[earn][0]
assert F(606,10000)<edge<F(607,10000)
print("gross headroom over no record, per directed transfer",float(edge),float(edge/220))
