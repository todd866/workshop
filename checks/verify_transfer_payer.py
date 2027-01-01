"""Check the payer's best reply against direct path-by-path income."""
from fractions import Fraction as F
from verify_transfer_precharge import intake, encounter, paths, T
from verify_transfer_bond import pairs, draw

price = F(25, 256)


def focal(f):
    return [sum(f**sum(a)*(1-f)**(3-sum(a))*intake(0,j,a)[0]/2
                for a in paths) for j in T]


def transition(x, f, q, r):
    loose = [0]*3
    out = dict.fromkeys(pairs, 0)
    for i,j in pairs:
        for path in paths:
            prob = x[i,j]*f**sum(path)*(1-f)**(3-sum(path))
            a,b = intake(i,j,path)
            k = max(a,b)
            bond = {5:q, 6:r}.get(k,0)
            dest = tuple(sorted(encounter(i,j,path)))
            out[dest] += prob*bond
            for t in dest:
                loose[t] += prob*(1-bond)/2
    u = sum(loose)
    for pair, v in draw(loose).items():
        out[pair] += v/u
    return out, [a/u for a in loose]


def reply(x, f, q, r):
    out, pool = transition(x,f,q,r)
    assert sum(out.values()) == sum(pool) == 1
    e,m,l = pool
    assert l <= e and m <= 2*e
    p = 1-2*f
    pay = focal(f)
    outside = sum(a*b for a,b in zip(pay,pool))
    five, six = pay[1]-outside, pay[2]-outside
    assert five == f*((3-p)*e-2*p*l)/4
    assert six-five == f*p/2
    assert 3*f*f/8 <= five <= six <= F(3,8)
    return five, six


if __name__ == "__main__":
    uniform = draw([F(1,3)]*3)
    f = F(1,4)
    for i in range(24):
        for j in range(24):
            q,r = F(i,23), F(j,23)
            five,six = reply(uniform,f,q,r)
            assert six > price
            if j == 23:
                assert (five-price)*(1152-184*q-72)*256 == 40*(23*q-11)
    for n in range(51):
        for pair in pairs:
            x = {k:F(k == pair) for k in pairs}
            for q,r in ((0,0),(1,0),(0,1),(1,1)):
                reply(x,F(n,100),q,r)
    print("1800 exact checks")
    counts = [0]*4
    for i in range(1,20):
        for j in range(1,20-i):
            x = draw([F(i,20), F(j,20), F(20-i-j,20)])
            options = [reply(x,f,q,1) for q in (0,1)]
            assert min(b for a,b in options) > price
            gains = [a for a,b in options]
            counts[int(gains[0] < price)+2*int(gains[1] > price)] += 1
    print("neither, only six-only, only both, both policies", counts)
    for first in (0,1):
        changed,_ = transition(uniform,f,first,1)
        for q in (0,1):
            five,six = reply(changed,f,q,1)
            assert five < price < six
            print("after one",first,q,five-price)
        x = draw([1/3]*3)
        for t in range(6):
            gains = []
            for q in (0,1):
                out,pool = transition(x,.25,q,1)
                pay = focal(.25)
                gains.append(pay[1]-sum(a*b for a,b in zip(pay,pool)))
            print(first,t,[round(a,6) for a in gains])
            x,_ = transition(x,.25,first,1)
