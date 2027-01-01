"""Deterministic carrier walks. All selection inequalities use exact integers."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, prod


def coefficients(a, b, c):
    # Coefficients of (1+z)^a (1+2z)^b (1+4z)^c by log differentiation.
    n, u, v = a+b+c, a+2*b+4*c, 6*a+10*b+12*c
    x, y, z = 1, 0, 0
    yield x
    for i in range(n):
        num = (u-7*i)*x+(v-14*(i-1))*y+8*(n-i+2)*z
        w, rem = divmod(num, i+1)
        assert rem == 0 and w > 0
        x, y, z = w, x, y
        yield x


def count(n):
    # Sum over all marked focal positions and d specialist neighbours.
    # Each specific assignment occurs n*C(n-1,d) times by symmetry.
    vertices = [[0]*n for _ in range(3)]
    pulses = [0]*n
    for m in range(1, n+1):
        words = factorial(n)//factorial(n-m)
        shapes = [(n-m+1, m-1, 0)]+[(n-m, m-i, i) for i in range(m+1)]
        for shape in shapes:
            for j, number in enumerate(shape):
                if not number:
                    continue
                others = list(shape)
                others[j] -= 1
                for d, w in enumerate(coefficients(*others)):
                    vertices[j][d] += words*number*w
                    if j == 2 and shape[2] == m:
                        # Only one of the m full sites receives the carrier.
                        pulses[d] += words*w
    out = {}
    for d, (a,b,c) in enumerate(zip(*vertices)):
        mult = n*comb(n-1,d)
        for q in (1,2):
            z, zr = divmod(a+q*b+q*q*c, mult)
            l, lr = divmod(q*q*pulses[d], mult)
            assert zr == lr == 0
            out[d,q] = z, l
    for d in range(1,n):
        assert out[d,1][0] == out[d-1,2][0]
    return out


def rate(zl, n):
    z, l = zl
    return F(n*l, 2*(z-1))


def scan(n):
    table = count(n)
    rows = [(rate(table[d,1], n), rate(table[d,2], n)) for d in range(n)]
    inc = [b-a for a,b in rows]
    group = rows[-1][1]-rows[0][0]
    # Within-group comparison holds the whole group's composition fixed.
    within = [rows[s-1][1]-rows[s][0] for s in range(1,n)]
    print(n, 'ordinary, specialist, group gain, min/max focal gain, max within',
          *(round(float(x),9) for x in
            (rows[0][0],rows[-1][1],group,min(inc),max(inc),max(within))))
    return rows, inc, group, within

def neighbours(state, q):
    # The first neighbour of a nonempty configuration is its unique pop.
    v, ports, piles = state
    n = len(q)
    def change(xs,i,x):
        return xs[:i]+(x,)+xs[i+1:]
    if v in ports:
        i = ports.index(v)
        tail = piles[i][:-1]
        yield (i, ports if tail else change(ports,i,-1), change(piles,i,tail))
    elif ports[v] == -1:
        # Empty-carrier exchange graph is a path for these checks.
        for w in (v-1,v+1):
            if 0 <= w < n:
                yield (w, ports, piles)
    if len(piles[v]) < 2:
        for w in range(n):
            if ports[v] == w or (ports[v] == -1 and w not in ports):
                for t in range(q[v]):
                    yield (w,change(ports,v,w),change(piles,v,piles[v]+(t,)))


def graph(q):
    n = len(q)
    blank = lambda v: (v,(-1,)*n,((),)*n)
    first = blank(1),blank(0)
    todo = [first[1]]
    net = {}
    while todo:
        s = todo.pop()
        if s in net:
            continue
        net[s] = tuple(neighbours(s,q))
        assert len(net[s]) == len(set(net[s]))
        todo.extend(net[s])
    assert sum(map(len,net.values())) == 2*(len(net)-1)
    assert all(s in net[w] for s in net for w in net[s])
    return net, first


def move(net, rings, incoming, s, p, reverse=False):
    v = s[0]
    ports = net[s]
    if len(s[2][v]) == 1:
        # Moving backwards, incoming here is the outgoing port to undo.
        if reverse and incoming == ports[0]:
            p[v] = (p[v]-1) % rings[v]
        if p[v] % 2:
            ports = ports[:1]+ports[:0:-1]
    j = ports.index(incoming)
    out = ports[(j+(-1 if reverse else 1)) % len(ports)]
    if not reverse and len(s[2][v]) == 1 and out == ports[0]:
        p[v] = (p[v]+1) % rings[v]
    return out


def play(net, first, rings, initial):
    p = list(initial)
    a, s = first
    arcs = set()
    pulses = Counter()
    ticks = Counter()
    order = []
    for _ in range(2*(len(net)-1)):
        assert (a,s) not in arcs
        arcs.add((a,s))
        v, _, piles = s
        if len(piles[v]) == 2:
            assert len(net[s]) == 1 and all(len(x) in (0,2) for x in piles)
            pulses[v] += 1
            order.append(s)
        old = p.copy()
        out = move(net,rings,a,s,p)
        rev = p.copy()
        assert move(net,rings,out,s,rev,True) == a and rev == old
        if len(piles[v]) == 1 and out == net[s][0]:
            ticks[v] += 1
        a, s = s, out
    assert (a,s) == first
    assert p == [(x+ticks[i]) % rings[i] for i,x in enumerate(initial)]
    return pulses, tuple(ticks[i] for i in range(len(rings))), tuple(order)


def verify():
    total = 0
    for n in range(2,5):
        table = count(n)
        for q in product((1,2),repeat=n):
            net, first = graph(q)
            for p in ((0,)*n,tuple(range(1,n+1))):
                bell, ticks, order = play(net,first,(7,)*n,p)
                for i in range(n):
                    assert (len(net),bell[i]) == table[sum(q)-n-(q[i]-1),q[i]]
                assert min(ticks)>0 and sum(bell.values())==len(order)
                total += len(net)*2-2
    print("directed transitions checked",total)
    q=(2,2,2)
    net, first=graph(q)
    _,ticks,order=play(net,first,(7,)*3,(0,)*3)
    print("three specialists",len(net),ticks,len(order))
    assert (len(net),ticks,len(order)) == (945,(138,)*3,492)
    rings = (5,7,11)
    mark = (0,0,0)
    seen = set()
    orders = set()
    public = set()
    for _ in range(prod(rings)):
        assert mark not in seen
        seen.add(mark)
        _,steps,events = play(net,first,rings,mark)
        assert steps == ticks
        # Record site and loop size at each pulse, discarding tags.
        public.add(tuple((v,sum(w >= 0 for w in ports)) for v,ports,_ in events))
        orders.add(tuple(piles for _,_,piles in events))
        mark = tuple((a+b)%m for a,b,m in zip(mark,steps,rings))
    assert mark == (0,0,0) and len(public) == 1 and len(orders) == prod(rings)
    print("return phases, pulse orders without and with tags:", len(seen), len(public), len(orders))
    assert sum(m == 3 for v,m in next(iter(public))) == 384
    # Destroy the phase separation by equal periods dividing the increment.
    assert all(t % 3 == 0 for t in ticks)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
    for n in [2,3,4,8,12,16,24,32,48,64]:
        rows, inc, group, within = scan(n)
        if n >= 8:
            for i,(x,y) in enumerate(rows):
                assert 0 < x <= F(3,2) and 0 < y <= F(3,2)
                assert y-x+F(3,200)-F(3,40) < -F(1,100)
                assert (group+y-x)/2-F(3,200)-F(3,40) > F(1,200)
            assert min(inc)>0 and max(inc)<F(1,20)
            assert group > F(19,100)
            assert 0 <= min(within) <= max(within)<F(1,40)
