"""Exact clock intervals and finite two-port competitions. Python 3.10+."""
from fractions import Fraction as F
from contextlib import redirect_stdout
from io import StringIO
from heapq import heappop, heappush
from random import Random

with redirect_stdout(StringIO()):
    import clock_ray_write as source

# Units are 1/100000 slow time. Inclusive endpoints, rounded outwards.
boxes = {
    10: ((26754,26790),(43737,43813),(23407,23414),(54028,54037)),
    8: ((23678,23707),(36594,36652),(18266,18273),(40636,40643)),
}
gap = 100


def exp_bounds(x):
    # Alternating expansion of exp(-x) for 0 <= x < 1.
    assert 0 <= x < 1
    term = total = F(1)
    for k in range(1,18):
        term *= -x/k
        total += term
    return total, total-term


def verify_box(price):
    d = F(price,100)
    rows = (source.births(d,F(1,2),source.H,True)[:2] +
            source.births(d,F(1),(source.I,source.I),False)[:2])
    assert len(rows)==4
    for (low,high),(l,h) in zip(rows,boxes[price]):
        assert exp_bounds(F(h,100000))[1] < low <= high < exp_bounds(F(l,100000))[0]


def bounds(price,n):
    # n+1 potential sites from the right-hand founder. The last is exposed.
    (a,A),(b,B),(c,C),(d,D) = boxes[price]
    assert c <= C < a <= A < b <= B < d <= D
    definite = possible = 1
    for k in range(1,n+1):
        h_wins = gap+(n-k+1)*A+(k-1)*B < (n-k)*c+k*d
        i_wins = gap+(n-k)*C+k*D < (n-k+1)*a+(k-1)*b
        assert not (h_wins and i_wins)
        definite += h_wins
        possible += not i_wins
    return definite,possible


def direct(price,high,farthest,ring=False,seed=None,width=100,layers=1000):
    # First arrival wins. A paired site is True. The two endpoint runs make
    # the selected strategy as late (high=True) or as early as possible.
    rng = Random(seed)
    def delay(h,j):
        lo,hi = boxes[price][(0 if h else 2)+j]
        return rng.randint(lo,hi) if seed is not None else (hi if h==high else lo)
    def start(h):
        return rng.randint(0,gap) if seed is not None else gap*int(h==high)
    # If farthest is None, start a ring with exactly one independent site.
    state = []
    for i in range(width):
        h = i==farthest if farthest is not None else i!=0
        state.append((start(h),h))
    out = [sum(h for _,h in state)]
    for _ in range(layers):
        after = [None]*(len(state)+int(not ring))
        for i,(t,h) in enumerate(state):
            for j in (0,1):
                target = (i+j)%len(after)
                time = t + delay(h,j)
                old = after[target]
                if old is None or time < old[0] or (time == old[0] and h!=high):
                    after[target] = (time,h)
        state = after
        out.append(sum(h for _,h in state))
    return out


def queue(price,width,depth,seed,ring):
    # Independently cross-check row-order resolution by a single global
    # event queue. Delays belong to the occupied site and type.
    rng = Random(seed)
    data = {}
    for n in range(depth):
        for i in range(width+(0 if ring else n)):
            for h in (False,True):
                data[n,i,h] = [rng.randint(*boxes[price][(0 if h else 2)+j])
                               for j in (0,1)]
    roots = [(rng.randint(0,gap),bool(rng.randrange(2))) for _ in range(width)]
    heap, actual = [],{}
    for i,(t,h) in enumerate(roots):
        heappush(heap,(t,0,i,h))
    while heap:
        t,n,i,h = heappop(heap)
        if (n,i) in actual:
            continue
        actual[n,i] = (t,h)
        if n < depth:
            for j,dt in enumerate(data[n,i,h]):
                heappush(heap,(t+dt,n+1,(i+j)%width if ring else i+j,h))
    expected = {(0,i):pair for i,pair in enumerate(roots)}
    for n in range(1,depth+1):
        for i in range(width+(0 if ring else n)):
            events = []
            for j in (0,1):
                parent = (i-j)%width if ring else i-j
                if (n-1,parent) in expected:
                    t,h = expected[n-1,parent]
                    events.append((t+data[n-1,parent,h][j],h))
            expected[n,i] = min(events)
    assert actual == expected
    return len(actual)


def retention():
    # Corrected-energy and sinusoid bounds used in the fixed-contact proof.
    eps,U = source.eps,source.U
    assert exp_bounds(F(124,1000))[1] < U
    assert F(1,1)/(F(223,100)-eps/2) < F(45,100)
    assert F(124,1000)+eps/2 < F(125,1000)
    assert source.wa > F(223,100)**2 and source.wb < F(225,100)**2
    assert 2*source.A*(U-10*eps) > (F(24,100)*F(225,100))**2
    assert F(51,1000)-F(51,1000)**3/6 > F(5,100)
    assert F(225,100)*F(95,100)+2*F(51,1000) < 3
    assert F(102,1000)/F(223,100) < F(5,100)
    assert F(5,100)*F(225,100)+F(51,1000) < F(17,100)
    assert exp_bounds(F(53,100))[0] > F(1,2)
    bins = (gap+1000*boxes[10][1][1])//14000+1
    assert bins == 3130 and 378726-1 > bins*120
    assert 14000 + 12500 < boxes[10][0][0]
    print('simultaneous active paired sites, at least',121)


if __name__ == '__main__':
    retention()
    for price in boxes:
        verify_box(price)
        rows = [bounds(price,n) for n in range(1001)]
        lo,hi = zip(*rows)
        for high,expected in ((True,lo),(False,hi)):
            assert tuple(direct(price,high,99)) == expected
        print('price',price,'hundredths, paired front',rows[-1],
              'paired total',sum(lo),sum(hi),'out of',sum(range(100,1101)))
        target = (754,758,378726,380692) if price==10 else (426,431,214427,217232)
        assert (*rows[-1],sum(lo),sum(hi)) == target
    for high in (False,True):
        inner = direct(10,high,98,layers=30)
        assert inner == [1]*10+[0]*21
        ring = direct(10,high,None,ring=True)
        assert max(ring[908:]) == 0
        print('inner last layer',9,'ring first all independent',ring.index(0))
    tested = sum(queue(p,12,40,s,wrap) for p in boxes for s in range(8)
                 for wrap in (False,True))
    print('queue cross-check, sites',tested)
