"""Exact decision value at every breakpoint of an equal-sharing contract."""
from collections import defaultdict
from fractions import Fraction as Q
from verify_transfer_pivotal import audit, many, improve


def analyse(events):
    groups = defaultdict(list)
    for i,j,net in events:
        # Pair's savings, multiplied by 115, at no pooling and full pooling.
        groups[i,j].append((-115*(i+j), -2*net))
    lines = [v for rows in groups.values() for v in rows]
    totals = [tuple(map(sum,zip(*rows))) for rows in groups.values()]
    cuts = {Q(0),Q(1)}
    for a,b in lines+totals:
        if a*b < 0:
            cuts.add(Q(a,a-b))

    def value(f):
        def best(options):
            return sum(max(0,a*(f.denominator-f.numerator)+b*f.numerator)
                       for a,b in options)
        return Q(best(lines)-best(totals),115*len(events)*f.denominator)

    knots = sorted(cuts)
    vals = [value(f) for f in knots]
    assert min(vals) == vals[0] == 0
    # Check linearity in every interval against its midpoint.
    for a,b in zip(knots,knots[1:]):
        assert 2*value((a+b)/2) == value(a)+value(b)
    print("offers groups knots", len(events),len(groups),len(knots))
    print("first positive after",knots[next(i for i,v in enumerate(vals) if v)-1])
    print("max", max(vals), "at", [f for f,v in zip(knots,vals) if v==max(vals)])
    print("samples",[(str(f),str(value(f))) for f in
          [Q(0),Q(1,4),Q(1,2),Q(3,4),Q(9,10),Q(1)]])
    print("decreasing segments",sum(a>b for a,b in zip(vals,vals[1:])),flush=True)


rows = []
assert improve(many,115,capture=rows) == (533,188442,2335,115)
offers = []
audit(rows,lambda i,j,n: offers.append((i,j,n)))
assert len(offers)==400
analyse(offers)
mutual = [(i,j,n) for i,j,n in offers if max(i,j)<0]
assert len(mutual)==24
analyse(mutual)
