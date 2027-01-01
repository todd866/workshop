"""Bound the successful supply window with private or duplicated observations."""
from verify_reader_overlap import Q, changes, g


def window(rows,q,c,fee,mode):
    def value(B):
        if mode == 'packed':
            if B < g:
                return Q(B,g)*(1-q)
            return ((g-1)*(1-q)+(1-q)**(B-g+1))/g
        if mode == 'balanced':
            k,m = divmod(B,g)
            # Each round is an independent random permutation of recipients.
            return (1-q)**k*(1-Q(m,g)*q) - max(0,1-Q(B,g))
        return (1-q/g)**B - (1-Q(1,g))**B

    def wins(B):
        v = value(B)
        assert 0 <= g*v <= B
        flags = []
        for gain,extra in rows:
            def net(i):
                return v*gain(c,i) - Q(8,10**12) - fee*extra[1-i]
            assert net(0) > 0 or net(1) < 0
            flags.append(net(0) > 0)
        assert flags == sorted(flags,reverse=True)
        return sum(flags)

    outcomes = [wins(B) for B in range(201)]
    assert value(200) < value(199)
    if mode == 'packed':
        # The lower limit is approached from above.
        floor = Q(g-1,g)*(1-q)
        assert sum(floor*gain(c,0) > Q(8,10**12)+fee*extra[1]
                   for gain,extra in rows) == outcomes[-1]
    else:
        assert outcomes[-1] == 0
    # The falling lemma rules out re-entry. For balanced rounds, after
    # the first round each extra parcel only helps the incorrect choice.
    best = max(outcomes)
    def span(j):
        indices = [B for B,w in enumerate(outcomes) if w >= j]
        if not indices:
            return None
        assert indices == list(range(min(indices),max(indices)+1))
        return min(indices),("infinity" if max(indices)==200 else max(indices))
    print(q,c,fee,mode,best,span(1),span(g))
    return best,span(1),span(g)


if __name__ == '__main__':
    rows = list(changes())
    assert len(rows) == g == 10
    for q in (Q(1,20),Q(1,10),Q(1,5)):
        for c,fee in [(Q(0),Q(0)),(Q(0),Q(1,10**10)),(Q(1,10),Q(1,10**10))]:
            for mode in ('random','balanced','packed'):
                result = window(rows,q,c,fee,mode)
                if q == Q(1,20) and c == 0 and fee > 0 and mode == 'random':
                    assert result == (10,(12,87),(20,48))
