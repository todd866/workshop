"""A temporary, contested parcel. Return to the ordinary game at any revision."""
from verify_reader_contact import Q, K, j, alternatives

start = (0,0,0,12)
active = {(a,K+1-a,2,14) for a in range(1,K+1)}


def share(a,b):
    # Twice the winning count over all parcel slots and relative phases.
    wins = sum(2-int((slot-phase)%K < b)
               for slot in range(a) for phase in range(K))
    assert wins == a*(2*K-b)
    return Q(wins,2*K*K)


def graph(p,c,q):
    states,better = alternatives(0,0,c,lambda a,b:p*share(a,b),q)
    return {k:set(better(k)) for k in states}


def basin(edges,targets):
    # Least set from which every maximal improving path ends in targets.
    safe = {k for k in targets if not edges[k]}
    while True:
        more = {k for k,v in edges.items() if v and v <= safe} - safe
        if not more:
            return safe
        safe.update(more)


def deadline(edges,safe):
    # A terminal state waits out any remaining pulse time.
    assert all(edges[k] <= safe for k in safe)
    layer = {start}
    for step in range(len(edges)+1):
        if not layer:
            return step
        if any(not edges[k] for k in layer):
            return None
        layer = {v for k in layer for v in edges[k]} - safe
    return None


if __name__ == '__main__':
    for c,q in [(Q(1,100),j),(Q(1,50),j),(Q(1,100),Q(0))]:
        home = graph(Q(0),c,q)
        safe = basin(home,active)
        if safe:
            assert safe == {k for k in home if k[0]*k[1] > 0}
        else:
            shut = {k for k in home if k[:2] == (0,0)}
            assert basin(home,shut) == set(home)
        for p in (Q(1,25),Q(1,20),Q(1,10)):
            edges = graph(p,c,q)
            assert bool(edges[start]) == (p > K*c)
            bound = deadline(edges,safe)
            print(p,c,q,len(safe),len(edges[start]),bound)
            if c == Q(1,100) and q == j:
                assert len(safe) == 1024
                assert bound == (17 if p > K*c else None)
                # Freeze both response tables during the pulse.
                widths = {k:{v for v in vs if v[2:] == k[2:]} for k,vs in edges.items()}
                short = deadline(widths,safe)
                assert short == (5 if p > K*c else None)
                if p > K*c:
                    assert any(edges[k] & safe for k in edges[start])
            else:
                assert not safe and bound is None
