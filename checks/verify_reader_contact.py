"""Joint changes of contact duration and response tables in a two-reader game."""
from math import lcm
from verify_reader_consult import Q, reading

K = 4
m,j = Q(2,5),Q(4,25)
data = {(s,r):reading(Q(1,2),s,r,Q(1,10**8),Q(4,10**13))
        for s in range(4) for r in range(16)}
unit = lcm(1000,*(x.denominator for row in data.values() for x in row))
base = int((Q(2,5)+data[0,12][0])*unit)
table = {k:tuple(int(x*unit) for x in row) for k,row in data.items()}


def hits(a,b):
    n = sum(any((i-phase)%K < b for i in range(a)) for phase in range(K))
    assert n == (min(K,a+b-1) if a*b else 0)
    return Q(n,K)


def alternatives(lo,hi,price,bonus=lambda a,b: 0,joint=j):
    def payoff(a,b,s,r):
        z = hits(a,b)
        value,send,listen = table[s,r]
        delta = value-table[0,12][0]
        return (z*joint*(base+delta)+bonus(a,b)*unit-send-(a-lo)*price*unit,
                z*(joint*base+(1-m)*delta)+bonus(b,a)*unit-listen-(b-hi)*price*unit)
    first,second = range(lo,K+1),range(hi,K+1)
    scores = {(a,b,s,r):payoff(a,b,s,r) for a in first for b in second
              for s,r in table}
    def better(k):
        a,b,s,r = k
        for x in first:
            for y in range(4):
                v = x,b,y,r
                if scores[v][0] > scores[k][0]:
                    yield v
        for x in second:
            for y in range(16):
                v = a,x,s,y
                if scores[v][1] > scores[k][1]:
                    yield v
    return scores,better


def run(lo,hi,price,start=None):
    scores,better = alternatives(lo,hi,price)
    todo = [start or (lo,hi,0,12)]
    graph = {}
    while todo:
        k = todo.pop()
        if k not in graph:
            graph[k] = set(better(k))
            todo.extend(graph[k])
    ends = sorted(k for k in graph if not graph[k])
    stable = sorted(k for k in scores if next(better(k),None) is None)
    left = set(graph)
    while left:
        dead = {k for k in left if left.isdisjoint(graph[k])}
        if not dead:
            break
        left -= dead
    print(lo,hi,price,start,len(graph),len(left),ends)
    return ends,stable,len(left)


if __name__ == '__main__':
    for lo,hi in ((0,0),(1,0),(0,1),(1,1)):
        for price in (Q(1,100),Q(2,100)):
            ends,stable,cycles = run(lo,hi,price)
            active = [(a,K+1-a,2,14) for a in range(1,K+1)]
            assert not cycles
            assert ends == (active if lo+hi and price == Q(1,100) else [(lo,hi,0,12)])
            assert [v for v in stable if v[2]] == (active if price == Q(1,100) else [])
    for a,b in ((1,0),(0,1),(1,1)):
        ends,stable,cycles = run(0,0,Q(1,100),(a,b,0,12))
        assert not cycles and [k for k in ends if k[2]] == active
        assert all(k[0:2] == (0,0) for k in ends if not k[2])
        assert (ends == active) == bool(a*b)
