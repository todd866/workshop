"""Exact first-passage costs, times and absorption with nonrenewing backup."""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations
from verify_transfer_rewire import states, bad, graph, edges, returns


def solve(a, n):
    original = [row[:] for row in a]
    for i in range(n):
        p = a[i][i]
        assert p
        a[i] = [x/p for x in a[i]]
        for j in range(n):
            if j != i and a[j][i]:
                a[j] = [x-a[j][i]*y for x,y in zip(a[j], a[i])]
    answer = [row[n:] for row in a]
    for row in original:
        for k,rhs in enumerate(row[n:]):
            assert sum(c*answer[j][k] for j,c in enumerate(row[:n]) if c) == rhs
    return answer


@lru_cache(None)
def passage(law, cap):
    # Three credits per unit. Final columns give waiting time and deficit law.
    n = cap+1
    mat = []
    for b in range(n):
        row = [Q(0)]*(n+8)
        row[b] = row[n] = Q(6)
        for d in law:
            if b+d < 0:
                row[n-(b+d)] += 1
            else:
                row[min(cap,b+d)] -= 1
        mat.append(row)
    t,*p = solve(mat,n)[0]
    assert t >= 1 and sum(p) == 1 and min(p) >= 0
    return t, p


def check():
    maps = [[edges.index((p[i],p[j])) for i,j in edges] for p in permutations(range(4))]
    orbit = {g:min(tuple(sorted(p[i] for i in g)) for p in maps) for g in states}
    weights = Counter(orbit.values())
    rows = {}
    for g in states:
        law = tuple(sorted(v//3 for v in returns(g)))
        assert all(v%3 == 0 for v in returns(g)) and sum(law) == 18
        assert sum(Q(19,20)**v for v in law) < 6
        assert (min(law)<0) == bool(bad[g])
        moves = Counter()
        for h,w in graph[g].items():
            moves[orbit[h]] += w
        assert rows.setdefault(orbit[g], (law,moves)) == (law,moves)
    active = [g for g,(law,moves) in rows.items() if min(law)<0]
    def avg(v):
        return Q(sum(weights[g]*v[g] for g in active),216)
    summary = {}
    for cap in (0,1,2,3,4,5,6,7,10,14,21,28):
        data = {g:passage(rows[g][0],cap) for g in active}
        # Expected rounds to protection with unrestricted backup.
        a = [[Q(36*int(g==j)-rows[g][1][j]) for j in active]+[36*data[g][0]]
             for g in active]
        t = avg(dict(zip(active,[x[0] for x in solve(a,len(a))])))
        # Fixed-point bounds on success before backup exhaustion.
        scale = 10**18
        lo,hi = [],[]
        for b in range(76):
            for bounds,up in ((lo,False),(hi,True)):
                cur = dict.fromkeys(rows,scale)
                for g in active:
                    v = Q(sum(p*sum(w*bounds[b-d][j] for j,w in rows[g][1].items())
                            for d,p in enumerate(data[g][1],1) if d<=b and p),36)
                    cur[g] = -(-v//1) if up else v//1
                bounds.append(cur)
        def prob(b):
            low,high = Q(avg(lo[b]),scale),Q(avg(hi[b]),scale)
            assert high-low < Q(1,10**14)
            return round(float(low),7)
        summary[cap] = t, prob(75)
        print(3*cap, float(t), prob(7),prob(28),prob(75))
    assert summary[0][0] == summary[1][0] == summary[2][0] < summary[3][0]
    assert summary[2][1] == 0.0821999 and summary[3][1] == 0.0612072
    assert 199000000 < summary[28][0] < 200000000


if __name__ == "__main__":
    check()
