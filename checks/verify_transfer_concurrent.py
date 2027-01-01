"""Concurrent edits with simultaneous exclusion, counted over labelled readers."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, prod
from verify_transfer_maintenance import states, bad, graph, edges, returns, solve, passage

maps = [[edges.index((p[i], p[j])) for i,j in edges] for p in permutations(range(4))]
orbit = {g:min(tuple(sorted(p[i] for i in g)) for p in maps) for g in states}
weights = Counter(orbit.values())
active = [g for g in weights if bad[frozenset(g)]]
law = {g:tuple(sorted(v//3 for v in returns(g))) for g in active}
free = {i:{j for j in range(12) if sum(a!=b for a,b in zip(edges[i],edges[j])) == 1}
        for i in range(12)}


def count(g, k):
    # At most four readers can propose any given empty route. Use twelve
    # equally likely tie tokens per vacancy (divisible by 1, 2, 3 and 4).
    out = [Counter(),Counter()]
    empty = sorted(set(range(12))-set(g))
    for chosen in combinations(g, k):
        options = [sorted(free[i].intersection(empty)) for i in chosen]
        for props in product(*[[-1]+a for a in options]):
            w = prod(4-len(a) for a,j in zip(options,props) if j == -1)
            if w == 0:
                continue
            claims = [[i for i,x in zip(chosen,props) if x == j] for j in empty]
            for mode in (0,1):
                groups = [a if len(a)==1 or (mode and a) else [-1] for a in claims]
                mass = w*prod(12//len(a) for a in groups)
                for winners in product(*groups):
                    child = set(g)
                    for i,j in zip(winners,empty):
                        if i >= 0:
                            child.remove(i)
                            child.add(j)
                    out[mode][orbit[frozenset(child)]] += mass
    den = comb(9,k)*4**k*12**3
    assert all(sum(row.values()) == den for row in out)
    return [{j:Q(v,den) for j,v in row.items()} for row in out]


def compare(rows, cap, fee=0):
    data = {g:passage(law[g],cap) for g in active}
    def avg(v):
        return Q(sum(weights[g]*v[g] for g in active),216)
    a = []
    for g in active:
        t,p = data[g]
        a.append([int(g==j)-sum(q*rows[g,min(9,3*d)].get(j,0)
                                 for d,q in enumerate(p,1)) for j in active]+[t])
    time = avg(dict(zip(active,[x[0] for x in solve(a,len(a))])))
    scale = 10**18
    bounds = [[],[]]
    for b in range(226):
        for up,seq in enumerate(bounds):
            cur = dict.fromkeys(weights,scale)
            for g in active:
                v = sum(q*sum(w*seq[b-cost][j] for j,w in rows[g,min(9,3*d)].items())
                        for d,q in enumerate(data[g][1],1) for cost in [3*d+fee*(min(9,3*d)-1)] if cost<=b and q)
                cur[g] = -(-v//1) if up else v//1
            seq.append(cur)
    low,high = [avg(seq[225])/scale for seq in bounds]
    assert 0 <= high-low < Q(1,10**14)
    return round(float(time),3),round(float(low),8)


def check():
    assert all(len(a)==4 for a in free.values())
    assert all({p[j] for j in free[i]} == free[p[i]] for p in maps for i in free)
    assert all(tuple(sorted(returns(g))) == tuple(sorted(returns(orbit[g]))) for g in states)
    kernels = [{},{}]
    for g in weights:
        for k in (1,3,6,9):
            a,b = count(g,k)
            if k == 1:
                row = Counter()
                for j,w in graph[frozenset(g)].items():
                    row[orbit[j]] += Q(w,36)
                assert a == b == row
            kernels[0][g,k],kernels[1][g,k] = a,b
    one = {(g,k):kernels[0][g,1] for g in weights for k in (3,6,9)}
    for k in (1,3,6,9):
        for rows in kernels:
            mass = sum(weights[g]*w for g in weights for j,w in rows[g,k].items()
                       if not bad[frozenset(j)])/220
            print("uniform start, fixed attempts",k,"protected after one round",mass,float(mass))
            if k == 1:
                assert mass == Q(1,55)
    for cap in (0,2,3,5):
        base, reject, lottery = (compare(r,cap) for r in [one]+kernels)
        print(3*cap,base,reject,lottery)
        assert base[1] < reject[1] < lottery[1]
        if cap not in (2,3):
            continue
        for rows,limit in zip(kernels, (2 if cap==2 else 1,3)):
            below = compare(rows,cap,limit)[1]
            above = compare(rows,cap,limit+1)[1]
            print("store",3*cap,"last winning fee",limit,below,above)
            assert below > base[1] > above


if __name__ == "__main__":
    check()
