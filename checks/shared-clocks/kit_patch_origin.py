"""One-edit invasion and drift, checked on all 1,120 eight-stroke programmes."""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from kit_patch import RULES, X, IDLE, tables, law, payoff

RAW = (0,1,0,1)
PARTIAL = (0,0,0,1)
START = (1,0,0,1,0,1,0,1)
TRAPPED = (1,1,0,1,0,0,1,0)
FLAT = (1,0,0,1,1,1,0,0)
ALT = (0,1)*4


def runs(word):
    return sum(x < word[i-1] for i,x in enumerate(word))


@lru_cache(maxsize=None)
def strategy(g):
    word, rule = g
    return law(len(word)//2, runs(word), rule)


def proposals(g):
    word, rule = g
    for i in range(4):
        yield word, rule[:i]+(1-rule[i],)+rule[i+1:]
    for i,x in enumerate(word):
        for j,y in enumerate(word):
            if x < y:
                w = list(word)
                w[i], w[j] = w[j], w[i]
                yield tuple(w), rule


@lru_cache(maxsize=None)
def advantages(new, old):
    x, y = new[0], old[0]
    return tuple(payoff(new,t,y)-payoff(old,x,u) for t,u in ((y,y),(x,y),(x,x)))


@lru_cache(maxsize=None)
def representative(g):
    w, rule = g
    words = (w, tuple(1-x for x in w))
    return min(v[i:]+v[:i] for a in words for v in (a,a[::-1]) for i in range(8)), rule


def solve(rows, size):
    # After multiplying by the number of colonies, a successful mutation
    # has weight size and a neutral one has weight 1 (0 under strict selection).
    edges = {}
    for g, (wins, ties) in rows.items():
        out = Counter()
        for dest, weight in ((wins, size), (ties, int(size>1))):
            for h, n in dest.items():
                out[h] += weight*n
        edges[g] = +out
    target = {g for g in rows if strategy(g)[0] == 1}
    assert all(set(edges[g]) <= target for g in target)
    can = target.copy()
    while True:
        more = {g for g in rows if can.intersection(edges[g])} - can
        if not more:
            break
        can.update(more)
    active = sorted(can-target)
    matrix = []
    for g in active:
        out = edges[g]
        matrix.append([F((sum(out.values()) if h==g else 0)-out[h]) for h in active]
                      + [F(sum(out[h] for h in target))])
    for i in range(len(matrix)):
        pivot = next(j for j in range(i,len(matrix)) if matrix[j][i])
        matrix[i], matrix[pivot] = matrix[pivot], matrix[i]
        row = matrix[i] = [v/matrix[i][i] for v in matrix[i]]
        for j, old in enumerate(matrix):
            if i!=j and old[i]:
                matrix[j] = [x-old[i]*v for x,v in zip(old,row)]
    ans = {g:F(int(g in target)) for g in rows}
    ans.update((g,row[-1]) for g,row in zip(active,matrix))
    return ans


def drift_rows(original):
    """Verify the two-state reduction without assuming symmetry of the words."""
    a = representative((START, PARTIAL))
    b = representative((TRAPPED, PARTIAL))
    alt = representative((ALT, PARTIAL))
    seen = Counter()
    for g, (wins, ties) in original.items():
        word, rule = g
        if rule == IDLE:
            assert not wins and all(y[1] == IDLE for y in ties)
        if rule != PARTIAL or runs(word) < 3:
            continue
        rep = representative(g)
        seen[rep] += 1
        idle = (word, IDLE)
        assert idle in wins
        others = [representative(y) for y in wins if y != idle]
        tied = Counter(map(representative, ties))
        if rep == a:
            assert others == [alt] and tied == {a:2,b:3}
        elif rep == b:
            assert not others and tied == {a:6,b:2}
        else:
            assert rep == alt and others == [representative((ALT,X))] and not ties
    assert seen == {a:16,b:8,alt:2}
    assert strategy(a) == strategy(b) == (F(1,2), F(3,16), F(3,16))


def examine():
    words = [tuple(int(x>0) for x in word) for word in tables(4)]
    pop = [(w,r) for w in words for r in RULES]
    route = [(START, RAW),(START, PARTIAL),(ALT, PARTIAL),(ALT, X)]
    assert Counter(zip(FLAT,FLAT[1:]+FLAT[:1]))=={(0,0):2,(0,1):2,(1,0):2,(1,1):2}
    assert route[0] in set(proposals((FLAT,RAW)))
    assert strategy((FLAT,RAW))==strategy(route[0])
    for g, new in zip(route, route[1:]):
        assert new in set(proposals(g))
        assert min(advantages(strategy(new),strategy(g))) > 0
        print("path", advantages(strategy(new),strategy(g)))
    rows = {}
    totals = Counter()
    original = {}
    for g in pop:
        wins, ties = [], []
        offered = list(proposals(g))
        assert len(set(offered)) == len(offered) == 20
        for new in offered:
            ds = advantages(strategy(new),strategy(g))
            if ds[0] > 0:
                assert min(ds)>0
                wins.append(new)
            elif ds[0] == 0:
                assert strategy(new)==strategy(g) and max(map(abs,ds)) == 0
                ties.append(new)
        original[g] = wins,ties
        reduced = tuple(Counter(map(representative, dest)) for dest in (wins,ties))
        assert rows.setdefault(representative(g),reduced)==reduced
        totals.update(wins=len(wins), ties=len(ties), losses=20-len(wins)-len(ties))
    assert totals==dict(wins=5600,ties=11200,losses=5600)
    drift_rows(original)
    print(len(pop),len(rows),totals)
    for size in (1,4,10,100):
        # size 1 here codes the strict tie policy, not a physical ring size.
        answer = solve(rows,size)
        p = {g:answer[representative(g)] for g in pop}
        for g,(wins,ties) in original.items():
            assert 0 <= p[g] <= 1
            assert size*sum(p[h]-p[g] for h in wins) + (size>1)*sum(p[h]-p[g] for h in ties) == 0
        assert all(p[w,IDLE]==0 for w in words)
        uniform = sum(p.values())/len(pop)
        print("strict" if size==1 else size,"uniform",float(uniform),"start",p[route[0]])
        pa, pb = p[START,PARTIAL], p[TRAPPED,PARTIAL]
        if size == 1:
            assert uniform==F(8203583221,95001984000)
            assert p[route[0]]==pa==F(1,4)
            assert p[TRAPPED,RAW]==pb==0
            assert p[FLAT,RAW]==0
        else:
            assert pa==F(size+6,4*size+30) and pb==F(6,4*size+30)
            assert p[FLAT,RAW]>=F(1,20**4*size)
            if size==10:
                assert p[FLAT,RAW]==F(305863,1993390)
                assert F("0.11320") < uniform < F("0.11322")
        print("flat raw",p[FLAT,RAW],float(p[FLAT,RAW]))
        print("partial rule",pa,pb)
        print("three runs",Counter(p[w,RAW] for w in words if runs(w)==3))


if __name__ == "__main__":
    examine()
