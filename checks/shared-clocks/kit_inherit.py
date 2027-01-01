"""Exact finite contest and paid triangle replay. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement, permutations, product
from math import comb, lcm
from kit_load import event

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

LIVE = (Q(2,9), Q(2,9), Q(1,3), Q(1))
BLIND = (Q(2,9),)*4


TRIPLES = list(product(range(3), repeat=3))
BALANCED = [d for d in TRIPLES if sum(d)%3 == 0]
THIRD = (Q(2,9),)*3 + (Q(2,3),)
LOADS = ((3,1),)*3


def production(tags, phase):
    # Replay real moves, including the base reserve. Lists of (phase, payer)
    # record only successful highs. The live chain has one enabled site.
    x = tuple((0,7,(a,2-a)) for a in tags)
    start = x
    ph = [phase]*3
    receipt = [[],[],[]]
    settled = [0]*3
    path = 0
    for _ in range(9):
        assert min(settled) < 3
        choices = []
        for i in range(3):
            ((y,w),) = event(x,i,LOADS,True)
            assert w == 4
            if y != x:
                choices.append((i,y))
        if not choices:
            break
        assert len(choices) == 1
        i,y = choices[0]
        for j in ((i-1)%3,i):
            d,g,store = x[j]
            assert d == (ph[(j+1)%3]-ph[j])%3
            if d == 0:
                assert g == 7 and y[j][1] == 3
                assert 32-14-6 == 12
                receipt[j].append((ph[i], int(i != j)))
            else:
                assert g == 3 and y[j][1] == 7
                settled[j] += 1  # the high is released at its matching low
        ph[i] = (ph[i]+1)%3
        x = y
        path += 1
    passed = min(settled) >= 3
    if passed:
        assert settled == [3,3,3] and path == 9 and start == x and ph == [phase]*3
        for j,r in enumerate(receipt):
            assert sorted(p for p,s in r) == [0,1,2]
            assert [p for p,s in r if s] == [(phase+tags[j])%3]
    else:
        assert path <= 6 and all(len(r) <= 2 for r in receipt)
    # Precisely one enabled site until stall or qualification. Count the
    # finite proposal histories including denied and surplus proposals.
    ways = [1]+[0]*path
    for _ in range(27):
        nxt = [0]*(path+1)
        for b,value in enumerate(ways):
            if b == path:
                nxt[b] += 3*value
            else:
                nxt[b] += 2*value
                nxt[b+1] += value
        ways = nxt
    assert sum(ways) == 3**27
    return receipt, Q(ways[9],3**27) if passed else Q(0)


def physical():
    cap = Q(sum(comb(27,k)*2**(27-k) for k in range(9,28)),3**27)
    assert cap == Q(4361070542779,7625597484987)
    admissible = []
    for phases in TRIPLES:
        credit = [32 if phases[i] == phases[(i+1)%3] else 8 for i in range(3)]
        if min(credit) >= 24:
            admissible.append(phases)
            assert all(4+w-24 == 12 for w in credit)
    assert len(admissible) == 3
    tables = {}
    for tags in TRIPLES:
        for phase in range(3):
            receipt,p = production(tags,phase)
            assert p == (cap if len(set(tags)) == 3 else 0)
            tables[tags,phase] = receipt,p

    checks = 0
    for tags in permutations(range(3)):
        for phase in range(3):
            history,_ = tables[tags,phase]
            for mask in product((0,1),repeat=3):
                options = [[p for p,side in r if not read or side]
                           for read,r in zip(mask,history)]
                for offsets,law in [([(0,0,0)],LIVE),(BALANCED,THIRD),(TRIPLES,BLIND)]:
                    produced = Counter()
                    for initial in product(*options):
                        for shift in offsets:
                            z = tuple((a+b)%3 for a,b in zip(initial,shift))
                            produced[z] += 1
                    total = sum(produced.values())
                    if len(offsets) > 1:
                        for i in range(3):
                            pairs = Counter()
                            for z,n in produced.items():
                                pairs[z[i],z[(i+1)%3]] += n
                            assert len(pairs) == 9 and set(pairs.values()) == {total//9}
                    passed = sum(n for z,n in produced.items() if tables[z,0][1] == cap)
                    assert Q(passed,total) == law[sum(mask)]
                    checks += 1
    print("phase/charge starts",len(tables),"channel checks",checks,"cap",cap)
    assert checks == 432


def pair_check():
    for law,score in [(LIVE,(25,22,16,6)),(THIRD,(50,46,40,17))]:
        mean = [sum(p*r for p,r in zip(offspring(i,2),score)) for i in range(4)]
        for i,j in product(range(4),repeat=2):
            drift = law[i]*(1-mean[i]/score[j])+law[j]*(1-mean[j]/score[i])
            assert drift == 0 if i == j and i in (0,3) else drift > 0


def offspring(i, cost):
    p = Q(i*(12-cost),36-i*cost)
    return tuple(comb(3,j)*p**j*(1-p)**(3-j) for j in range(4))


def chain(size, cost=2, law=LIVE):
    # Common factors, including the attempt cap, drop out on admission.
    states = list(combinations_with_replacement(range(4), size))
    kids = [offspring(i,cost) for i in range(4)]
    rows = {}
    for x in states:
        row = Counter()
        for i,n in Counter(x).items():
            for j,b in enumerate(kids[i]):
                for t in range(size):
                    y = tuple(sorted(x[:t]+(j,)+x[t+1:]))
                    row[y] += n*law[i]*b/size
        z = sum(law[i] for i in x)
        assert sum(row.values()) == z
        rows[x] = {y:w/z for y,w in row.items() if w}
    return rows


def solve(rows):
    # Fraction-free Gaussian elimination on the interior equations.
    keys = sorted(rows)
    lo,hi = keys[0],keys[-1]
    assert rows[lo] == {lo:1} and rows[hi] == {hi:1}
    inside = keys[1:-1]
    n = len(inside)
    a = []
    for x in inside:
        r = rows[x]
        d = lcm(*(w.denominator for w in r.values()))
        a.append([int(d*((y == x)-r.get(y,0))) for y in inside]+[int(d*r.get(hi,0))])
    prev = 1
    for i in range(n):
        pivot = a[i][i]
        assert pivot > 0
        for j in range(i+1,n):
            for k in range(i+1,n+1):
                v = pivot*a[j][k]-a[j][i]*a[i][k]
                a[j][k],rem = divmod(v,prev)
                assert not rem
        prev = pivot
    sol = {lo:Q(0), hi:Q(1)}
    for i in reversed(range(n)):
        sol[inside[i]] = (Q(a[i][n])-sum(a[i][k]*sol[inside[k]]
                                           for k in range(i+1,n)))/a[i][i]
    for x,r in rows.items():
        assert 0 <= sol[x] <= 1
        assert sum(w*sol[y] for y,w in r.items()) == sol[x]
    return sol


def contests():
    expected = {2:(110957,141257,163880), 3:(73971,118056,147746),
                4:(55478,108264,140834), 6:(36985,100154,134653)}
    for n,tallies in expected.items():
        start = (0,)*(n-1)+(1,)
        base = Q(1,3*n)
        neutral = solve(chain(n,0,BLIND))
        assert all(v == Q(sum(x),3*n) for x,v in neutral.items())
        for law,name,ppm in zip((BLIND, THIRD, LIVE),("independent","sum zero","clean"),tallies):
            rows = chain(n,2,law)
            sol = solve(rows)
            drift = sum((sum(y)-1)*w for y,w in rows[start].items())
            assert drift == Q(-2,17*n)
            assert int(10**6*sol[start]) == ppm
            assert (sol[start] > base) == (law != BLIND and n >= 3)
            if law != BLIND:
                assert sol[start] >= (Q(3,25) if law == LIVE else Q(2,25))
            print(n, name, len(rows), "fixation per million", ppm,
                  "initial expected change", drift)
    fees = [int(10**6*solve(chain(4,c))[(0,0,0,1)]) for c in range(12)]
    print("clean fee sweep / million", fees)
    assert fees[4:6] == [88948,63670]


if __name__ == "__main__":
    physical()
    pair_check()
    contests()
