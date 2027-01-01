"""Exact checks for recruitment by shared links. Python >=3.10, standard library."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import product

if not __debug__:
    raise RuntimeError("Enable assertions")

WORDS = tuple(w[i:]+w[:i] for w in ("LR", "LLR", "LRR") for i in range(len(w)))
ROT = tuple(WORDS.index(w[1:]+w[0]) for w in WORDS)
INDEX = range(8)
ABC = tuple(product(INDEX,repeat=3))
EDGES = ((0,1),(1,2),(2,0))
DIAMOND = EDGES+((1,3),(3,0))


def ready(edges, x):
    # Each edge vetoes precisely the endpoint that does not own the turn.
    sites = set(range(1+max(max(e) for e in edges)))
    for e,q in zip(edges,x,strict=True):
        sites.discard(e[WORDS[q][0] == "L"])
    return sites


def move(edges, x, j):
    return tuple(ROT[q] if j in e else q for e,q in zip(edges,x,strict=True))


@cache
def run(x):
    # Track the actual sequence, with no prescribed number of sweeps.
    states, actions, seen = [], [], set()
    while x not in seen:
        seen.add(x)
        states.append(x)
        enabled = ready(EDGES,x)
        if not enabled:
            return False, states, actions
        assert len(enabled) == 1
        j = enabled.pop()
        actions.append(j)
        x = move(EDGES,x,j)
    assert x == states[0] and set(actions) == {0,1,2}
    return True, states, actions


DEAD = [x for x in ABC if not ready(EDGES,x)]
LIVE = [x for x in ABC if run(x)[0]]


@cache
def charge(x, limit=13):
    # A visit to the proposed common edge deposits one unit.
    hits, steps, start = 0, 0, x
    while hits < limit:
        enabled = ready(EDGES,x)
        if not enabled:
            return None
        j = enabled.pop()
        hits += j in EDGES[0]
        x = move(EDGES,x,j)
        steps += 1
        assert steps <= 3*limit
    end = x
    for _ in range(steps):
        sites = set(range(3))
        for e,q in zip(EDGES,x,strict=True):
            sites.discard(e[WORDS[q][-1] == "L"])
        assert len(sites) == 1
        j = sites.pop()
        x = tuple(ROT.index(q) if j in e else q for e,q in zip(EDGES,x,strict=True))
    assert x == start
    return end


def joint(x):
    # Exhaust the whole reachable diamond. Either every order can
    # continue or all stop. No choice between enabled sites is imposed.
    seen, todo, sink = set(), [x], False
    while todo:
        s = todo.pop()
        if s in seen:
            continue
        seen.add(s)
        enabled = ready(DIAMOND,s)
        if not enabled:
            sink = True
        for j in enabled:
            todo.append(move(DIAMOND,s,j))
    return not sink


def checks():
    assert (len(DEAD),len(LIVE)) == (128,72)
    assert Counter(sum(t<2 for t in x) for x in LIVE) == {3:6,1:66}
    for x in ABC:
        assert (charge(x) is not None) == run(x)[0]
    summary = Counter()
    for t in INDEX:
        for old,a,b in DEAD:
            initial = (t,a,b)
            if charge(initial,9) is not None and not run(initial)[0]:
                summary["false at nine"] += 1
            assert (charge(initial,10) is not None) == run(initial)[0]
            end = charge(initial)
            if end is None:
                continue
            summary["rescues"] += 1
            assert t != old
            assert run(end)[0]
            # The displaced edge is retained. The two other edges and
            # the donated link can be reconstructed by rewinding charge.
            # Joining at the old phase instead can fail.
            summary["stale phase jams"] += not run((t,*end[1:]))[0]
    assert summary == {"rescues":96,"stale phase jams":24,"false at nine":8}
    print("probe outcomes / 1024",dict(summary))
    counts = Counter()
    for x in product(INDEX,repeat=5):
        a,b = run(x[:3])[0],run((x[0],x[3],x[4]))[0]
        good = joint(x)
        assert good == (a and b)
        counts[a,b] += 1
    print("diamonds / 32768",dict(counts))
    assert sum(counts.values()) == 8**5 and counts[True,True] == 716


def trial(t):
    # Count complete sibling pairs, preserving their types and correlation.
    return Counter(None if (y := charge((t,a,b))) is None else y[1:]
                   for _,a,b in DEAD)


def steps(t,n):
    for _ in range(n):
        yield t
        t = ROT[t]


TRIALS = [trial(t) for t in INDEX]


def mean(n):
    result = []
    for t in INDEX:
        children = Counter()
        for q in steps(t,n):
            for pair,mass in TRIALS[q].items():
                if pair is not None:
                    for j in pair:
                        children[j] += mass
        result.append([Q(children[j],128) for j in INDEX])
    return result


def five():
    classes = ((0,1),(2,6),(3,7),(4,5))
    compact = [[10,15,5,10],[14,3,6,5],[12,3,4,5],[14,4,5,5]]
    v = [48,36,31,36]
    matrix = mean(5)
    for i,group in enumerate(classes):
        for t in group:
            assert [32*sum(matrix[t][j] for j in c) for c in classes] == compact[i]
    vals = [sum(a*b for a,b in zip(row,v)) for row in compact]
    assert vals == [1535,1146,988,1151]
    assert [1535*w-48*r for w,r in zip(v,vals)] == [0,252,161,12]
    print("five weighted totals / 32",vals,"contraction at most 1535/1536")


def next_loss(e,u):
    return ((28+e**2+3*u**2)/32)**6, ((7+e*u)/8)**2*((15+e*u)/16)**4


def six():
    for t in INDEX:
        factors = []
        for q in steps(t,6):
            assert sum(TRIALS[q].values()) == 128
            factors.append(tuple(sum(m for pair,m in TRIALS[q].items()
                                     if pair and sum(j<2 for j in pair)==k)
                                 for k in range(3)))
        assert sorted(factors) == ([(12,0,4)]*6 if t < 2 else
                                   [(0,8,0)]*4+[(0,16,0)]*2)
    for i,row in enumerate(mean(6)):
        assert [sum(row[:2]),sum(row[2:])] == (
            [Q(3,8),Q(9,8)] if i < 2 else [Q(1,2),Q(1,2)])
    e,u = Q(78808,100000),Q(843335,1000000)
    a,b = next_loss(e,u)
    assert a < e and b < u
    # Downward rounding bounds the increasing extinction iteration below.
    unit = 10**10
    p,q = Q(0),Q(0)
    for _ in range(100):
        p,q = (Q(int(r*unit),unit) for r in next_loss(p,q))
    assert Q(788076,10**6) < p < e and Q(843332,10**6) < q < u
    print("six survival brackets",(1-e,1-p),(1-u,1-q))
    print("seeded triangle bound",(Q(6,512)*(1-e**3)+Q(66,512)*(1-e*u*u)))


if __name__ == "__main__":
    checks()
    five()
    six()
