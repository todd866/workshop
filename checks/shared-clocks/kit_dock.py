"""Asynchronous contact of two running triangles. Exact checks, Python 3.10+."""
from collections import Counter, deque
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, permutations, product
from kit_load import one

if not __debug__:
    raise RuntimeError("Enable assertions")

TAGS = tuple(permutations(range(3)))
ENDS = tuple((a+i, a+(i+1)%3) for a in (0,3) for i in range(3)) + ((0,3),(1,4))
LOADS = ((3,1),)*6 + ((2,1),(5,2))
INC = tuple(tuple((j,e.index(v)) for j,e in enumerate(ENDS) if v in e) for v in range(6))


def cycle(tags):
    # Tag i is the pre-move phase of the right-led high on edge i.
    edges = tuple((0,7,(t,2-t)) for t in tags)
    ph = [0]*3
    frames = []
    for _ in range(9):
        choices = []
        for i in range(3):
            trial = list(edges)
            for j,side in INC[i]:
                if j >= 3:
                    continue
                trial[j],_ = one(edges[j],side,LOADS[j])
                if trial[j] is None:
                    break
            else:
                choices.append((i,tuple(trial)))
        (i,new), = choices
        frames.append((tuple(ph),edges,i))
        for j in (i,(i-1)%3):
            if not edges[j][0]:
                assert (i != j) == (ph[i] == tags[j])
        ph[i] = (ph[i]+1)%3
        edges = new
    assert (tuple(ph),edges) == frames[0][:2] and len(set(frames)) == 9
    return tuple(frames)


def winding(a,b):
    x = (a[0],a[1],b[1],b[0],a[0])
    return sum((v-u+1)%3-1 for u,v in zip(x,x[1:]))


def dock(a,b):
    return a[1]+b[1]+tuple(((b[0][i]-a[0][i])%3,3,None) for i in range(2))


@cache
def advances(state):
    # Apply every incident edge to the OLD state. A veto cancels everything.
    out = []
    for v in range(6):
        z = list(state)
        earned = [0,0]
        for j,side in INC[v]:
            z[j],_ = one(state[j],side,LOADS[j])
            if z[j] is None:
                break
            if j >= 6 and state[j][0] and state[j][1] == 3:
                # At unequal phases a full base store usually means a prior
                # high. A cold offset instead starts with an unmatched low.
                # Count only exchanges that included a post-docking high.
                earned[j-6] = 1
        else:
            out.append((v,tuple(z),tuple(earned)))
    return tuple(out)

@cache
def limits(x):
    # A directed cycle in a proposed failing class causes a recursion error.
    paths = advances(x)
    if not paths:
        return (0,0,0)
    return tuple(max((1 if j == 2 else earned[j])+limits(z)[j]
                     for _,z,earned in paths) for j in range(3))


def replay():
    frames = {t:cycle(t) for t in TAGS}
    cuts = [(t,f) for t in TAGS for f in frames[t]]
    live = set()
    stats = Counter()
    peak = [0,0]
    rows = []
    for t,a in cuts:
        row = []
        for u in TAGS:
            wins = 0
            for b in frames[u]:
                x = dock(a,b)
                w = winding(a[0],b[0])
                assert w in (-3,0,3)
                if not w and t[0] == u[0]:
                    wins += 1
                    live.add(x)
                    stats["live"] += 1
                else:
                    lo,hi,moves = limits(x)
                    assert moves < 100
                    done = max(0,lo-int(bool(x[6][0])),hi-int(bool(x[7][0])))
                    assert done <= (0 if w else 12)
                    peak[bool(w)] = max(peak[bool(w)],done)
                    stats["winding" if w else "mismatch"] += 1
            row.append(wins)
        rows.append(tuple(row))
    # Close the good set under every legal move, not just one scheduler.
    todo = deque(live)
    while todo:
        x = todo.popleft()
        assert advances(x)
        for _,z,_ in advances(x):
            if z not in live:
                live.add(z)
                todo.append(z)
    print("pairs",sum(stats.values()),dict(stats),"distinct live states",len(live),
          "bad states",limits.cache_info().currsize,"max bad receipts",peak)
    return cuts,rows


def high(t):
    return (t[1]-t[0])%3 == 1


def menus(cuts,rows):
    # All deterministic response menus. For each source state choose
    # its best response in the menu. This also bounds randomisation.
    for t in TAGS:
        mat = [sum(r[j] for (s,a),r in zip(cuts,rows) if s == t)
               for j in range(len(TAGS))]
        assert mat == [57+2*high(t)+2*high(u) if t[0] == u[0] else 0 for u in TAGS]
    n = len(rows)*9
    assert n == 486
    for t in range(3):
        i,j = sorted((i for i,u in enumerate(TAGS) if u[0] == t),
                     key=lambda i: not high(TAGS[i]))
        assert Counter((r[i],r[j]) for (s,_),r in zip(cuts,rows) if s[0] == t) == {
            (8,8):6, (6,4):4, (5,6):4, (7,7):4}
    paid = []
    for size in range(1,7):
        scores = []
        for menu in combinations(range(6),size):
            good = sum(max(r[j] for j in menu) for r in rows)
            # Upper bound at a missing tag. Any matching label beats this
            # cap, even at the worst source cut, 4/9 > 12/32.
            covered = {TAGS[j][0] for j in menu}
            score = 24*32*Q(good,n) + 24*12*Q(3-len(covered),3) - size*14
            scores.append((good, score, menu))
        raw = max(x[0] for x in scores)
        assert raw == 4*(30*min(size,3)+max(size-3,0))
        best = max(x[1] for x in scores)
        paid.append(best)
        if size == 3:
            assert [m for _,v,m in scores if v == best] == [
                tuple(i for i,t in enumerate(TAGS) if high(t))]
        print("symbols",size,"best ongoing",Q(raw,n),"capped work upper",best)
    assert all(z < paid[2] for i,z in enumerate(paid) if i != 2)
    # A shift-blind menu conditioned only on source tags.
    assert Q(sum(r[TAGS.index(t)] for (t,_),r in zip(cuts,rows)),n) == Q(59,81)
    print("all 63 response menus checked at 14 units per symbol")


def windows():
    worst = 0
    for a,b,x,y in product(range(3),range(3),range(2),range(5)):
        if a == b:
            continue
        blocked = [j for j in range(30)
                   if (j%3 == a and (x-j)%2 >= 1 and (y-2*j)%5 < 2) or
                      (j%3 == b and (x-j)%2 < 1 and (y-2*j)%5 >= 2)]
        assert len(blocked) == 5
        worst = max(worst,blocked[0])
    assert worst == 10
    print("forced cycle windows",60,"latest first obstruction",worst)


@cache
def envelope(x, owed):
    """Smallest/largest completed exchanges over all schedules up to a jam."""
    moves = advances(x)
    if not moves:
        return 0,0
    bounds = []
    for _,z,(a,b) in moves:
        assert a+b <= 1
        low = a+2*b
        paid = int(bool(low and not (owed & low)))
        m,M = envelope(z,owed & ~low)
        bounds.append((m+paid,M+paid))
    return min(v[0] for v in bounds),max(v[1] for v in bounds)


def after_low(cuts):
    # The observation is triggered only by a receipt on edge 0.
    out = []
    for t in TAGS:
        f = cycle(t)
        for i,(ph,edges,v) in enumerate(f):
            if v == 2 or ph[0] == ph[1]:
                continue
            a = f[(i+1)%9]
            p = a[0][0]
            z = a[0][2]
            x = a[1][0][2][0]
            assert p == a[0][1] and (p+x)%3 == t[0]
            assert z == (p-(t[2]==(p-1)%3))%3
            assert (t,a) in cuts
            out.append(((p,x,z),t,a))
    assert len(out) == 18 and len(set(out)) == 18
    return out


def aggregate(table,inputs,selector=None):
    groups = {}
    for obs,row in table:
        key = tuple(obs[i] for i in inputs)
        block = groups.setdefault(key,[0]*len(TAGS))
        for j,w in enumerate(row):
            block[j] += w
    if selector is None:
        return sum(max(v) for v in groups.values())
    return sum(v[TAGS.index((a,(a+1)%3,(a+2)%3))]
               for obs,v in groups.items() for a in [selector(*obs)%3])


def contest(cuts):
    records = after_low(cuts)
    trials = len(records)*9
    live,lower,upper = [],[],[]
    # Counts in a whole set of 162 equally weighted input/partner cuts.
    # Each of two accounts accepts up to 64 completed payments of 12.
    cap = 64
    for obs,t,a in records:
        p,x,z = obs
        good,low,highs = [],[],[]
        for u in TAGS:
            w = lo = hi = 0
            for b in cycle(u):
                if not winding(a[0],b[0]) and t[0]==u[0]:
                    w += 1
                    lo += 2*cap
                    hi += 2*cap
                else:
                    start = dock(a,b)
                    owed = int(bool(start[6][0]))+2*int(bool(start[7][0]))
                    m,M = envelope(start,owed)
                    assert 0 <= m <= M <= (0 if winding(a[0],b[0]) else 24)
                    lo += m
                    hi += M
            assert w == (8-int(x==1) if t[0]==u[0] else 0)
            good.append(w)
            low.append(lo)
            highs.append(hi)
        live.append((obs,good))
        lower.append((obs,low))
        upper.append((obs,highs))
    assert trials == 162
    labels = ("baseline","phase","charge","remote","remote+charge","local pair","all")
    inputs = [(),(0,),(1,),(2,),(2,1),(0,1),(0,1,2)]
    # A single fixed routing rule per lower bound, chosen without observing
    # the scheduler. The upper bound is over all observable policies.
    laws = [lambda:0,lambda p:p,lambda x:0,lambda z:z-1,
            lambda z,x:z+x,lambda p,x:p+x,lambda p,x,z:p+x]
    counts = (46,48,46,69,93,138,138)
    ranges = []
    for label,inp,law,count in zip(labels,inputs,laws,counts):
        assert aggregate(live,inp,law) == aggregate(live,inp) == count
        a = aggregate(lower,inp,law)
        b = aggregate(upper,inp)
        assert a <= b
        reps = 6-len(inp)
        ranges.append((a*reps,b*reps))
        print(label,"survive",count,"out of",trials,"work numerator",a,b,
              "contest /162",ranges[-1])
    blind,phase,charge,remote,step,both,full = ranges
    assert max(phase[1],charge[1]) < blind[0] <= blind[1] < remote[0]
    assert remote[1] < step[0] <= step[1] < both[0] == both[1]
    assert full[1] < both[0]
    assert 3*trials*(2*cap) < both[0]  # even a perfect three-input controller
    # This direct compound sensor bypasses the single-input trap.
    assert aggregate(live,(0,1),laws[5]) == 3*aggregate(live,())
    # No price means the first phase increases gross live yield.
    assert counts[1] > counts[0]
    print("all schedule and fixed-rule checks passed")


if __name__ == "__main__":
    windows()
    starts,rows = replay()
    menus(starts,rows)
    contest(starts)
