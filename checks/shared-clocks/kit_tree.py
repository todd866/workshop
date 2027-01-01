"""Finite clock markets, exhaustive paths and integer probability bounds.

Edges (i,i+1) are labelled by (right phase minus left, gate code, charge).
The contact is the unchanged kit_load.one. Triangle transition weights
have common denominator 3 * 10 * 4, including rejected proposals.
"""
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
from itertools import product
from math import gcd, prod
import subprocess
import sys
from kit_load import one
from kit_reserve import EMPTY, MASKS, reserve, price

CUT = -2
LOADS = ((2, 1), (3, 1), (5, 2))


def cold(phases):
    return tuple(((phases[(i+1) % len(phases)]-p) % 3, 0, None)
                 for i,p in enumerate(phases))


def yy(x):
    return sum(g in (3, 7) for _,g,_ in x)


def attempt(x, site, loads):
    """One move on a simple ring. At most one donor if there is a vacancy."""
    y = list(x)
    hole = donor = None
    for j, side in [((site-1) % len(x), 1), (site, 0)]:
        d, g, _ = x[j]
        if g == CUT:
            y[j] = ((d+2*side-1) % 3, CUT, None)
            continue
        if g == EMPTY:
            hole = j
        edge, bit = one(x[j], side, loads[j])
        if edge is None:
            return None
        y[j] = edge
        if bit is not None:
            surplus = reserve(g)+32-price(g)-6
            assert 12 <= surplus <= 20
            donor = bit, surplus
    return tuple(y), hole, donor


def changes(x, loads=LOADS, mutations=True, prune=True):
    out = Counter()
    any_move = False
    for i in range(3):
        move = attempt(x, i, loads)
        if move is None:
            out[x] += 40
            continue
        any_move = True
        y, hole, donor = move
        if hole is None or donor is None:
            out[y] += 40
            continue
        bit, surplus = donor
        out[y] += 4*(21-surplus)
        for mask, weight in MASKS if mutations else ((0,4),):
            slot = (y[hole][0], 3*bit ^ mask, None)
            out[y[:hole]+(slot,)+y[hole+1:]] += weight*(surplus-11)
    if not any_move:
        # On a triangle a directed wait cycle uses the whole triangle.
        assert all(g >= 0 for _,g,_ in x)
        waits = [tuple(one(edge, j, load)[0] is None for j in (0,1))
                 for edge,load in zip(x,loads)]
        assert len(set(waits)) == 1 and sum(waits[0]) == 1
        if prune:
            out.clear()
            for j, (d, _, _) in enumerate(x):
                out[x[:j]+((d,CUT,None),)+x[j+1:]] += 40
    assert sum(out.values()) == 120 and min(out.values()) > 0
    return out


def outcome(x):
    if all(g < 0 for _,g,_ in x):
        return "empty"
    if yy(x) == 2 and any(g == CUT for _,g,_ in x):
        return "tree"
    return None


def explore(mutations):
    starts = [cold((0,b,c)) for b,c in product(range(3),repeat=2)]
    graph = {}
    back = defaultdict(list)
    todo = deque(starts)
    closed = defaultdict(list)
    jams = 0
    while todo:
        x = todo.popleft()
        if x in graph:
            continue
        out = changes(x, mutations=mutations)
        if kind := outcome(x):
            assert all(outcome(y) == kind for y in out)
            closed[kind].append(x)
            graph[x] = {}
            continue
        graph[x] = out
        if all(attempt(x,i,LOADS) is None for i in range(3)):
            assert changes(x,prune=False) == {x:120}
            jams += 1
        for y in out:
            back[y].append(x)
            assert yy(y) >= yy(x) or any(g == CUT for _,g,_ in y)
            if y not in graph:
                todo.append(y)
        assert len(graph) < 350000
    reaches = {}
    for kind in ['tree','empty']:
        reach = set(closed[kind])
        todo = deque(reach)
        while todo:
            for x in back[todo.popleft()]:
                if x not in reach:
                    reach.add(x)
                    todo.append(x)
        reaches[kind] = reach
    assert len(reaches['tree'] | reaches['empty']) == len(graph)
    assert all(x in reaches['empty'] for x in starts)
    if mutations:
        assert jams and all(x in reaches['tree'] for x in starts)
        assert all(x not in reaches['empty'] for x in graph if yy(x) >= 2)
    else:
        assert not jams and not reaches['tree']
    assert (len(graph), sum(map(len,graph.values())), jams) == (
        (26190, 79131, 553) if mutations else (1038, 3304, 0))
    print('mutation',mutations,'states',len(graph),'arcs',sum(map(len,graph.values())),
          'frozen without cuts',jams,'terminal prefixes',{k:len(v) for k,v in closed.items()})
    return starts, graph, reaches


def absorption(starts, graph, reaches, n):
    """Exact prefix classification under uniform independent starting phases."""
    undecided = Counter(starts)
    yes = no = 0
    for j in range(n):
        nex = defaultdict(int)
        yes *= 120
        no *= 120
        for x, mass in undecided.items():
            for y, w in graph[x].items():
                if y not in reaches['empty']:
                    yes += mass*w
                elif y not in reaches['tree']:
                    no += mass*w
                else:
                    nex[y] += mass*w
        undecided = nex
        den = 9*120**(j+1)
        assert yes + no + sum(nex.values()) == den
        if j+1 in (8, 16, 32, 64, 128, n):
            print('decisions',j+1,'tree bracket in billionths',
                  yes*10**9//den,10**9-no*10**9//den, 'open states',len(nex))
    return F(yes,den),1-F(no,den)


def certify(starts, graph, program):
    """Four coordinatewise subsolutions, with exact integer verification."""
    index = {x:i for i,x in enumerate(graph)}
    labels = {x: -1 if row else 3 if outcome(x) == 'empty' else
              next(i for i,e in enumerate(x) if e[1] == CUT)
              for x,row in graph.items()}
    lines = [str(len(graph))]
    for x,row in graph.items():
        lines.append(f"{labels[x]} {len(row)} " + " ".join(
            f"{index[y]} {w}" for y,w in row.items()))
    raw = subprocess.run([program],input="\n".join(lines)+"\n",text=True,check=True,
                         timeout=45,stdout=subprocess.PIPE).stdout
    vals = [tuple(map(int,line.split())) for line in raw.splitlines()]
    assert len(vals) == len(graph)
    unit = 10**15
    for x,row in graph.items():
        vx = vals[index[x]]
        assert len(vx) == 4 and min(vx) >= 0 and sum(vx) <= unit
        for k, score in enumerate(vx):
            if row:
                assert 120*score <= sum(w*vals[index[y]][k] for y,w in row.items())
            else:
                assert score == unit*(k == labels[x])
    lo = [F(sum(vals[index[x]][j] for x in starts), unit*len(starts)) for j in range(4)]
    gap = 1-sum(lo)
    table = [(3534705216,3534705218), (3518234333,3518234336),
             (3514138091,3514138093), (989432922357,989432922359),
             (10567077641,10567077643)]
    for name, p, (a,b) in zip(['remove 0','remove 1','remove 2','extinct','any tree'],
                              lo+[sum(lo[:3])], table):
        assert a <= p*10**12 <= (p+gap)*10**12 <= b
        print(name, 'bracket in trillionths', p*10**12//1, -(-(p+gap)*10**12//1))
    assert lo[0] > lo[1]+gap and lo[1] > lo[2]+gap
    print('unresolved mass',gap)
    assert gap < F(1,10**9)
    return sum(lo[:3]), 1-lo[3]

def seed(loads, x):
    """Site zero can use edge zero to put a waiting gate on edge two."""
    assert x[0][0] in (0,1)
    moves = []
    def move(i, sale=None):
        nonlocal x
        y, hole, donor = attempt(x,i,loads)
        if sale is not None:
            target, gate, mask = sale
            assert hole == target and donor[0] == gate
            y = y[:hole]+((y[hole][0], 3*gate ^ mask, None),)+y[hole+1:]
        x = y
        moves.append(i)
    for _ in range(4):
        move(2)
        if x[2][1] == EMPTY:
            break
    assert x[2][1] == EMPTY
    v_moves = 1+x[0][0]
    for _ in range((x[2][0]+v_moves) % 3):
        move(2)
    for _ in range(v_moves-1):
        move(0)
    move(0,(2,0,2))
    assert x[2] == (0,2,None)
    for _ in range(4):
        move(1)
        if x[0][1] == EMPTY:
            break
    move(0,(0,1,0))
    assert yy(x) == 1 and x[0][1] == 3
    return len(moves)


def seed_tests():
    loads = [(q,k) for q in range(2,14) for k in range(1,q) if gcd(k,q)==1]
    lens = Counter(seed((a,(3,1),b),cold((0,u,w))) for a,b,u,w in
                   product(loads,loads,range(2),range(3)))
    assert max(lens) <= 13
    print('two purchases',sum(lens.values()),'lengths',dict(sorted(lens.items())))


def rings():
    """All warm/cold lifts reached from arbitrary cold YY phases, every move order."""
    for loads in (LOADS, LOADS+((7,3),), ((3,1),)*3):
        n = len(loads)
        bound = prod(q for q,_ in loads) + 2*n
        seen = {}
        active = set()
        def longest(x):
            if x in seen:
                return seen[x]
            if x in active:
                return float('inf')
            active.add(x)
            steps = 0
            for i in range(n):
                step = attempt(x,i,loads)
                if step is not None:
                    assert yy(step[0]) == n
                    steps = max(steps, 1+longest(step[0]))
            active.remove(x)
            seen[x] = steps
            return steps
        profile = Counter()
        for rel in product(range(3),repeat=n-1):
            x = tuple((d,3,None) for d,_,_ in cold((0,)+rel))
            winding = sum((0,1,-1)[d] for d,_,_ in x)
            steps = longest(x)
            if len(set(loads)) == n:
                assert steps <= n*bound
            profile[winding,steps == float('inf')] += 1
        print('YY ring', loads, 'states',len(seen), 'winding and possible runaway', dict(profile))
        if len(set(loads)) == 1:
            # Known warm control: distinct ternary labels, aligned start.
            assert longest(tuple((0,3,(i,2-i)) for i in range(3))) == float('inf')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    seed_tests()
    rings()
    explore(False)
    args = explore(True)
    print("triangles reached terminal classes from every reachable state")
    lo, hi = absorption(*args,128)
    assert 0 < lo <= hi < 1
    if len(sys.argv) == 2:
        a,b = certify(args[0],args[1],sys.argv[1])
        assert lo <= a <= b <= hi
