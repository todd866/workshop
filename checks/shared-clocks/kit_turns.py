"""Replay the clock selection experiment on a path with autonomous edge rotors.

Requires Python 3.10+ and a C++17 compiler. No input files or package downloads.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import prod
from pathlib import Path
from subprocess import run
from tempfile import TemporaryDirectory

from kit_rematch import brood, response, waveform

if not __debug__:
    raise RuntimeError("Enable assertions")

WORDS = ("LLR", "LLRRR", "LLLLRRR", "LLLLLRRRRRR")
STATES = list(product(range(4), repeat=5))
UNIT, MASS = 2**32, 2**30


def make_table():
    ports = [(0, 0, 4, 110), (1, 2, 7, 66), (1, 4, 3, 31),
             (0, 5, 7, 70), (1, 7, 6, 110)]
    rules = list(product((9, 10), repeat=2))
    menus = [[brood(waveform(c, a, b), p, f, g) for f, g in rules]
             for p, a, b, c in ports]
    edge = [{(a,b): response(menus[j][a]+menus[j+1][b])**32
             for a,b in product(range(4),repeat=2)} for j in range(4)]
    weights, target = {}, []
    for s in STATES:
        row = sum((menus[j][a] for j, a in enumerate(s)), ())
        clock = any(len({x[b] for x in row}) == 1 for b in (0, 1))
        target.append(int(clock))
        weights[s] = prod(e[s[j], s[j+1]] for j, e in enumerate(edge))
    assert sum(target) == 2
    assert all(bool(g) == (w == Q(11,13)**128) for g,w in zip(target, weights.values()))
    table = []
    for j in range(5):
        rows = []
        for i,s in enumerate(STATES):
            if s[j]:
                continue
            group = [weights[s[:j]+(q,)+s[j+1:]] for q in range(4)]
            denom = sum(group)
            probs = tuple(int(UNIT*v/denom) for v in group)
            assert 0 <= UNIT-sum(probs) < 4
            rows.append((i,probs))
        table.append(rows)
    return target, table


def expanded(seed):
    result = []
    for w in WORDS:
        seed, z = divmod(seed, len(w))
        result.append(w[z:]+w[:z])
    assert seed == 0
    return result


def before(w, letter, m):
    if m == 0:
        return 0
    q,r = divmod(m-1, w.count(letter))
    return q*len(w)+[i for i,x in enumerate(w) if x == letter][r]+1-m


def prior(words, j, m):
    x = [m]*5
    for k in range(j,4):
        x[k+1] = before(words[k], "L", x[k])
    for k in reversed(range(j)):
        x[k] = before(words[k], "R", x[k+1])
    return x


def shift(words, x):
    return [w[k:]+w[:k] for e,w in enumerate(words)
            for k in [(x[e]+x[e+1]) % len(w)]]


def clock_checks():
    # Check one return of the PRIORITIES only. The local rules and the
    # draws are deliberately absent from this test.
    block = [80,40,60,45,54]
    for seed in range(1155):
        w = expanded(seed)
        assert shift(w,block) == w
        assert len(linearise(w,block)) == 279

    # Edges 01, 12, 20. At most one vertex can own both its links.
    # Each distinct cyclic offset is a different initial state.
    choices = [s[j:]+s[:j] for s in ("LR","LLR","LRR") for j in range(len(s))]
    assert len(set(choices)) == 8
    counts, longest = Counter(), 0
    for initial in product(choices,repeat=3):
        ratios = [Q(w.count("L"),w.count("R")) for w in initial]
        kind = ("inconsistent" if prod(ratios) != 1 else
                "equal" if all(r == 1 for r in ratios) else "unequal")
        w, seen, x = initial, set(), [0]*3
        while w not in seen:
            seen.add(w)
            ready = [i for i in range(3) if w[i-1][0] == "R" and w[i][0] == "L"]
            assert len(ready) <= 1
            if not ready:
                counts[kind,"stalled"] += 1
                longest = max(longest,sum(x))
                break
            j = ready[0]
            x[j] += 1
            old = w
            w = tuple(u[1:]+u[:1] if e in (j,(j-1)%3) else u for e,u in enumerate(old))
            assert [i for i in range(3) if w[i-1][-1] == "R" and w[i][-1] == "L"] == [j]
            assert tuple(u[-1:]+u[:-1] if e in (j,(j-1)%3) else u
                         for e,u in enumerate(w)) == old
        else:
            counts[kind,"live"] += 1
            assert w == initial and min(x) > 0
            assert all(x[i] == ratios[i]*x[(i+1)%3] for i in range(3))
    assert counts == {("equal","live"): 6, ("equal","stalled"): 2,
                      ("unequal","live"): 66, ("unequal","stalled"): 42,
                      ("inconsistent","stalled"): 396}
    assert longest == 12
    # Equal prior on each of the three words, then uniform offset.
    unequal = Q(counts["unequal","live"], 2*3*3)
    equal = Q(counts["equal","live"], 2**3)
    assert unequal/(unequal+equal) == Q(44,53)
    print("triangle",dict(counts),"last move before stall",longest,flush=True)


def centre_check(target, table, bounds):
    # One independent next mark per site update. Prefixes of the same
    # stack (rather than independent reruns) couple alternative orders.
    goals = [s for s,t in enumerate(target) if t]
    assert [STATES[s] for s in goals] == [(1,3,3,1,3), (3,1,1,3,1)]
    assert len({STATES[s][1] for s in goals}) == 2
    row = [dict(group) for group in table]
    rates = []
    for s in goals:
        pair = []
        for j in (0,4):
            a, h = STATES[s][j], 4**(4-j)
            p = row[j][s-a*h][a]
            # The end site's response depends only on the next site in.
            neighbour = 1 if j == 0 else 3
            assert all(v[a] == p for i,v in table[j]
                       if STATES[i][neighbour] == STATES[s][neighbour])
            pair.append((Q(p,UNIT),Q(p+1,UNIT)))
        rates.append(pair)
    runs, total, example = Counter(), 0, None
    for seed in range(prod(map(len,WORDS))):
        w = expanded(seed)
        x = prior(w,2,128)
        tail = shift(w,x)
        extra = before(tail[0],"R",1), before(tail[3],"L",1)
        runs[extra] += 1
        if extra == (2,6) and example is None:
            example = seed
        total = max(total,sum(x)+sum(extra))
        # Either outer run can be taken while the middle move waits.
        assert all(tail[0][j] == "L" for j in range(extra[0]))
        assert all(tail[3][j] == "R" for j in range(extra[1]))
        assert tail[0][extra[0]] == "R" and tail[3][extra[1]] == "L"
        assert tail[1][-1] == "R" and tail[2][-1] == "L"
        assert tail[0][-1] == "R" and tail[3][-1] == "L"
        # A past splits exactly at an earlier event of the same site.
        for j in range(5):
            split = prior(w,j,23)
            rest = prior(shift(w,split),j,128)
            assert prior(w,j,151) == [a+b for a,b in zip(split,rest)]
    # After an inward neighbour's last move the cursor is at a run
    # boundary or inside that neighbour's run. Partial leaf runs cannot occur.
    assert runs == {(2,0): 960, (2,6): 195} and total <= 610
    lo,hi = bounds
    fail = Q(610,2**64)
    factors = [(a[0]**2*b[0]**6, a[1]**2*b[1]**6) for a,b in rates]
    lower = Q(lo,MASS)*min(p for p,_ in factors)-fail
    upper = Q(hi,MASS)*max(p for _,p in factors)+fail
    print("centre max events",total,"runs",dict(runs),"full runs seed",example)
    print("endpoint redraw probability bounds",[[float(p[0]) for p in pair] for pair in rates])
    print("centre worst-order bracket",float(lower),float(upper))
    assert Q(8429,10000) < lower <= upper < Q(844,1000)


def linearise(words, cap, reverse=False):
    # Forward construction, unlike the maximal-event removal in C++.
    x, seq = [0]*5, []
    while x != cap:
        enabled = set(range(5))
        for e,w in enumerate(words):
            letter = w[(x[e]+x[e+1]) % len(w)]
            enabled.discard(e+(letter == "L"))
        enabled = sorted(j for j in enabled if x[j] < cap[j])
        assert enabled and all(j+1 not in enabled for j in enabled)
        j = enabled[-1 if reverse else 0]
        x[j] += 1
        seq.append(j)
    return seq


def remove_last(words, cap):
    # Reproduce the exact C++ tie order using the projected edge prefixes.
    x, reverse = cap[:], []
    while any(x):
        for j,t in enumerate(x):
            if t and (j==0 or words[j-1][(x[j-1]+t-1)%len(words[j-1])] == "R") and (
                    j==4 or words[j][(x[j+1]+t-1)%len(words[j])] == "L"):
                reverse.append(j)
                x[j] -= 1
                break
        else:
            raise AssertionError("no last event")
    return reverse[::-1]


def backwards(seq, target, table, defer=False):
    v = [x*MASS for x in target]
    divisor = 1 if defer else UNIT
    for j in reversed(seq):
        h = 4**(4-j)
        for i,(a,b,c,d) in table[j]:
            z = (v[i]*a+v[i+h]*b+v[i+2*h]*c+v[i+3*h]*d)//divisor
            v[i] = v[i+h] = v[i+2*h] = v[i+3*h] = z
    return v


def main():
    clock_checks()
    assert [tuple(before(w,"L",j) for j in range(1,5)) for w in WORDS] == [
        (0,0,1,1), (0,0,3,3), (0,0,0,0), (0,0,0,0)]
    target, table = make_table()
    data = [" ".join(map(str,target))]
    for rows in table:
        data.extend(" ".join(map(str,(i,*w))) for i,w in rows)
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/"turns"
        run(["c++","-std=c++17","-O2","-Wall","-Wextra","-Werror",
             str(Path(__file__).with_suffix(".cpp")),"-o",str(exe)],check=True)
        lines = run([str(exe)],input="\n".join(data)+"\n",text=True,
                    capture_output=True,check=True).stdout.splitlines()
    groups, count, allbounds, discrepancy = set(), 0, {}, 0
    for line in lines:
        kind, *nums = line.split()
        m,j,*row = map(int,nums)
        if kind == "witness":
            seed = row[0]
            w = expanded(seed)
            x = prior(w,j,m)
            assert x == row[1:6]
            order = remove_last(w,x)
            assert order[-1] == j
            v = backwards(order,target,table)
            assert [v[k] for k in (0,1,337,1023)] == row[6:]
            other = linearise(w,x)
            assert other[-1] == j
            u = backwards(other,target,table)
            delta = max(abs(a-b) for a,b in zip(v,u))
            assert delta <= len(order)
            discrepancy = max(discrepancy,delta)
            if seed == 413 and m == 16:
                # Evaluate the quantised rows with no intermediate divisions.
                exact = backwards(other,target,table,True)
                assert exact == backwards(order,target,table,True)
                factor = UNIT**len(order)
                assert all(a*factor <= b <= (a+len(order))*factor for a,b in zip(v,exact))
            count += 1
        else:
            assert kind == "bounds"
            shortest,longest,lo,hi,seed,s,diff = row
            assert (m,j) not in groups and 0 <= lo <= hi <= MASS+2*longest
            assert 0 <= s < 1024 and 0 <= seed < 1155
            x = prior(expanded(seed),j,m)
            v = backwards(remove_last(expanded(seed),x),target,table)
            assert v[s] == lo
            groups.add((m,j))
            if (m,j) == (128,2):
                centre_check(target,table,(lo,hi))
            allbounds.setdefault(m, []).append((lo,hi,shortest,longest))
            print(m,j,shortest,longest,lo,hi,seed,s,diff,flush=True)
    assert count == 45 and groups == set(product((16,64,128),range(5)))
    print("max rounded discrepancy in 45 controls / 2^30",discrepancy)
    for m,rows in allbounds.items():
        low,high,short,long = zip(*rows)
        print("all",m,min(low)/MASS,max(high)/MASS,min(short),max(long))
        if m == 128:
            fail = Q(max(long),2**64)
            assert Q(9625,10000) < Q(min(low),MASS)-fail
            assert Q(max(high),MASS)+fail < Q(9629,10000)


if __name__ == "__main__":
    main()
