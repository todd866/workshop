"""Exact orbit checks for local endpoint moves and numerical population dynamics."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from verify_echo_residual import round_cost
from verify_echo_loop import value

edges = list(combinations(range(4), 2))
signed = list(product(edges, (0, 1)))


def shape(g):
    links = Counter(e for e, _ in g)
    vertices = set(i for e in links for i in e)
    if len(links) == 1:
        return 'triple_same' if len(set(g)) == 1 else 'triple_mixed'
    if len(links) == 2:
        return ('touch' if len(vertices) == 3 else 'apart')+('_same' if len(set(g)) == 2 else '_opposite')
    if len(vertices) == 3:
        return 'odd' if sum(b for _, b in g)%2 else 'even'
    return 'star' if set.intersection(*(set(e) for e in links)) else 'path'


def moves(g, duplicate):
    row = Counter()
    for i, (e, _) in enumerate(g):
        rest = g[:i]+g[i+1:]
        for keep in e:
            for j in set(range(4))-set(e):
                link = tuple(sorted((keep, j)))
                for polarity in (0, 1):
                    new = rest+((link, polarity),)
                    row[shape(new) if duplicate or len(set(k for k, _ in new)) == 3 else shape(g)] += 1
    assert sum(row.values()) == 24
    return row


def lump(duplicate):
    classes, rows, laws = Counter(), {}, {}
    for g in product(signed, repeat=3):
        if not duplicate and len(set(e for e, _ in g)) < 3:
            continue
        name = shape(g)
        classes[name] += 1
        row = moves(g, duplicate)
        dist = Counter(sum(x[i]^x[j]^s for (i,j),s in g) for x in product((0,1), repeat=4))
        assert rows.setdefault(name, row) == row
        assert laws.setdefault(name, dist) == dist
    for x in classes:
        for y in classes:
            assert classes[x]*rows[x][y] == classes[y]*rows[y][x]
    print('wiring counts', classes)
    if not duplicate:
        assert rows['star'] == Counter(star=12, path=12)
        assert rows['path'] == Counter(star=4, path=16, even=2, odd=2)
        assert rows['even'] == Counter(even=12, path=12)
        assert rows['odd'] == Counter(odd=12, path=12)
    return rows, laws


def evolve(rows, scores, rate):
    # Floating point only. Start with stars alone.
    xs = sorted(rows)
    p = [float(x == 'star') for x in xs]
    kernel = [[float(scores[x])*((1-rate)*(x == y)+rate*rows[x][y]/24) for x in xs] for y in xs]
    for t in range(1, 300001):
        q = [sum(i*j for i, j in zip(row, p)) for row in kernel]
        z = sum(q)
        q = [i/z for i in q]
        delta = max(abs(i-j) for i,j in zip(p, q))
        p = q
        if delta < 1e-14:
            break
    assert delta < 1e-14
    out = dict(zip(xs,p))
    print(rate, t, 'triangle', out['even']+out['odd'], 'largest', max(out, key=out.get), max(p))
    return out


if __name__ == '__main__':
    by_j = []
    for j in range(4):
        by_j.append([round_cost(44, [2]*j+[1]*(6-2*j), t)[1:] for t in range(2)])
    for duplicate in (False, True):
        rows, laws = lump(duplicate)
        for offset in (0, 3):
            rewards = [value({k: Q(v,x[1]) for k,v in x[0].items()}, {k: Q(v,y[1]) for k,v in y[0].items()}, 44, offset) for x,y in by_j]
            scores = {x: sum(rewards[j]*mass for j,mass in d.items())/16 for x,d in laws.items()}
            assert scores['star'] == scores['path'] == (scores['even']+scores['odd'])/2
            print('offset', offset, {x: round(float(s), 8) for x,s in scores.items()})
            if duplicate:
                top = scores["triple_same"]
                other = max(v for k,v in scores.items() if k != "triple_same")
                assert top-other > 2*top/1000
                print("majority bound", float(1-top/(1000*(top-other))))
                print("response by shared count", *map(float, rewards))
                assert all(3*rewards[j] < (3-j)*rewards[0]+j*rewards[3] for j in (1,2))
            for rate in (0.001, 0.01):
                out = evolve(rows, scores, rate)
                if not duplicate:
                    assert out['even']+out['odd'] > 0.2
