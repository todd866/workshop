"""Local bonding, full reshuffle and mutual-threshold controls."""
from fractions import Fraction as F
from itertools import combinations_with_replacement
from verify_transfer_precharge import T, paths, intake, encounter
from verify_transfer_yield import capture

pairs = list(combinations_with_replacement(T, 2))


def draw(y):
    return {(i,j): y[i]*y[j]*(1 if i == j else 2) for i,j in pairs}


def events(f):
    for i,j in pairs:
        for path in paths:
            a,b = intake(i,j,path)
            out = tuple(sorted(encounter(i,j,path)))
            mass = f**sum(path)*(1-f)**(3-sum(path))
            yield (i,j), out, mass, max(a,b)>4, min(a,b)>=4


def step(x, paths_by_pair, rule):
    held = dict.fromkeys(pairs, 0)
    loose = [0]*3
    all_shares = [0]*3
    for src, dest, mass, either, both in paths_by_pair:
        z = x[src]*mass
        for t in dest:
            all_shares[t] += z/2
        if (rule == "surplus" and either) or (rule == "both" and both):
            held[dest] += z
        else:
            for t in dest:
                loose[t] += z/2
    u = sum(loose)
    if u:
        for pair, v in draw(loose).items():
            held[pair] += v/u
    return held, draw(all_shares), 1-u


def value(x, pay):
    return sum(x[k]*pay[k] for k in pairs)


def audit():
    starts = [{k: F(k == i) for k in pairs} for i in pairs]
    starts += [draw([F(a,5),F(b,5),F(5-a-b,5)]) for a in range(6)
               for b in range(6-a)]
    for n in range(51):
        f = F(n,100)
        ev = list(events(f))
        pay = {(i,j): capture(f,i,j) for i,j in pairs}
        for x in starts:
            for rule in ("surplus", "both"):
                held, random, r = step(x,ev,rule)
                assert sum(held.values()) == sum(random.values()) == 1
                delta = value(held,pay)-value(random,pay)
                if rule == "surplus":
                    assert f*r*r/2 <= delta <= f*r*(3+(1-2*f))/4 <= 3*r/8
                else:
                    assert delta <= 0
    print(len(starts)*51*2, "exact comparisons")


if __name__ == "__main__":
    audit()
    for order in (1,3,4,7,13,64):
        f = (1-.9**order)/2
        pay = {(i,j):capture(f,i,j) for i,j in pairs}
        ev = list(events(f))
        for rule in ("random","surplus","both"):
            x = draw([1.,0.,0.])
            for _ in range(100):
                updated, shuffled, r = step(x,ev,rule)
                scale = sum(updated.values())
                x = {k:v/scale for k,v in updated.items()}
            print(order,rule,round(r,6),round(value(x,pay),7),
                  round(value(x,pay)-value(shuffled,pay),7))
