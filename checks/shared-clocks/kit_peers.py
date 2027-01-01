"""Exhaust synchronous-parameter-free pair decisions and finite merge trees."""
from itertools import product
from collections import Counter
from functools import cache
from kit_front import TAGS, frames, duties, veto

if not __debug__:
    raise RuntimeError("Assertions required")


def outcomes(l,r):
    duty = duties(1,2)
    todo, seen, stop = [(0,0)], set(), set()
    while todo:
        u,v = todo.pop()
        if (u,v) in seen:
            continue
        seen.add((u,v))
        left,right = frames(l)[u], frames(r)[v]
        x,y = veto(left,right,0,duty), veto(right,left,1,duty)
        if min(*left[1:],*right[1:]) >= 11:
            stop.add(None)
        elif x and y:
            assert left[1] == right[1] == left[2] == right[2]
            assert {left[0],right[0]} == {0,1}
            stop.add((left[0],right[0],left[1]))
        else:
            if not x:
                todo.append((u+1,v))
            if not y:
                todo.append((u,v+1))
    (s,) = stop
    return s,len(seen)


def measure():
    cases,states = {},0
    for a,b in product(TAGS,repeat=2):
        z,n = outcomes(a,b)
        states += n
        assert cases.setdefault((a[0],b[0]),z) == z
        if z:
            i,j,h = z
            assert (i,j) == (int(h%3==a[0]),int(h%3==b[0]))
            assert 10 <= 2*h <= 18
        else:
            assert a[0] == b[0]
    print("36 interleaving graphs, states",states)
    summary = {}
    for policy in product(range(3),repeat=2):
        out = []
        for x,y in product(range(3),repeat=2):
            a,b = x,y
            seen = set()
            while cases[a,b] and (a,b) not in seen:
                seen.add((a,b))
                i,j,_ = cases[a,b]
                a,b = (a+policy[i])%3,(b+policy[j])%3
            if a == b:
                out.append(len(seen))
            if policy == (1,2):
                assert a == b == (-x-y)%3
        summary[policy] = (len(out),max(out))
    assert {p for p,(s,t) in summary.items() if s==9 and t<=2} == {(0,1),(1,2),(2,0)}
    assert {p for p,(s,t) in summary.items() if s==9} == {(0,1),(1,2),(2,0),(0,2),(1,0)}
    print("number reaching agreement and worst finite retries",summary)


@cache
def shapes(n):
    if n == 1:
        return (1,)
    return tuple((k,l,r) for k in range(1,n) for l in shapes(k) for r in shapes(n-k))


def gather(t,x):
    if t==1:
        return x[0],()
    k,l,r = t
    a,u = gather(l,x[:k])
    b,v = gather(r,x[k:])
    return (-a-b)%3,((a-b)%3,u,v)


def recover(t,c,p):
    if t==1:
        return (c,)
    _,l,r = t
    d,u,v = p
    return recover(l,(c-d)%3,u)+recover(r,(c+d)%3,v)


def trees():
    total = 0
    for n in range(1,8):
        for t in shapes(n):
            counts = Counter()
            for x in product(range(3),repeat=n):
                c,p = gather(t,x)
                assert recover(t,c,p) == x
                counts[c] += 1
                total += 1
            assert len(counts)==3 and set(counts.values())=={3**(n-1)}
    print("merger histories checked",total)


if __name__ == "__main__":
    measure()
    trees()
