"""Reuse a saved flag as phase, with and without a retained copy."""
from verify_echo_hybrid import histories, risks, mix, product, Q


def costs(prev, complement, refreshed):
    cells, denom = histories(prev, complement, refreshed)
    def loss(site, rule):
        total = 0
        for p, flag in product(range(2), repeat=2):
            row = cells[p][flag]
            flip = rule >> (2*flag+(prev^p)) & 1
            total += sum(row)-row[site] if flip else row[site]
        return Q(total, denom)
    return {(site,rule):loss(site,rule) for site,rule in product(range(4), range(16))}


def policies(c):
    parts = []
    for old in (0,1):
        by_count = [costs(old,c,k) for k in range(3)]
        parts.append({t:tuple(col[t] for col in by_count) for t in by_count[0]})
    joint = {(a,b,r):tuple(x+y for x,y in zip(parts[0][a,r],parts[1][b,r]))
             for a,b,r in product(range(4),range(4),range(16))}
    return [joint]+parts


def frontier(policy):
    values = set(policy.values())
    return [v for v in values if not any(
        w != v and all(a<=b for a,b in zip(w,v)) for w in values)]


def halve(v):
    a,b,c = v
    mid = (a+2*b+c)/4
    return (a,(a+b)/2,mid), (mid,(b+c)/2,c)


def ceiling(shared, separate, depth=0):
    # For each two-bit policy, exhibit a one-bit competitor locally.
    upper = min(max(10*(a-b) for a,b in zip(p,separate)) for p in shared)
    if upper < Q(1,5):
        return upper
    assert depth < 4
    return max(ceiling([halve(p)[k] for p in shared],halve(separate)[k],depth+1)
               for k in (0,1))


def check(c):
    joint, off, on = policies(c)
    j,f,g = map(frontier,(joint,off,on))
    upper = max(ceiling(j, tuple(x+y for x,y in zip(a,b))) for a in f for b in g)
    assert upper < Q(1,5)
    print('complement', c, 'extra copy upper bound', upper)
    independent = [list(zip(*(risks(old,c,k) for k in range(3)))) for old in (0,1)]
    # A single shared policy, or the cheaper of two whose average
    # suffices, matches each surviving independent policy pair.
    reduced = [frontier(dict(enumerate(t))) for t in independent]
    for left,right in product(*reduced):
        separate = tuple(x+y for x,y in zip(left,right))
        assert any(all(x+y <= 2*z for x,y,z in zip(a,b,separate))
                   for a,b in product(j,repeat=2))
    for s in (Q(3,8),Q(47,100),Q(1,2),Q(1663,4096)):
        single = min(mix(v,s) for v in j)
        retained = sum(min(mix(v,s) for v in group) for group in (f,g))
        free = sum(min(mix(v,s) for v in group) for group in independent)
        assert retained <= min(single,free)
        if c == 0 and s == Q(3,8):
            assert single == retained == Q(45239,262144) < free
            assert mix(joint[0,3,4],s) == single
        if c == 0 and s == Q(47,100):
            assert 10*(single-retained)==Q(791097,4096000)>Q(19,100)
        print(1-s if c else s, single,retained,free)


if __name__ == '__main__':
    check(0)
    check(3)
