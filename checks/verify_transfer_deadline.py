"""Compare exact fair-bit deadlines for the exchangeable repair law."""
from fractions import Fraction as Q
from math import comb, gcd, factorial


def route(n, index):
    # A distinguished node starts one packet. Each family consumes one position.
    v = (n-1)//2
    row = []
    for left in range(n,0,-1):
        cut = comb(left-1,v)
        if index < cut:
            row.append(-1)
        else:
            row.append(1)
            index -= cut
            v -= 1
    assert v == index == 0
    return tuple(row)


def stats(n, mode, depth):
    m = comb(n,(n-1)//2)
    den = (n+1)*m
    block = den//gcd(n,m)
    if mode == "order":
        block = factorial(n+1)
    x,y = n,m
    active = 1
    total = Q(0)
    thresholds = []
    for k in range(depth+1):
        count = 2**k
        if mode == "fast":
            assert active == count-m*(count*n//den)-count//(n+1)
            assert 0 < active < m+1
            a,x = divmod(2*x,den)
            b,y = divmod(2*y,den)
            mass = m*a+b
            limit = m+1
        else:
            assert active == count % block
            mass = block if 2*active >= block else 0
            limit = block
        finished = 1-Q(active,count)
        total += Q(active,count)
        if 1000*active <= count and not thresholds:
            thresholds.append(k)
        active = 2*active-mass
        if n == 115 and k in (100,112,115,120,125) and mode != "order":
            print(mode,k,"finished",float(finished))
    assert Q(limit,2**depth) < Q(1,10**10)
    print(mode,"mean bounds",float(total),float(total+Q(limit,2**depth)),"99.9%",thresholds)


def exhaust(n,depth):
    m = comb(n,(n-1)//2)
    rows = [route(n,i) for i in range(m)]
    assert len(set(rows)) == m and all(sum(row)==-1 for row in rows)
    den = (n+1)*m
    x,y = n,m
    leaves = [0]*(m+1)
    live = [0]
    for k in range(1,depth+1):
        a,x = divmod(2*x,den)
        b,y = divmod(2*y,den)
        leaves = [2*z for z in leaves]
        new = []
        for old in live:
            for bit in (0,1):
                z = 2*old+bit
                if z < a*m:
                    leaves[z] += 1
                elif z < a*m+b:
                    leaves[m] += 1
                else:
                    new.append(z-a*m-b)
        live = new
        assert live == list(range(len(live)))
        assert leaves == [2**k*n//den]*m + [2**k//(n+1)]
        assert sum(leaves)+len(live) == 2**k


for size in (3,5,7,9,11):
    exhaust(size,24)
for mode in ("fast","blind","order"):
    stats(115,mode,800)
m = comb(115,57)
for i in (0,1,m//2,m-1):
    assert sum(route(115,i)) == -1
print("ordinary first bit",next(k for k in range(200) if (2**k)*115 >= 116*m))


def blind_step(z,live,bit,block):
    z = 2*z+bit
    live *= 2
    if live < block:
        return z,live,None
    if z < block:
        return 0,0,z
    return z-block,live-block,None


for n in (3,5,7,9,11):
    m = comb(n,(n-1)//2)
    g = gcd(n,m)
    block = (n+1)*m//g
    active = [0]
    for k in range(1,25):
        remaining = []
        counts = [0]*(m+1)
        for z in active:
            for bit in (0,1):
                new,live,label = blind_step(z,len(active),bit,block)
                if label is None:
                    remaining.append(new)
                else:
                    counts[min(m,label//(n//g))] += 1
        if any(counts):
            assert counts == [n//g]*m+[m//g]
        assert remaining == list(range(2**k % block))
        active = remaining
assert comb(115,57) % 115 == 0
print("both prefix trees passed for five small populations through depth 24")
