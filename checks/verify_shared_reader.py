"""All 65,536 truth tables with a one-bit memory of any hit."""
from verify_one_bit_transfer import P, T, den, totals, n

scale = 10**24


def power(base, count, den=den, scale=scale):
    """Enclose (base/den)^count in integer units of 1/scale."""
    lo = base*scale//den
    hi = -(-base*scale//den)
    a = b = scale
    while count:
        if count % 2:
            a,b = a*lo//scale, -(-b*hi//scale)
        lo,hi = lo*lo//scale, -(-hi*hi//scale)
        count //= 2
    return a,b


def all_masks(law):
    small = totals(law)
    return small + [den-v for v in reversed(small)]


def check():
    p,t = all_masks(P),all_masks(T)
    assert sum(t)==sum(p) and len(p)==65536
    cache = {}
    def contrast(x,y):
        if (x,y) not in cache:
            a,b = power(den-x,n)
            c,d = power(den-y,n)
            cache[x,y] = a-d,b-c
        return cache[x,y]

    values = [contrast(x,y) for x,y in zip(p,t,strict=True)]
    winner = max(range(len(p)),key=lambda i: values[i][0])
    assert winner == 1<<15
    best = values[winner][0]
    rival = max(max(abs(l),abs(h)) for i,(l,h) in enumerate(values) if i!=winner)
    assert 2*best > scale and 50*rival < scale
    low = sum(l for l,h in values)
    high = sum(h for l,h in values)
    assert 41*scale < 100*low <= 100*high < 42*scale
    assert max(h for l,h in values) < 51*scale//100
    print("contrast",best/scale,"rival",rival/scale,
          "uniform sum",low/scale,high/scale)
    seeds = [1<<i for i in range(16)]
    assert sum(t[i]-p[i] for i in seeds) == 0
    s = sum(values[i][0] for i in seeds)
    assert 26*16*scale < 1000*s < 27*16*scale
    # A pair of one-edit seeds with opposite contrasts can favour the weaker rule.
    negative = min(range(len(p)),key=lambda i: values[i][1])
    assert values[winner][1] + 99*values[negative][1] < 0
    assert negative in seeds
    print("one-edit mean",s/(16*scale))
    print("negative",min(l for l,h in values)/scale)


if __name__ == '__main__':
    check()
