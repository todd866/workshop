"""Inherited bits, local decoder links and site count mutate together."""
from verify_echo_wiring import landscape, edits, Q
from verify_echo_encoding import cumulative


def read(bits, gates):
    y = bits
    for k in reversed(range(6)):
        y ^= ((y >> (k+1)) & (gates >> k) & 1) << k
    return y


def build():
    pay = list(landscape(False))
    weights, links = [], []
    for g in range(64):
        code = [read(b,g) for b in range(128)]
        assert sorted(code) == list(range(128))
        if g == 0:
            assert code == list(range(128))
        if g == 63:
            assert code == [cumulative(b) for b in range(128)]
        for i in range(896):
            weights.append(pay[i//128*128+code[i%128]])
            links.append([896*g+j for j in edits(i)] +
                         [896*(g^(1<<k))+i for k in range(6)])
    return weights, links


def check(w, links, den, n):
    size = [i%896//128 for i in range(len(w))]
    peak = max(x for x,k in zip(w,size) if k == n)
    core = {i for i,k in enumerate(size) if k == n and w[i] == peak}
    # Search for a positive test on a subset of the optimal types.
    f = dict.fromkeys(core,1)
    for _ in range(80):
        f = {i: f[i]+sum(f.get(j,0) for j in links[i]) for i in core}
    cutoff = max(f.values())//1000000
    f = {i:a for i,a in f.items() if a >= cutoff}
    lower = min(peak*((den-15)*f[i]+sum(f.get(j,0) for j in links[i]))//f[i]
                for i in f)
    # Off the support the required inequality follows from positivity.
    assert f and min(f.values()) > 0
    assert all(lower*a <= w[i]*((den-15)*a+sum(f.get(j,0) for j in links[i]))
               for i,a in f.items())
    for criterion in (0,1):
        target = [k == n and (not criterion or not (i//896 & (1<<n)))
                  for i,k in enumerate(size)]
        h = [0]*len(w)
        scale = 10**14
        active = [i for i in range(len(w)) if i not in core or not target[i]]
        for step in range(91):
            for i in active:
                gap = lower-(den-15)*w[i]
                assert gap > 0
                h[i] = ((0 if target[i] else scale*101//100)+w[i]*sum(h[j] for j in links[i]))//gap+1
            if step%10 == 0:
                res = [lower*h[i]-w[i]*((den-15)*h[i]+sum(h[j] for j in row))
                       for i,row in enumerate(links)]
                if all(ok or r >= scale for ok,r in zip(target,res)):
                    assert min(h) >= 0 and min(res) <= 0
                    bound = Q(scale,scale-min(res))
                    limit = 56 if criterion else (98 if n == 5 else 89)
                    assert bound > Q(limit,100)
                    print(den,n,'also disconnected' if criterion else 'size',float(bound))
                    break
        else:
            raise AssertionError('no verified bound')


if __name__ == '__main__':
    w, links = build()
    check(w,links,10000,5)
    check(w,links,1000,3)
