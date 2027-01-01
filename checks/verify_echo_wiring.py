"""Exact column bounds for a population inheriting site count and response bits."""
from verify_echo_stock import costs, Q


def landscape(shared):
    for n in range(7):
        charges = costs(n, shared)
        for bits in range(128):
            rule = tuple(bool(bits & (1 << j)) for j in range(n+1))
            balance = 4096*(24-charges[rule])
            assert balance.denominator == 1 and balance > 0
            yield int(balance)


def edits(i):
    return [max(i-128, i%128), min(i+128, 768+i%128)] + [
        i ^ (1 << j) for j in range(7)]


def certify(shared, den, size, limit, rewire=False, decode=None):
    w = list(landscape(shared))
    if decode is not None:
        w = [w[i+decode(bits)] for i in range(0,len(w),128) for bits in range(128)]
    if rewire:
        w = [max(w[i:i+128]) for i in range(0,len(w),128) for _ in range(128)]
    links = [edits(i) for i in range(len(w))]
    assert all(i in links[j] for i, row in enumerate(links) for j in row)
    peak = max(w[size*128:(size+1)*128])
    core = {i for i in range(len(w)) if i//128 == size and w[i] == peak}
    lower = peak * min(den-9+sum(j in core for j in links[i]) for i in core)
    scale = 10**12
    h = [0]*len(w)
    outside = [i for i in range(len(w)) if i//128 != size]
    # Integer iteration searches for a witness. Only the final inequalities matter.
    for step in range(2000):
        for i in range(len(w)):
            if i in core:
                continue
            gap = lower-(den-9)*w[i]
            assert gap > 0
            h[i] = ((scale*101//100 if i//128 != size else 0)+w[i]*sum(h[j] for j in links[i]))//gap+1
        if step%10 == 0:
            residual = [lower*h[i]-w[i]*((den-9)*h[i]+sum(h[j] for j in row))
                        for i,row in enumerate(links)]
            if min(residual[i] for i in outside) >= scale:
                assert min(h) >= 0 and min(residual) <= 0
                bound = Q(scale,scale-min(residual))
                print(shared,den,size,rewire,step,lower,float(bound))
                assert bound > limit
                return
    raise AssertionError('certificate search exhausted')


if __name__ == '__main__':
    certify(False, 10000, 5, Q(98,100))
    certify(False, 1000, 3, Q(88,100))
    certify(True, 1000, 1, Q(92,100))
    certify(False, 1000, 5, Q(85,100), rewire=True)
